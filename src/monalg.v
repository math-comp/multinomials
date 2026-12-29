(* --------------------------------------------------------------------
 * (c) Copyright 2014--2015 IMDEA Software Institute.
 *
 * You may distribute this file under the terms of the CeCILL-B license
 * -------------------------------------------------------------------- *)

(******************************************************************************)
(* This file provides a library for multivariate polynomials over (semi)ring. *)
(*                                                                            *)
(* * Monomials                                                                *)
(*                                                                            *)
(* In this library, a set of monomial in general is a multiplicative monoid M *)
(* where x * y = 1 -> x = 1 /\ y = 1 holds for any x, y : M). This library    *)
(* provides structures of monomials and its instances, so that it can handle  *)
(* several kinds of polynomials generically, e.g., non-commutative            *)
(* polynomials (free algebra) and commutative polynomials. The notations for  *)
(* monomials belong to monom_scope (delimiter %M).                            *)
(* For any two types of monomials M1 and M2, their product monoid M1 * M2     *)
(* also forms a type of monomials. For example, this instance allows us to    *)
(* construct a type of polynomials with bot non-commutative and commutative   *)
(* variables.                                                                 *)
(*                                                                            *)
(*    monomType == structure of not-necessarily-commutative monomials         *)
(*                 The HB class is called MonomialDef.                        *)
(*    conomType == commutative monomType                                      *)
(*                 The HB class is called ConomialDef.                        *)
(*                                                                            *)
(*          1%M == the monomial with no variable, i.e., the multiplicative    *)
(*                 identity                                                   *)
(*              := onem                                                       *)
(*    (x * y)%M == the product of two monomials x and y                       *)
(*              := mulm x y                                                   *)
(*    expmn x n == x to the nth power with n in nat                           *)
(*                                                                            *)
(* {mmorphism M -> S} == the structures of multiplicative monoid morphism     *)
(*                 from monomials M to a (semi)ring S                         *)
(*              := MMorphism.type M S                                         *)
(*                                                                            *)
(* * Concrete monomial types                                                  *)
(*                                                                            *)
(*     fmonom I == non-commutative monomials with variables of type I, i.e.,  *)
(*                 free monoid on I, which form a monomType                   *)
(*        ufm i == embedding of variable i : I in type fmonom I               *)
(*                                                                            *)
(*     cmonom I == commutative monomials with variables of type I, i.e., free *)
(*                 commutative monoid on I, which form a conomType            *)
(*        ucm i == embedding of variable i : I in type cmonom I               *)
(*                                                                            *)
(* * Polynomials                                                              *)
(*                                                                            *)
(*  {malg G[K]} == free G-(semi)module on K, whose element represents a       *)
(*                 G-linear combination on the elements of K, i.e.,           *)
(*                 c_1 * m_1 + .. + c_n * m_n where c_1, .., c_n : G and      *)
(*                 m_1, .., m_n : K                                           *)
(*                 When G is a (semi)ring and K is a type of monomials, it    *)
(*                 represents the type of polynomials. When G and K are       *)
(*                 endowed with certain structures, this type is endowed with *)
(*                 N-module, Z-module, left (semi)module, (semi)ring, and     *)
(*                 (semi)algebra structures.                                  *)
(*              := malg K G                                                   *)
(*         p@_m == the coefficient of monomial m in polynomial p              *)
(*              := mcoeff m p                                                 *)
(* << c *g k >> == single-term polynomial of type {malg G[K]} with            *)
(*                 coefficient c : G and monomial k : K                       *)
(*              := mkmalgU k c                                                *)
(*      << k >> == embedding of monomial k : K in type {malg G[K]}            *)
(*              := << 1 *g k >>                                               *)
(*         c%MP == embedding of coefficient c : G in type {malg G[K]}         *)
(*              := malgC c                                                    *)
(*              := << c *g 1 >>                                               *)
(*      msupp p == the support of p, i.e., the set of monomials m such that   *)
(*                 p@_m != 0                                                  *)
(*                                                                            *)
(* mcurry is a function from {malg G[K1 * K2]} to {malg {malg G[K2]}[K1]},    *)
(* and muncurry is its inverse. They are respectively "currying" and          *)
(* "uncurrying" functions from the perspective that a polynomial is a         *)
(* (finite) mapping from its monomials to coefficients. They form a           *)
(* (semi)ring isomorphism when G is a semiring and K1 and K2 are monomType.   *)
(******************************************************************************)
From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat.
From mathcomp Require Import seq path choice finset fintype finfun.
From mathcomp Require Import tuple bigop ssralg ssrint ssrnum.

Require Import xfinmap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory Num.Theory.

Local Open Scope fset.
Local Open Scope fmap.
Local Open Scope ring_scope.

Declare Scope monom_scope.
Delimit Scope monom_scope with M.

(* -------------------------------------------------------------------- *)
Reserved Notation "{ 'cmonom' I }" (format "{ 'cmonom'  I }").
Reserved Notation "[ 'cmonom' E | i 'in' P ]" (i at level 99).
Reserved Notation "[ 'cmonom' E | i : P ]".
Reserved Notation "{ 'fmonom' I }" (format "{ 'fmonom'  I }").
Reserved Notation "{ 'malg' G [ K ] }"
  (G at level 2, format "{ 'malg'  G [ K ] }").
Reserved Notation "{ 'malg' K }" (format "{ 'malg'  K }").
Reserved Notation "[ 'malg' g ]" (format "[ 'malg'  g ]").
Reserved Notation "[ 'malg' x 'in' aT => E ]"
  (x ident, format "[ 'malg'  x  'in'  aT  =>  E ]").
Reserved Notation "[ 'malg' x => E ]" (x ident, format "[ 'malg'  x  =>  E ]").
Reserved Notation "{ 'mpoly' T [ n ] }"
  (T at level 2, format "{ 'mpoly'  T [ n ] }").
Reserved Notation "<< z *p k >>" (format "<< z *p k >>").
Reserved Notation "<< k >>" (format "<< k >>").
Reserved Notation "g @_ k"
  (at level 3, k at level 2, left associativity, format "g @_ k").
Reserved Notation "c %:MP" (format "c %:MP").
Reserved Notation "''X_{1..' n '}'".
Reserved Notation "'U_(' n )" (format "'U_(' n )").
Reserved Notation "x ^[ f , g ]" (at level 1, format "x ^[ f , g ]").

Reserved Notation "'{' 'mmorphism' M '->' S '}'"
  (M at level 98, format "{ 'mmorphism'  M  ->  S }").

(* -------------------------------------------------------------------- *)
HB.mixin Record Choice_isMonomialDef V & Choice V := {
  onem : V;
  mulm : V -> V -> V;
  mulmA : associative mulm;
  mul1m : left_id onem mulm;
  mulm1 : right_id onem mulm;
  unitm : forall x y, mulm x y = onem -> x = onem /\ y = onem
}.

#[short(type="monomType")]
HB.structure Definition MonomialDef :=
  { V of Choice V & Choice_isMonomialDef V }.

Bind Scope monom_scope with MonomialDef.sort.
Bind Scope type_scope with monomType.

(* -------------------------------------------------------------------- *)
#[deprecated(since="multinomials 2.6.0", use=onem)]
Abbreviation mone := onem (only parsing).
#[deprecated(since="multinomials 2.6.0", use=mulm)]
Abbreviation mmul := mulm (only parsing).
#[deprecated(since="multinomials 2.6.0", use=onem)]
Abbreviation one := onem (only parsing).
#[deprecated(since="multinomials 2.6.0", use=mulm)]
Abbreviation mul := mulm (only parsing).

Local Notation "1" := (@onem _) : monom_scope.
Local Notation "*%M" := (@mulm _) : function_scope.
Local Notation "x * y" := (mulm x y) : monom_scope.

Notation "\prod_ ( i <- r | P ) F" :=
  (\big[*%M/1%M]_(i <- r | P%B) F%M) : monom_scope.
Notation "\prod_ ( i <- r ) F" :=
  (\big[*%M/1%M]_(i <- r) F%M) : monom_scope.
Notation "\prod_ ( m <= i < n | P ) F" :=
  (\big[*%M/1%M]_(m <= i < n | P%B) F%M) : monom_scope.
Notation "\prod_ ( m <= i < n ) F" :=
  (\big[*%M/1%M]_(m <= i < n) F%M) : monom_scope.
Notation "\prod_ ( i | P ) F" :=
  (\big[*%M/1%M]_(i | P%B) F%M) : monom_scope.
Notation "\prod_ i F" :=
  (\big[*%M/1%M]_i F%M) : monom_scope.
Notation "\prod_ ( i : t | P ) F" :=
  (\big[*%M/1%M]_(i : t | P%B) F%M) (only parsing) : monom_scope.
Notation "\prod_ ( i : t ) F" :=
  (\big[*%M/1%M]_(i : t) F%M) (only parsing) : monom_scope.
Notation "\prod_ ( i < n | P ) F" :=
  (\big[*%M/1%M]_(i < n | P%B) F%M) : monom_scope.
Notation "\prod_ ( i < n ) F" :=
  (\big[*%M/1%M]_(i < n) F%M) : monom_scope.
Notation "\prod_ ( i 'in' A | P ) F" :=
  (\big[*%M/1%M]_(i in A | P%B) F%M) : monom_scope.
Notation "\prod_ ( i 'in' A ) F" :=
  (\big[*%M/1%M]_(i in A) F%M) : monom_scope.

(* -------------------------------------------------------------------- *)
HB.mixin Record MonomialDef_isConomialDef V & MonomialDef V := {
  mulmC : commutative (@mulm V)
}.

#[short(type="conomType")]
HB.structure Definition ConomialDef :=
  { V of MonomialDef V & MonomialDef_isConomialDef V }.

Bind Scope monom_scope with ConomialDef.sort.
Bind Scope type_scope with conomType.

(* -------------------------------------------------------------------- *)
Section ProdMonom.

Context (K1 K2 : monomType).

Let one : K1 * K2 := (1, 1)%M.
Let mul (m1 m2 : K1 * K2) := (m1.1 * m2.1, m1.2 * m2.2)%M.

Local Fact mulpA : associative mul.
Proof. by move=> ? ? ?; rewrite /mul !mulmA. Qed.

Local Fact mul1p : left_id one mul.
Proof. by move=> [? ?]; rewrite /mul !mul1m. Qed.

Local Fact mulp1 : right_id one mul.
Proof. by move=> [? ?]; rewrite /mul !mulm1. Qed.

Local Fact unitp m1 m2 : mul m1 m2 = one -> m1 = one /\ m2 = one.
Proof. by case: m1 m2 => [? ?] [? ?] [/unitm[-> ->] /unitm[-> ->]]. Qed.

HB.instance Definition _ :=
  Choice_isMonomialDef.Build (K1 * K2)%type mulpA mul1p mulp1 unitp.

End ProdMonom.

(* -------------------------------------------------------------------- *)
Section ProdConom.

Context (K1 K2 : conomType).

Local Fact mulpC : @commutative (K1 * K2) _ mulm.
Proof. move=> ? ?; congr pair; apply: mulmC. Qed.

HB.instance Definition _ :=
  MonomialDef_isConomialDef.Build (K1 * K2)%type mulpC.

End ProdConom.

(* -------------------------------------------------------------------- *)
Section Monomial.

Context (M : monomType).

Local Open Scope monom_scope.

#[export]
HB.instance Definition _ := Monoid.isLaw.Build M 1 mulm mulmA mul1m mulm1.

Definition expmn (x : M) (n : nat) : M := iterop n *%M x 1%M.

Lemma unitmP (x y : M) : reflect (x == 1 /\ y == 1) (x * y == 1).
Proof.
by apply: (iffP eqP)=> [/unitm[-> ->]|[/eqP-> /eqP->]] //; rewrite mulm1.
Qed.

Lemma mulm_eq1 (x y : M) : (x * y == 1) = (x == 1) && (y == 1).
Proof. exact/unitmP/andP. Qed.

Lemma expmnS (x : M) (n : nat) : expmn x n.+1 = x * expmn x n.
Proof. by rewrite /expmn !Monoid.iteropE iterS. Qed.

Lemma expmnD (x : M) (n m : nat) : expmn x (n + m) = expmn x n * expmn x m.
Proof.
elim: n => [|n IHn]; first by rewrite mul1m.
by rewrite addSn !expmnS IHn mulmA.
Qed.

Lemma expmnSr (x : M) (n : nat) : expmn x n.+1 = expmn x n * x.
Proof. by rewrite -addn1 expmnD. Qed.

End Monomial.

Arguments expmn : simpl never.

#[export]
HB.instance Definition _ (M : conomType) := Monoid.isComLaw.Build M onem mulm
  (@mulmA M) mulmC (@mul1m M).

Module Exports. HB.reexport. End Exports.
Export Exports.

(* -------------------------------------------------------------------- *)
Definition mmorphism (M : monomType) (S : pzSemiRingType) (f : M -> S) : Prop :=
  (f 1%M = 1) * {morph f : x y / (x * y)%M >-> (x * y)%R}.

HB.mixin Record isMultiplicative
    (M : monomType) (S : pzSemiRingType) (apply : M -> S) := {
  mmorphism_subproof : mmorphism apply;
}.

HB.structure Definition MMorphism (M : monomType) (S : pzSemiRingType) :=
  {f of isMultiplicative M S f}.

Module MMorphismExports.
Notation "{ 'mmorphism' M -> S }" := (@MMorphism.type M S) : type_scope.
End MMorphismExports.
Export MMorphismExports.

(* -------------------------------------------------------------------- *)
Section MMorphismTheory.

Context {M : monomType} {S : pzSemiRingType} (f : {mmorphism M -> S}).

Lemma mmorph1 : f 1%M = 1.
Proof. exact: mmorphism_subproof.1. Qed.

Lemma mmorphM : {morph f : x y / (x * y)%M >-> x * y}.
Proof. exact: mmorphism_subproof.2. Qed.

Lemma mmorphXn n : {morph f : x / expmn x n >-> x ^+ n}.
Proof.
by elim: n => [|n IHn] x; rewrite ?mmorph1 // expmnS exprS mmorphM IHn.
Qed.

Lemma mmorph_prod (I : Type) r (P : pred I) E :
  f (\prod_(i <- r | P i) E i)%M = \prod_(i <- r | P i) f (E i).
Proof. exact: (big_morph f mmorphM mmorph1). Qed.

End MMorphismTheory.

(* -------------------------------------------------------------------- *)
Section MalgDef.

Context (K : choiceType) (G : nmodType).

Record malg : predArgType := Malg { malg_val : {fsfun K -> G with 0} }.

Definition malg_key : unit. Proof. by []. Qed.

#[deprecated(since="multinomials 2.5.0", use=Malg)]
Definition malg_of_fsfun   k := locked_with k Malg.
#[warning="-deprecated-reference"]
Canonical  malg_unlockable k := [unlockable fun malg_of_fsfun k].

HB.instance Definition _ := [isNew for @malg_val].
HB.instance Definition _ := [Choice of malg by <:].

End MalgDef.

Arguments malg K%_type_scope G%_type_scope.
Bind Scope ring_scope with malg.

Notation "{ 'malg' G [ K ] }" := (@malg K G) : type_scope.
Notation "{ 'malg' K }" := {malg int[K]} : type_scope.
Notation "[ 'malg' x 'in' aT => E ]" :=
  (Malg [fsfun[malg_key] x in aT => E]) : ring_scope.
Notation "[ 'malg' x => E ]" := (Malg [fsfun[malg_key] x => E]) : ring_scope.

(* -------------------------------------------------------------------- *)
Section MalgBaseOp.

Context {K : choiceType} {G : nmodType}.

Definition mcoeff (x : K) (g : {malg G[K]}) : G := malg_val g x.

#[deprecated(since="multinomials 2.5.0", use=Malg)]
Definition mkmalg : {fsfun K -> G with 0} -> {malg G[K]} := @Malg K G.

Definition msupp (g : {malg G[K]}) : {fset K} := finsupp (malg_val g).

End MalgBaseOp.

HB.lock Definition mkmalgU (K : choiceType) (G : nmodType) (k : K) (x : G) :=
  [malg y in [fset k] => x].

Arguments mcoeff  {K G} x%_monom_scope g%_ring_scope.
#[warning="-deprecated-reference"]
Arguments mkmalg  {K G} _.
Arguments mkmalgU {K G} k%_monom_scope x%_ring_scope.
Arguments msupp   {K G} g%_ring_scope.

(* -------------------------------------------------------------------- *)
Notation "g @_ k" := (mcoeff k g).

Notation "[ 'malg' g ]" := (Malg g) : ring_scope.
Notation "<< z *g k >>" := (mkmalgU k z) : ring_scope.
Notation "<< k >>" := << 1 *g k >> : ring_scope.

Abbreviation malgC := (mkmalgU 1).
Notation "@ 'malgC' K G" := (@mkmalgU K G 1)
  (at level 10, K at level 8, G at level 8, only parsing) : function_scope.
Notation "c %:MP" := (malgC c) : ring_scope.

(* -------------------------------------------------------------------- *)
Section MalgNmodTheory.

Context {K : choiceType} {G : nmodType}.

Implicit Types (g : {malg G[K]}) (k : K) (x y : G).

Lemma mkmalgK (g : {fsfun K -> G with 0}) : malg_val (Malg g) = g.
Proof. by []. Qed.

Lemma malgP (g1 g2 : {malg G[K]}) : (forall k, g1@_k = g2@_k) <-> g1 = g2.
Proof.
by case: g1 g2 => [g1] [g2]; split=> [h|->//]; congr Malg; apply/fsfunP/h.
Qed.

Lemma mcoeff_fnd (g : {fmap K -> G}) k : [malg x => g x]@_k = odflt 0 g.[?k].
Proof. exact/fsfun_ffun. Qed.

Lemma mcoeffE (domf : {fset K}) (E : K -> G) k :
  [malg k in domf => E k]@_k = if k \in domf then E k else 0.
Proof. exact/fsfun_fun. Qed.

Lemma mcoeff_eq0 (g : {malg G[K]}) (k : K) : (g@_k == 0) = (k \notin msupp g).
Proof. by rewrite memNfinsupp. Qed.

Lemma mcoeff_neq0 (g : {malg G[K]}) (k : K) : (g@_k != 0) = (k \in msupp g).
Proof. by rewrite mcoeff_eq0 negbK. Qed.

Lemma mcoeff_outdom (g : {malg G[K]}) (k : K) : k \notin msupp g -> g@_k = 0.
Proof. exact: fsfun_dflt. Qed.

Variant msupp_spec (g : {malg G[K]}) (k : K) : bool -> G -> Type :=
| MsuppIn  (_ : k \in    msupp g) : msupp_spec g k true  g@_k
| MsuppOut (_ : k \notin msupp g) : msupp_spec g k false 0.

Lemma msuppP (g : {malg G[K]}) (k : K) : msupp_spec g k (k \in msupp g) g@_k.
Proof. by rewrite /mcoeff; case: finsuppP => h; constructor. Qed.

(* `{malg G[K]}` forms an N-module. *)
Let zerofg : {malg G[K]} := [malg x => [fmap] x].
Let addfg g1 g2 := [malg k in msupp g1 `|` msupp g2 => g1@_k + g2@_k].

Local Fact zerofgE k : zerofg@_k = 0.
Proof. by rewrite mcoeff_fnd !(in_fsetE, not_fnd). Qed.

Local Fact addfgE g1 g2 k : (addfg g1 g2)@_k = g1@_k + g2@_k.
Proof.
rewrite mcoeffE in_fsetE.
by case: (msuppP g1); case: (msuppP g2); rewrite ?addr0.
Qed.

Local Fact addfgA : associative addfg.
Proof. by move=> x y z; apply/malgP=> k; rewrite !addfgE addrA. Qed.

Local Fact addfgC : commutative addfg.
Proof. by move=> x y; apply/malgP=> k; rewrite !addfgE addrC. Qed.

Local Fact add0fg : left_id zerofg addfg.
Proof. by move=> x; apply/malgP=> k; rewrite addfgE zerofgE add0r. Qed.

HB.instance Definition _ :=
  GRing.isNmodule.Build {malg G[K]} addfgA addfgC add0fg.

Lemma malgD_def g1 g2 : g1 + g2 = addfg g1 g2.
Proof. by []. Qed.

(* `mcoeff k` is semi-additive *)
Local Fact mcoeff_is_nmod_morphism k: nmod_morphism (mcoeff k).
Proof. by split=> [|g1 g2] /=; rewrite (zerofgE, addfgE). Qed.

HB.instance Definition _ k :=
  GRing.isNmodMorphism.Build {malg G[K]} G (mcoeff k)
    (mcoeff_is_nmod_morphism k).

Lemma mcoeff0   k   : 0@_k = 0 :> G                . Proof. exact: raddf0. Qed.
Lemma mcoeffD   k   : {morph mcoeff k: x y / x + y}. Proof. exact: raddfD. Qed.
Lemma mcoeffMn  k n : {morph mcoeff k: x / x *+ n} . Proof. exact: raddfMn. Qed.

Lemma mcoeffU k x k' : << x *g k >>@_k' = x *+ (k == k').
Proof. by rewrite unlock [LHS]fsfunE inE mulrb eq_sym. Qed.

Lemma mcoeffUU k x : << x *g k >>@_k = x.
Proof. by rewrite mcoeffU eqxx. Qed.

Let mcoeffsE := (mcoeff0, mcoeffU, mcoeffD, mcoeffMn).

(* `mkmalgU k` is semi-additive *)
Local Fact monalgU_is_nmod_morphism k : nmod_morphism (mkmalgU k).
Proof.
by split=> [|x1 x2] /=; apply/malgP=> k'; rewrite !mcoeffsE (mul0rn, mulrnDl).
Qed.

HB.instance Definition _ k :=
  GRing.isNmodMorphism.Build G {malg G[K]} (mkmalgU k)
    (monalgU_is_nmod_morphism k).

Lemma monalgU0   k   : << 0 *g k >> = 0              . Proof. exact: raddf0. Qed.
Lemma monalgUD   k   : {morph mkmalgU k: x y / x + y}. Proof. exact: raddfD. Qed.
Lemma monalgUMn  k n : {morph mkmalgU k: x / x *+ n} . Proof. exact: raddfMn. Qed.

Lemma monalgU_eq0 x k: (<< x *g k >> == 0) = (x == 0).
Proof.
apply/eqP/eqP => [/(congr1 (mcoeff k))|->]; last by rewrite monalgU0.
by rewrite mcoeffUU mcoeff0.
Qed.

Lemma monalgEw (g : {malg G[K]}) (domg : {fset K}) : msupp g `<=` domg ->
  g = \sum_(k <- domg) << g@_k *g k >>.
Proof.
move/fsubsetP=> le_gd; apply/malgP=> k; have [/le_gd kg|k_notin_g] := msuppP.
  rewrite raddf_sum (big_fsetD1 k) //= mcoeffUU big1_fset ?addr0 // => k'.
  by rewrite in_fsetD1 mcoeffU; case: eqP.
rewrite raddf_sum /= big1_fset // => k' _ _.
by rewrite mcoeffU; case: eqP k_notin_g => // <- /mcoeff_outdom ->.
Qed.

Lemma monalgE (g : {malg G[K]}) : g = \sum_(k <- msupp g) << g@_k *g k >>.
Proof. exact/monalgEw. Qed.

(* msupp *)
Lemma msupp0 : msupp 0 = fset0 :> {fset K}.
Proof. by apply/fsetP=> k; rewrite in_fset0 -mcoeff_neq0 mcoeff0 eqxx. Qed.

Lemma msuppU k x : msupp << x *g k >> = if x == 0 then fset0 else [fset k].
Proof.
apply/fsetP=> k'; rewrite -mcoeff_neq0 mcoeffU 2!fun_if !inE.
by have [//|_] := eqVneq k k'; rewrite eqxx if_same.
Qed.

Lemma msuppU_le {k x} : msupp << x *g k >> `<=` [fset k].
Proof. by rewrite msuppU; case: eqP. Qed.

Lemma msuppD_le g1 g2 : msupp (g1 + g2) `<=` msupp g1 `|` msupp g2.
Proof.
apply/fsubsetP=> k; rewrite in_fsetU -mcoeff_neq0 mcoeffD.
by case: (msuppP g1); case: (msuppP g2); rewrite //= addr0 eqxx.
Qed.

Lemma msuppD g1 g2 : [disjoint msupp g1 & msupp g2] ->
  msupp (g1 + g2) = msupp g1 `|` msupp g2.
Proof.
move=> dj_g1g2; apply/fsetP=> k; move/fdisjointP/(_ k): dj_g1g2.
rewrite in_fsetU -!mcoeff_neq0 mcoeffD negbK.
have [->|] //= := eqVneq g1@_k 0; first by rewrite add0r.
by move=> + /(_ isT) /eqP ->; rewrite addr0.
Qed.

Lemma msuppMn_le g n : msupp (g *+ n) `<=` msupp g.
Proof.
apply/fsubsetP=> k; rewrite -!mcoeff_neq0 mcoeffMn.
by apply/contra_neq => ->; rewrite mul0rn.
Qed.

Lemma msupp_eq0 (g : {malg G[K]}) : (msupp g == fset0) = (g == 0).
Proof.
apply/eqP/eqP=> [/fsetP z_g|->]; last exact: msupp0.
by apply/malgP=> i; rewrite mcoeff0 mcoeff_outdom // z_g.
Qed.

End MalgNmodTheory.

(* -------------------------------------------------------------------- *)
Section MalgProdNmodTheory.

Context {K1 K2 : choiceType} {G : nmodType}.

Definition mcurry (g : {malg G[K1 * K2]}) : {malg {malg G[K2]}[K1]} :=
  \sum_(k <- msupp g) << << g@_k *g k.2 >> *g k.1 >>.

Definition muncurry (g : {malg {malg G[K2]}[K1]}) : {malg G[K1 * K2]} :=
  \sum_(x <- msupp g) \sum_(y <- msupp g@_x) << g@_x@_y *g (x, y) >>.

Lemma mcurryE (g : {malg G[K1 * K2]}) (k1 : K1) (k2 : K2) :
  (mcurry g)@_k1@_k2 = g@_(k1, k2).
Proof.
rewrite !raddf_sum/=; case: msuppP => kg; last first.
  apply: big1_fset => /= -[k1' k2'] kg' _; rewrite mcoeffU raddfMn/= mcoeffU.
  by move: kg' kg; do 2 case: eqP; move=> // -> -> ->.
rewrite (big_fsetD1 _ kg)/= !mcoeffUU big1_fset ?addr0// => k.
rewrite in_fsetD1 negb_and/= => /andP[+ _] _.
by rewrite mcoeffU raddfMn/= mcoeffU; do 2 case: eqP.
Qed.

Lemma msupp_curryl (g : {malg G[K1 * K2]}) : msupp (mcurry g) = fst @` msupp g.
Proof.
apply/fsetP => k1; rewrite -mcoeff_neq0 -msupp_eq0; apply/fset0Pn/idP.
  case=> k2; rewrite -mcoeff_neq0 mcurryE mcoeff_neq0 => kg.
  by apply/imfsetP; exists (k1, k2).
move/imfsetP => [[_ k2]/= /[swap] <-] kg; exists k2.
by rewrite -mcoeff_neq0 mcurryE mcoeff_neq0.
Qed.

Lemma msupp_curryr (g : {malg G[K1 * K2]}) (k1 : K1) :
  msupp (mcurry g)@_k1 = [fset k.2 | k in msupp g & k.1 == k1].
Proof.
apply/fsetP => k2; rewrite -mcoeff_neq0 mcurryE.
apply/idP/imfsetP => /=[gk_neq0|[[k1' k2']/=]].
  by exists (k1, k2); rewrite // inE /= -mcoeff_neq0 gk_neq0 eqxx.
by rewrite inE -mcoeff_neq0 => /= /andP[+ /eqP <-] ->.
Qed.

Lemma muncurryE (g : {malg {malg G[K2]}[K1]}) (k : K1 * K2) :
  (muncurry g)@_k = g@_k.1@_k.2.
Proof.
rewrite raddf_sum/=; under eq_bigr => x _.
  rewrite raddf_sum/=; under eq_bigr => y _ do rewrite mcoeffU /eq_op/=.
over.
case: (msuppP g) => k1g; last first.
  rewrite raddf0; apply: big1_fset => x xg _.
  by apply: big1_fset => y _ _; case: eqP xg k1g => //= -> ->.
rewrite (big_fsetD1 _ k1g)/= [s in _ + s]big1_fset.
  move=> k1; rewrite !inE => /andP[k1neq _] _.
  by apply: big1_fset => k2 _ _; rewrite (negPf k1neq).
rewrite eqxx/= addr0; case: (msuppP g@_k.1) => k2g; last first.
  by apply: big1_fset=> y yg _; case: eqP yg k2g => // -> ->.
rewrite (big_fsetD1 _ k2g)/= eqxx/= big1_fset ?addr0 //.
by move=> k2; rewrite !inE => /andP[] /negPf->.
Qed.

Lemma mcurryK : cancel mcurry muncurry.
Proof. by move=> g; apply/malgP => -[k1 k2]; rewrite muncurryE mcurryE. Qed.

Lemma muncurryK : cancel muncurry mcurry.
Proof.
by move=> g; apply/malgP => k1; apply/malgP => k2; rewrite mcurryE muncurryE.
Qed.

Local Fact mcurry_is_nmod_morphism : nmod_morphism mcurry.
Proof.
split => [|g1 g2]; apply/malgP => k1; apply/malgP => k2.
  by rewrite mcurryE !mcoeff0.
by rewrite !(mcurryE, mcoeffD).
Qed.

HB.instance Definition _ :=
  GRing.isNmodMorphism.Build {malg G[K1 * K2]} {malg {malg G[K2]}[K1]} mcurry
    mcurry_is_nmod_morphism.

Local Fact muncurry_is_nmod_morphism : nmod_morphism muncurry.
Proof.
split => [|g1 g2]; apply/malgP => k.
  by rewrite muncurryE !mcoeff0.
by rewrite !(muncurryE, mcoeffD).
Qed.

HB.instance Definition _ :=
  GRing.isNmodMorphism.Build {malg {malg G[K2]}[K1]} {malg G[K1 * K2]} muncurry
    muncurry_is_nmod_morphism.

End MalgProdNmodTheory.

(* -------------------------------------------------------------------- *)
Section MalgZmodTheory.

Context {K : choiceType} {G : zmodType}.

Implicit Types (g : {malg G[K]}) (k : K) (x y : G).

Let oppfg g := [malg k in msupp g => - g@_k].

Local Fact oppfgE g k : (oppfg g)@_k = - g@_k.
Proof. by rewrite [LHS]mcoeffE; case: msuppP; rewrite // oppr0. Qed.

Local Fact addNfg : left_inverse 0 oppfg +%R.
Proof. by move=> x; apply/malgP => k; rewrite mcoeffD oppfgE addNr mcoeff0. Qed.

HB.instance Definition _ := GRing.Nmodule_isZmodule.Build {malg G[K]} addNfg.

Lemma mcoeffN   k   : {morph mcoeff k: x / - x}    . Proof. exact: raddfN. Qed.
Lemma mcoeffB   k   : {morph mcoeff k: x y / x - y}. Proof. exact: raddfB. Qed.
Lemma mcoeffMNn k n : {morph mcoeff k: x / x *- n} . Proof. exact: raddfMNn. Qed.

Lemma monalgUN   k   : {morph mkmalgU k: x / - x}    . Proof. exact: raddfN. Qed.
Lemma monalgUB   k   : {morph mkmalgU k: x y / x - y}. Proof. exact: raddfB. Qed.
Lemma monalgUMNn k n : {morph mkmalgU k: x / x *- n} . Proof. exact: raddfMNn. Qed.

Definition monalgUE :=
  (@monalgU0 K G, monalgUB, @monalgUD K G, monalgUN, @monalgUMn K G).

Lemma msuppN g : msupp (- g) = msupp g.
Proof. by apply/fsetP=> k; rewrite -!mcoeff_neq0 mcoeffN oppr_eq0. Qed.

Lemma msuppB_le g1 g2 : msupp (g1 - g2) `<=` msupp g1 `|` msupp g2.
Proof. by rewrite -[msupp g2]msuppN; apply/msuppD_le. Qed.

Lemma msuppB g1 g2 : [disjoint msupp g1 & msupp g2] ->
  msupp (g1 - g2) = msupp g1 `|` msupp g2.
Proof. by move=> dj_g1g2; rewrite msuppD msuppN. Qed.

Lemma msuppMNm_le g n : msupp (g *- n) `<=` msupp g.
Proof. by rewrite msuppN msuppMn_le. Qed.

End MalgZmodTheory.

(* -------------------------------------------------------------------- *)
Section MalgSemiRingTheory.

Context {K : choiceType} {R : pzSemiRingType}.

Implicit Types (g : {malg R[K]}).

Let scalefg c g : {malg R[K]} := \sum_(k <- msupp g) << c * g@_k *g k >>.

Local Notation "c *:g g" := (scalefg c g) (at level 40, left associativity).

Local Fact scalefgE c g k : (c *:g g)@_k = c * g@_k.
Proof.
rewrite [g in RHS]monalgE !raddf_sum mulr_sumr.
by apply/eq_bigr=> /= i _; rewrite !mcoeffU mulrnAr.
Qed.

Local Fact scalefgA c1 c2 g : c1 *:g (c2 *:g g) = (c1 * c2) *:g g.
Proof. by apply/malgP=> x; rewrite !scalefgE mulrA. Qed.

Local Fact scale0fg g : 0 *:g g = 0.
Proof. by apply/malgP=> k; rewrite scalefgE mul0r mcoeff0. Qed.

Local Fact scale1fg g : 1 *:g g = g.
Proof. by apply/malgP=> k; rewrite !scalefgE mul1r. Qed.

Local Fact scalefgDr c g1 g2 : c *:g (g1 + g2) = c *:g g1 + c *:g g2.
Proof. by apply/malgP=> k; rewrite !(mcoeffD, scalefgE) mulrDr. Qed.

Local Fact scalefgDl g c1 c2: (c1 + c2) *:g g = c1 *:g g + c2 *:g g.
Proof. by apply/malgP=> x; rewrite !(mcoeffD, scalefgE) mulrDl. Qed.

HB.instance Definition _ := GRing.Nmodule_isLSemiModule.Build R {malg R [K]}
  scalefgA scale0fg scale1fg scalefgDr scalefgDl.

Lemma malgZ_def c g : c *: g = scalefg c g.
Proof. by []. Qed.

Lemma mcoeffZ c g k : (c *: g)@_k = c * g@_k.
Proof. exact/scalefgE. Qed.

HB.instance Definition _ k :=
  GRing.isSemilinear.Build R {malg R[K]} R *%R (mcoeff k)
    (fun c g => mcoeffZ c g k, mcoeffD k).

Lemma msuppZ_le c g : msupp (c *: g) `<=` msupp g.
Proof.
apply/fsubsetP=> k; rewrite -!mcoeff_neq0 mcoeffZ.
by apply/contraTneq=> ->; rewrite mulr0 negbK.
Qed.

End MalgSemiRingTheory.

(* -------------------------------------------------------------------- *)
Section MalgLmodTheoryIntegralDomain.

Context {K : choiceType} {R : idomainType}.

Lemma msuppZ (c : R) (g : {malg R[K]}) :
  msupp (c *: g) = if c == 0 then fset0 else msupp g.
Proof.
case: eqP=> [->|/eqP nz_c]; first by rewrite scale0r msupp0.
by apply/fsetP=> k; rewrite -!mcoeff_neq0 mcoeffZ mulf_eq0 negb_or nz_c.
Qed.

End MalgLmodTheoryIntegralDomain.

(* -------------------------------------------------------------------- *)
Definition mcoeffsE :=
  (@mcoeff0, @mcoeffUU, @mcoeffU, @mcoeffB, @mcoeffD,
   @mcoeffN, @mcoeffMn, @mcoeffZ).

(* -------------------------------------------------------------------- *)
Section MalgMonomTheory.

Context {K : monomType} {G : nmodType}.

Lemma msuppC (c : G) :
  msupp c%:MP = (if c == 0 then fset0 else [fset 1%M]) :> {fset K}.
Proof. exact: msuppU. Qed.

Lemma msuppC_le (c : G) : msupp c%:MP `<=` ([fset 1%M] : {fset K}).
Proof. exact: msuppU_le. Qed.

Lemma mcoeffC (c : G) k : c%:MP@_k = c *+ (k == 1%M :> K).
Proof. by rewrite mcoeffU eq_sym. Qed.

Lemma mcoeffC0 (k : K) : 0%:MP@_k = 0 :> G.
Proof. by rewrite mcoeffC mul0rn. Qed.

Lemma msuppC0 : msupp (0 : G)%:MP = fset0 :> {fset K}.
Proof. by rewrite msuppC eqxx. Qed.

Lemma malgC0E : 0%:MP = 0 :> {malg G[K]}.
Proof. exact: monalgU0. Qed.

Lemma malgCK : cancel malgC (@mcoeff K G 1).
Proof. by move=> c; rewrite mcoeffC eqxx. Qed.

Lemma malgC_inj : injective (@malgC K G).
Proof. exact: can_inj malgCK. Qed.

Lemma malgC_eq (c1 c2 : G) : (c1%:MP == c2%:MP :> {malg G[K]}) = (c1 == c2).
Proof. by apply/eqP/eqP => [/malgC_inj|->//]. Qed.

End MalgMonomTheory.

(* -------------------------------------------------------------------- *)
Section MalgSemiRingTheory.

Context (K : monomType) (R : pzSemiRingType).

Implicit Types (g : {malg R[K]}) (k l : K).

Let onefg : {malg R[K]} := << 1 >>.

Local Notation "g1 *M_[ k1 , k2 ] g2" :=
  << g1@_k1 * g2@_k2 *g (k1 * k2) >>
  (at level 40, no associativity, format "g1  *M_[ k1 ,  k2 ]  g2").

Let mulfg g1 g2 : {malg R[K]} :=
  \sum_(k1 <- msupp g1) \sum_(k2 <- msupp g2) g1 *M_[k1, k2] g2.

Local Fact mulfgEl g1 g2 :
  mulfg g1 g2 = \sum_(k1 <- msupp g1) \sum_(k2 <- msupp g2) g1 *M_[k1, k2] g2.
Proof. by []. Qed.

Local Fact mulfgEr g1 g2 :
  mulfg g1 g2 = \sum_(k2 <- msupp g2) \sum_(k1 <- msupp g1) g1 *M_[k1, k2] g2.
Proof. exact: exchange_big. Qed.

(* big_fset_incl has (op : com_law idx) as first non automatic argument *)
Local Fact mulfgElw (d1 d2 : {fset K}) g1 g2 :
  msupp g1 `<=` d1 -> msupp g2 `<=` d2 ->
  mulfg g1 g2 = \sum_(k1 <- d1) \sum_(k2 <- d2) g1 *M_[k1, k2] g2.
Proof.
move=> le_d1 le_d2; rewrite -(big_fset_incl _ le_d1)/=.
  by move=> k _ /mcoeff_outdom g1k; apply/big1 => ?; rewrite g1k mul0r monalgU0.
apply/eq_bigr=> k1 _; apply/big_fset_incl => // k _ /mcoeff_outdom ->.
by rewrite mulr0 monalgU0.
Qed.

Local Fact mulfgErw (d1 d2 : {fset K}) g1 g2 :
  msupp g1 `<=` d1 -> msupp g2 `<=` d2 ->
  mulfg g1 g2 = \sum_(k2 <- d2) \sum_(k1 <- d1) g1 *M_[k1, k2] g2.
Proof. by move=> le_d1 le_d2; rewrite (mulfgElw le_d1 le_d2) exchange_big. Qed.

Let mulfgElwl (d1 : {fset K}) {g1 g2} (le : msupp g1 `<=` d1) :=
  @mulfgElw _ _ g1 g2 le (fsubset_refl _).

Let mulfgErwl (d2 : {fset K}) {g1 g2} (le : msupp g2 `<=` d2) :=
  @mulfgErw _ _ g1 g2 (fsubset_refl _) le.

Local Fact mul0fg : left_zero 0 mulfg.
Proof. by move=> g; rewrite mulfgEl msupp0 big_seq_fset0. Qed.

Local Fact mulfg0 : right_zero 0 mulfg.
Proof. by move=> g; rewrite mulfgEr msupp0 big_seq_fset0. Qed.

Local Fact mulUfg' c k g :
  mulfg << c *g k >> g = \sum_(k' <- msupp g) << c * g@_k' *g k * k' >>.
Proof.
rewrite (mulfgElwl msuppU_le) big_seq_fset1.
by apply/eq_bigr => k' _; rewrite mcoeffUU.
Qed.

Local Fact mulfgU' c k g :
  mulfg g << c *g k >> = \sum_(k' <- msupp g) << g@_k' * c *g k' * k >>.
Proof.
rewrite (mulfgErwl msuppU_le) big_seq_fset1.
by apply/eq_bigr=> k' _; rewrite mcoeffUU.
Qed.

Local Fact mulfgUU' c1 c2 k1 k2 :
  mulfg << c1 *g k1 >> << c2 *g k2 >> = << c1 * c2 *g k1 * k2 >>.
Proof. by rewrite (mulfgErw msuppU_le msuppU_le) !big_seq_fset1 !mcoeffUU. Qed.

Local Fact mulfgEl1 g1 g2 :
  mulfg g1 g2 = \sum_(k1 <- msupp g1) mulfg << g1@_k1 *g k1 >> g2.
Proof. by apply/eq_bigr=> k _; rewrite mulUfg'. Qed.

Local Fact mulfgEr1 g1 g2 :
  mulfg g1 g2 = \sum_(k2 <- msupp g2) mulfg g1 << g2@_k2 *g k2 >>.
Proof. by rewrite mulfgEr; apply/eq_bigr=> k _; rewrite mulfgU'. Qed.

Local Fact mul1fg : left_id onefg mulfg.
Proof.
move=> g; rewrite mulUfg' [RHS]monalgE.
by apply/eq_bigr=> k _; rewrite mul1r mul1m.
Qed.

Local Fact mulfg1 : right_id onefg mulfg.
Proof.
move=> g; rewrite mulfgU' [RHS]monalgE.
by apply/eq_bigr=> k _; rewrite mulr1 mulm1.
Qed.

Local Fact mulfgDl : left_distributive mulfg +%R.
Proof.
move=> g1 g2 g; rewrite [in RHS](mulfgElwl (fsubsetUl _ (msupp g2))).
rewrite (mulfgElwl (msuppD_le _ _)) (mulfgElwl (fsubsetUr (msupp g1) _)).
rewrite -big_split /=; apply/eq_bigr=> k1 _.
by rewrite -big_split /=; apply/eq_bigr=> k2 _; rewrite mcoeffD mulrDl monalgUD.
Qed.

Local Fact mulfgDr : right_distributive mulfg +%R.
Proof.
move=> g g1 g2; rewrite [in RHS](mulfgErwl (fsubsetUl _ (msupp g2))).
rewrite (mulfgErwl (msuppD_le _ _)) (mulfgErwl (fsubsetUr (msupp g1) _)).
rewrite -big_split /=; apply/eq_bigr => k1 _.
by rewrite -big_split /=; apply/eq_bigr=> k2 _; rewrite mcoeffD mulrDr monalgUD.
Qed.

Local Fact mulfgA : associative mulfg.
Proof.
move=> g1 g2 g3; rewrite mulfgEl1 [mulfg g1 g2]mulfgEl.
elim/big_rec2: _ => /=[|k1 g _ _ ->]; first by rewrite mul0fg.
rewrite mulfgDl [mulfg g2 g3]mulfgEl; congr +%R.
elim/big_rec2: _ => /=[|k2 {}g g' _ IH]; first by rewrite mulfg0 mul0fg.
rewrite mulfgDl mulfgDr {g'}IH [in RHS]mulfgEr1; congr +%R.
elim/big_rec2: _ => /=[|k3 _ {}g _ <-]; first by rewrite mulfg0.
by rewrite mulfgDr !mulfgUU' mulrA mulmA.
Qed.

HB.instance Definition _ := GRing.Nmodule_isPzSemiRing.Build {malg R[K]}
  mulfgA mul1fg mulfg1 mulfgDl mulfgDr mul0fg mulfg0.

Lemma malgM_def g1 g2 : g1 * g2 = mulfg g1 g2.
Proof. by []. Qed.

Lemma mulUfg c k g :
  << c *g k >> * g = \sum_(k' <- msupp g) << c * g@_k' *g k * k' >>.
Proof. exact: mulUfg'. Qed.

Lemma mulfgU c k g :
  g * << c *g k >> = \sum_(k' <- msupp g) << g@_k' * c *g k' * k >>.
Proof. exact: mulfgU'. Qed.

Lemma mulfgUU c1 c2 k1 k2 :
  << c1 *g k1 >> * << c2 *g k2 >> = << c1 * c2 *g k1 * k2 >>.
Proof. exact: mulfgUU'. Qed.

Lemma mul_malgC c g : c%:MP * g = c *: g.
Proof. by rewrite mulUfg; apply/eq_bigr=> /= k _; rewrite mul1m. Qed.

Local Fact scalefgAl c g1 g2 : c *: (g1 * g2) = (c *: g1) * g2.
Proof. by rewrite -!mul_malgC mulrA. Qed.

HB.instance Definition _ :=
  GRing.LSemiModule_isLSemiAlgebra.Build R {malg R[K]} scalefgAl.

Lemma mcoeffU1 k k' : (<< k >> : {malg R[K]})@_k' = (k == k')%:R.
Proof. by rewrite mcoeffU. Qed.

Lemma malgME g1 g2 :
  g1 * g2 = \sum_(k1 <- msupp g1) \sum_(k2 <- msupp g2)
    << g1@_k1 * g2@_k2 *g k1 * k2 >>.
Proof. by []. Qed.

Lemma malgMEw (d1 d2 : {fset K}) g1 g2 :
  msupp g1 `<=` d1 -> msupp g2 `<=` d2 ->
  g1 * g2 = \sum_(k1 <- d1) \sum_(k2 <- d2) << g1@_k1 * g2@_k2 *g k1 * k2 >>.
Proof. exact/mulfgElw. Qed.

Lemma mcoeffMlw (d1 d2 : {fset K}) g1 g2 k :
  msupp g1 `<=` d1 -> msupp g2 `<=` d2 ->
  (g1 * g2)@_k = \sum_(k1 <- d1) \sum_(k2 <- d2)
    (g1@_k1 * g2@_k2) *+ (k1 * k2 == k)%M.
Proof.
move=> le1 le2; rewrite (malgMEw le1 le2) raddf_sum /=; apply/eq_bigr=> k1 _.
by rewrite raddf_sum /=; apply/eq_bigr=> k2 _; rewrite mcoeffU.
Qed.

Lemma mcoeffMrw (d1 d2 : {fset K}) g1 g2 k :
  msupp g1 `<=` d1 -> msupp g2 `<=` d2 ->
  (g1 * g2)@_k = \sum_(k2 <- d2) \sum_(k1 <- d1)
    (g1@_k1 * g2@_k2) *+ (k1 * k2 == k)%M.
Proof. by move=> le1 le2; rewrite (mcoeffMlw _ le1 le2) exchange_big. Qed.

Lemma mcoeffMl g1 g2 k :
  (g1 * g2)@_k = \sum_(k1 <- msupp g1) \sum_(k2 <- msupp g2)
    (g1@_k1 * g2@_k2) *+ (k1 * k2 == k)%M.
Proof. exact: mcoeffMlw. Qed.

Lemma mcoeffMr g1 g2 k :
  (g1 * g2)@_k = \sum_(k2 <- msupp g2) \sum_(k1 <- msupp g1)
    (g1@_k1 * g2@_k2) *+ (k1 * k2 == k)%M.
Proof. exact: mcoeffMrw. Qed.

Lemma expUn x k n : << x *g k >> ^+ n = << x ^+ n *g expmn k n >>.
Proof. by elim: n => // n IHn; rewrite exprS IHn mulfgUU exprS expmnS. Qed.

Lemma mcoeff1 k : 1@_k = (k == 1%M)%:R :> R.
Proof. by rewrite mcoeffC. Qed.

Lemma mcoeffCM c g k : (c%:MP * g)@_k = c * g@_k :> R.
Proof. by rewrite mul_malgC linearZ. Qed.

Lemma msuppM_le_finType g1 g2 k :
  k \in msupp (g1 * g2) ->
        exists (k1 : msupp g1) (k2 : msupp g2), k = (val k1 * val k2)%M.
Proof.
move=> k_in_g1Mg2; apply/(existsPP (fun _ => exists_eqP)).
apply/contraLR: k_in_g1Mg2=> hk; rewrite -mcoeff_eq0.
rewrite mcoeffMl big_seq big1 // => /= k1 Hk1.
rewrite big_seq big1 // => k2 Hk2.
case: eqP=> // kE; case/negP: hk.
by apply/existsP; exists [` Hk1]; apply/existsP; exists [` Hk2]; rewrite kE.
Qed.

Lemma msuppM_le g1 g2 k :
  k \in msupp (g1 * g2) ->
    exists k1 k2, [/\ k1 \in msupp g1, k2 \in msupp g2 & k = (k1 * k2)%M].
Proof.
move/msuppM_le_finType => [] [k1 Hk1] [] [k2 Hk2] /= Hk.
by exists k1; exists k2.
Qed.

(* Alternative equivalent statement *)
Lemma msuppM_incl g1 g2 :
  msupp (g1 * g2) `<=` [fset (k1 * k2)%M | k1 in msupp g1, k2 in msupp g2].
Proof.
apply/fsubsetP => k /msuppM_le [k1 [k2 [k1g1 k2g2 ->]]].
by apply/imfset2P; exists k1; last exists k2.
Qed.

Local Fact malgC_is_monoid_morphism : monoid_morphism (@malgC K R).
Proof.
by split=> // g1 g2; apply/malgP=> k; rewrite mcoeffCM !mcoeffC mulrnAr.
Qed.

HB.instance Definition _ :=
  GRing.isMonoidMorphism.Build R {malg R[K]} (@malgC K R)
    malgC_is_monoid_morphism.

Lemma mpolyC1E : 1%:MP = 1 :> {malg R[K]}.
Proof. exact: rmorph1. Qed.

Lemma mpolyC_nat (n : nat) : (n%:R)%:MP = n%:R :> {malg R[K]}.
Proof. exact: rmorph_nat. Qed.

Lemma mpolyCM : {morph @malgC K R : p q / p * q}.
Proof. exact: rmorphM. Qed.

Local Fact mcoeff1g_is_monoid_morphism :
  monoid_morphism (mcoeff 1%M : {malg R[K]} -> R).
Proof.
split=> [|g1 g2]; rewrite ?malgCK//.
rewrite mcoeffMl [g1 in RHS]monalgE [g2 in RHS]monalgE !raddf_sum mulr_suml/=.
apply/eq_bigr=> k1 _; rewrite mulr_sumr; apply/eq_bigr=> k2 _ /=.
by rewrite !mcoeffU mulm_eq1 mulrnAl mulrnAr -mulrnA mulnb andbC.
Qed.

HB.instance Definition _ :=
  GRing.isMonoidMorphism.Build {malg R[K]} R (mcoeff 1%M)
    mcoeff1g_is_monoid_morphism.

End MalgSemiRingTheory.

(* -------------------------------------------------------------------- *)
Section MalgSemiRingTheory.

Context (K : conomType) (R : pzSemiRingType).

Implicit Types (g : {malg R[K]}) (k : K).

Lemma commU g k : GRing.comm g << k >>.
Proof.
rewrite /GRing.comm mulfgU mulUfg.
by apply/eq_bigr => i _; rewrite mulr1 mul1r mulmC.
Qed.

End MalgSemiRingTheory.

(* -------------------------------------------------------------------- *)
Section MalgProdMonomSemiRingTheory.

Context {K1 K2 : monomType} {G : pzSemiRingType}.

Local Fact mcurry_is_monoid_morphism : monoid_morphism (@mcurry K1 K2 G).
Proof.
split => /=[|g1 g2]; apply/malgP => k1; apply/malgP => k2.
  rewrite mcurryE !mcoeff1 -pair_eqE/=.
  by case: eqP => //=; rewrite (mcoeff1, mcoeff0).
rewrite mcurryE !mcoeffMl raddf_sum/=.
rewrite (partition_big_imfset _ fst)/= msupp_curryl; apply/eq_bigr => k1l _.
rewrite exchange_big (partition_big_imfset _ fst) raddf_sum msupp_curryl/=.
apply/eq_bigr => k1r _; rewrite exchange_big raddfMn/= mcoeffMl -sumrMnl.
rewrite msupp_curryr big_imfset/=.
  by move=> [? ?] [? ?] /andP[/= _ /eqP ->] /andP[/= _ /eqP ->] ->.
rewrite big_filter; apply/eq_bigr => -[_ k2l]/= /eqP ->.
rewrite -sumrMnl msupp_curryr big_imfset/=.
  by move=> [? ?] [? ?] /andP[/= _ /eqP ->] /andP[/= _ /eqP ->] ->.
rewrite big_filter; apply/eq_bigr => -[_ k2r]/= /eqP ->.
by rewrite !mcurryE -mulrnA mulnb andbC.
Qed.

HB.instance Definition _ :=
  GRing.isMonoidMorphism.Build {malg G[K1 * K2]} {malg {malg G[K2]}[K1]}
    (@mcurry K1 K2 G) mcurry_is_monoid_morphism.

Local Fact muncurry_is_monoid_morphism : monoid_morphism (@muncurry K1 K2 G).
Proof.
split => /=[|g1 g2]; apply/eqP; rewrite (can2_eq muncurryK mcurryK); apply/eqP.
  by rewrite rmorph1.
by rewrite rmorphM/= !muncurryK.
Qed.

HB.instance Definition _ :=
  GRing.isMonoidMorphism.Build {malg {malg G[K2]}[K1]} {malg G[K1 * K2]}
    (@muncurry K1 K2 G) muncurry_is_monoid_morphism.

End MalgProdMonomSemiRingTheory.

(* -------------------------------------------------------------------- *)
Section MalgNzSemiRingTheory.

Context (K : monomType) (R : nzSemiRingType).

Local Fact onefg_neq0 : 1 != 0 :> {malg R[K]}.
Proof. by apply/eqP/malgP=> /(_ 1%M) /eqP; rewrite !mcoeffsE oner_eq0. Qed.

HB.instance Definition _ :=
  GRing.PzSemiRing_isNonZero.Build {malg R[K]} onefg_neq0.

End MalgNzSemiRingTheory.

(* -------------------------------------------------------------------- *)
Section MalgComPzSemiRingTheory.

Context (K : monomType) (R : comPzSemiRingType).

Local Fact scalefgAr c (g1 g2 : {malg R[K]}) : c *: (g1 * g2) = g1 * (c *: g2).
Proof.
apply/malgP => k; rewrite linearZ/= mcoeffMl mulr_sumr.
rewrite (mcoeffMlw _ (fsubset_refl _) (msuppZ_le _ _)).
apply/eq_bigr=> /= k1 _; rewrite mulr_sumr.
by apply/eq_bigr=> /= k2 _; rewrite linearZ/= mulrnAr mulrCA.
Qed.

HB.instance Definition _ :=
  GRing.LSemiAlgebra_isSemiAlgebra.Build R {malg R[K]} scalefgAr.

End MalgComPzSemiRingTheory.

(* -------------------------------------------------------------------- *)
Section MalgComPzSemiRingTheory.

Context {K : conomType} {R : comPzSemiRingType}.

Local Fact mulfgC : @commutative {malg R[K]} _ *%R.
Proof.
move=> g1 g2; apply/malgP=> k; rewrite mcoeffMl mcoeffMr.
apply/eq_bigr=> /= k1 _; apply/eq_bigr=> /= k2 _.
by rewrite mulrC [X in X==k]mulmC.
Qed.

HB.instance Definition _ :=
  GRing.SemiRing_hasCommutativeMul.Build {malg R[K]} mulfgC.

End MalgComPzSemiRingTheory.

(* FIXME: HB.saturate *)
HB.instance Definition _ (K : monomType) (R : comNzSemiRingType) :=
  GRing.NzSemiRing.on {malg R[K]}.
HB.instance Definition _ (K : conomType) (R : comNzSemiRingType) :=
  GRing.NzSemiRing.on {malg R[K]}.
HB.instance Definition _ (K : monomType) (R : pzRingType) :=
  GRing.PzSemiRing.on {malg R[K]}.
HB.instance Definition _ (K : monomType) (R : nzRingType) :=
  GRing.NzSemiRing.on {malg R[K]}.
HB.instance Definition _ (K : monomType) (R : comPzRingType) :=
  GRing.PzSemiRing.on {malg R[K]}.
HB.instance Definition _ (K : conomType) (R : comPzRingType) :=
  GRing.PzSemiRing.on {malg R[K]}.
HB.instance Definition _ (K : monomType) (R : comNzRingType) :=
  GRing.NzSemiRing.on {malg R[K]}.
HB.instance Definition _ (K : conomType) (R : comNzRingType) :=
  GRing.NzSemiRing.on {malg R[K]}.
(* /FIXME *)

(* -------------------------------------------------------------------- *)
Section MalgMorphism.
Section Defs.

Context {K : choiceType} {G : nmodType} {S : pzSemiRingType}.
Context (f : G -> S) (h : K -> S).

Definition mmap g := \sum_(k <- msupp g) f g@_k * h k.

Lemma mmapE g : mmap g = \sum_(k <- msupp g) f g@_k * h k.
Proof. by []. Qed.

End Defs.

Local Notation "g ^[ f , h ]" := (mmap f h g).

Section NmodMorphism.

Context {K : choiceType} {G : nmodType} {S : pzSemiRingType}.

Lemma mmapEw (d : {fset K}) g : msupp g `<=` d ->
  forall (f : {additive G -> S}) (h : K -> S),
  g^[f, h] = \sum_(k <- d) f g@_k * h k.
Proof.
move=> le f h; rewrite [LHS](big_fset_incl _ le) => //= x xd /mcoeff_outdom ->.
by rewrite raddf0 mul0r.
Qed.

Lemma mmapU (f : {additive G -> S}) (h : K -> S) (c : G) (m : K) :
  mmap f h << c *g m >> = f c * h m.
Proof. by rewrite (mmapEw msuppU_le) big_seq_fset1 mcoeffUU. Qed.

Context (f : {additive G -> S}) (h : K -> S).

Local Fact mmap_is_nmod_morphism : nmod_morphism (mmap f h).
Proof.
split=> [|g1 g2]; first by rewrite /mmap msupp0 big_seq_fset0.
rewrite (mmapEw (msuppD_le _ _)) (mmapEw (fsubsetUl _ (msupp g2))).
rewrite (mmapEw (fsubsetUr (msupp g1) _)) -big_split/=.
by apply/eq_bigr => k _; rewrite 2!raddfD/= mulrDl.
Qed.

HB.instance Definition _ := GRing.isNmodMorphism.Build {malg G[K]} S (mmap f h)
  mmap_is_nmod_morphism.

Lemma mmap0     : mmap f h 0 = 0               . Proof. exact: raddf0. Qed.
Lemma mmapD     : {morph mmap f h: x y / x + y}. Proof. exact: raddfD. Qed.
Lemma mmapMn  n : {morph mmap f h: x / x *+ n} . Proof. exact: raddfMn. Qed.

End NmodMorphism.

Section ZmodMorphism.

Context {K : choiceType} {G : zmodType} {S : pzRingType}.
Context (f : {additive G -> S}) (h : K -> S).

Lemma mmapN     : {morph mmap f h: x / - x}    . Proof. exact: raddfN. Qed.
Lemma mmapB     : {morph mmap f h: x y / x - y}. Proof. exact: raddfB. Qed.
Lemma mmapMNn n : {morph mmap f h: x / x *- n} . Proof. exact: raddfMNn. Qed.

End ZmodMorphism.

Section Linear.

Context {K : monomType} {R S : pzSemiRingType}.
Context (f : {rmorphism R -> S}) (h : K -> S).

Local Fact mmap_is_linear : scalable_for (f \; *%R) (mmap f h).
Proof.
move=> /= c g; rewrite raddf_sum mulr_sumr/=.
by apply: eq_bigr => i _; rewrite mmapU/= rmorphM mulrA.
Qed.

HB.instance Definition _ :=
  GRing.isScalable.Build R {malg R[K]} S (f \; *%R) (mmap f h) mmap_is_linear.

Lemma mmapZ (c : R) (g : {malg R[K]}) : (c *: g)^[f,h] = f c * g^[f,h].
Proof. exact: linearZ. Qed.

End Linear.

Section CommrMonoidMorphism.

Context {K : monomType} {R S : pzSemiRingType}.
Context (f : {rmorphism R -> S}) (h : {mmorphism K -> S}).

Implicit Types (c : R) (g : {malg R[K]}).

Lemma mmapC c : c%:MP^[f,h] = f c.
Proof. by rewrite mmapU mmorph1 mulr1. Qed.

Lemma mmap1 : 1^[f,h] = 1.
Proof. by rewrite mmapC rmorph1. Qed.

Hypothesis commr_f: forall g m m', GRing.comm (f g@_m) (h m').

Lemma commr_mmap_is_monoid_morphism : monoid_morphism (mmap f h).
Proof.
split => [|g1 g2]; first by rewrite mmap1.
rewrite malgME raddf_sum mulr_suml /=; apply: eq_bigr=> i _.
rewrite raddf_sum mulr_sumr /=; apply: eq_bigr=> j _.
by rewrite mmapU /= rmorphM mmorphM -mulrA [X in _*X=_]mulrA commr_f !mulrA.
Qed.

End CommrMonoidMorphism.

(* -------------------------------------------------------------------- *)
Section MonoidMorphism.

Context {K : monomType} {R : pzSemiRingType} {S : comPzSemiRingType}.
Context (f : {rmorphism R -> S}) (h : {mmorphism K -> S}).

Local Fact mmap_is_monoid_morphism : monoid_morphism (mmap f h).
Proof. by apply/commr_mmap_is_monoid_morphism=> g m m'; apply/mulrC. Qed.

HB.instance Definition _ :=
  GRing.isMonoidMorphism.Build {malg R[K]} S (mmap f h) mmap_is_monoid_morphism.

End MonoidMorphism.
End MalgMorphism.

(* -------------------------------------------------------------------- *)
Section MonalgOver.
Section Def.

Context {K : choiceType} {G : nmodType}.

Definition monalgOver_pred (S : {pred G}) : {pred {malg G[K]}} :=
  fun g => all (fun m => g@_m \in S) (msupp g).
Definition monalgOver (S : {pred G}) := [qualify a g | monalgOver_pred S g].

End Def.

Arguments monalgOver_pred _ _ _ _ /.

(* -------------------------------------------------------------------- *)
Section Theory.

Context (K : choiceType) (G : nmodType).

Local Abbreviation monalgOver := (@monalgOver K G).

Lemma monalgOverS (S1 S2 : {pred G}) :
  {subset S1 <= S2} -> {subset monalgOver S1 <= monalgOver S2}.
Proof.
move=> le_S1S2 g /allP /= S1g; apply/allP => /= x Hx.
exact/le_S1S2/S1g.
Qed.

Lemma monalgOverU c k S :
  (<< c *g k >> \in monalgOver S) = (c == 0) || (c \in S).
Proof.
rewrite qualifE /= msuppU; have [->|nz_c] //= := eqVneq c 0.
by rewrite -fset_seq1/= andbT mcoeffUU.
Qed.

Lemma monalgOver0 S: 0 \is a monalgOver S.
Proof. by rewrite qualifE /= msupp0; apply/allP. Qed.

End Theory.

(* -------------------------------------------------------------------- *)
Section MonalgOverAdd.

Context (K : choiceType) (G : nmodType) (S : addrClosed G).

Implicit Types (g : {malg G[K]}).

Local Abbreviation monalgOver := (@monalgOver K G).

Lemma monalgOverP {g} : reflect (forall m, g@_m \in S) (g \in monalgOver S).
Proof.
apply: (iffP allP)=> /= h k; last by rewrite h.
by case: msuppP=> [kg|]; rewrite ?rpred0 // (h k).
Qed.

Local Fact monalgOver_addr_closed : nmod_closed (monalgOver S).
Proof.
split=> [|g1 g2 Sg1 Sg2]; rewrite ?monalgOver0 //.
by apply/monalgOverP=> m; rewrite mcoeffD rpredD ?(monalgOverP _).
Qed.

HB.instance Definition _ := GRing.isAddClosed.Build _ (monalgOver_pred S)
  monalgOver_addr_closed.

End MonalgOverAdd.

(* -------------------------------------------------------------------- *)
Section MonalgOverOpp.

Context (K : choiceType) (G : zmodType) (zmodS : zmodClosed G).

Local Abbreviation monalgOver := (@monalgOver K G).

Local Fact monalgOver_oppr_closed : oppr_closed (monalgOver zmodS).
Proof.
move=> g Sg; apply/monalgOverP=> n; rewrite mcoeffN.
by rewrite rpredN; apply/(monalgOverP zmodS).
Qed.

HB.instance Definition _ := GRing.isOppClosed.Build _ (monalgOver_pred zmodS)
  monalgOver_oppr_closed.

End MonalgOverOpp.

(* -------------------------------------------------------------------- *)
Section MonalgOverSemiring.

Context (K : monomType) (R : pzSemiRingType) (S : semiringClosed R).

Local Abbreviation monalgOver := (@monalgOver K R).

Lemma monalgOverC c : (c%:MP \in monalgOver S) = (c \in S).
Proof. by rewrite monalgOverU; case: eqP=> // ->; rewrite rpred0. Qed.

Lemma monalgOver1 : 1 \in monalgOver S.
Proof. by rewrite monalgOverC rpred1. Qed.

Local Fact monalgOver_mulr_closed : mulr_closed (monalgOver S).
Proof.
split=> [|g1 g2 /monalgOverP Sg1 /monalgOverP sS2].
  by rewrite monalgOver1.
apply/monalgOverP=> m; rewrite mcoeffMl rpred_sum //=.
move=> k1 _; rewrite rpred_sum // => k2 _.
by case: eqP; rewrite ?mulr0n (rpred0, rpredM).
Qed.

HB.instance Definition _ := GRing.isMulClosed.Build _ (monalgOver_pred S)
  monalgOver_mulr_closed.

Lemma monalgOverZ :
  {in S & monalgOver S, forall c g, c *: g \is a monalgOver S}.
Proof.
move=> c g Sc Sg; apply/monalgOverP=> k.
by rewrite mcoeffZ rpredM //; apply/(monalgOverP S).
Qed.

Lemma rpred_meval :
  {in monalgOver S, forall g (v : K -> R),
     (forall x, v x \in S) -> mmap idfun v g \in S}.
Proof.
move=> g /monalgOverP Sg v Sv; rewrite mmapE rpred_sum //.
by move=> /= k; rewrite rpredM.
Qed.

End MonalgOverSemiring.

End MonalgOver.
Arguments monalgOver_pred _ _ _ _ /.

(* -------------------------------------------------------------------- *)
HB.mixin Record isMeasure (M : monomType) (mf : M -> nat) := {
  mfM : {morph mf : m1 m2 / (m1 * m2)%M >-> (m1 + m2)%N};
  mf_eq0I : forall m, mf m = 0%N -> m = 1%M
}.

#[short(type="measure")]
HB.structure Definition Measure (M : monomType) := {mf of isMeasure M mf}.

#[deprecated(since="multinomials 2.5.0", note="Use Measure.clone instead.")]
Notation "[ 'measure' 'of' f ]" := (Measure.clone _ f _)
  (at level 0, only parsing) : form_scope.

(* -------------------------------------------------------------------- *)
Section MMeasure.

Context (M : monomType) (G : nmodType) (mf : measure M).

Implicit Types (g : {malg G[M]}).

Lemma mf1 : mf 1%M = 0%N.
Proof. by apply/(@addIn (mf 1%M)); rewrite add0n -mfM mul1m. Qed.

#[deprecated(since="multinomials 2.6.0", use=mf1)]
Definition mf0 := mf1.

Lemma mfX m n : mf (expmn m n) = (n * mf m)%N.
Proof. by elim: n => [|n IHn]; rewrite ?mf1// expmnS mfM IHn. Qed.

Lemma mf_prod (T : Type) (r : seq T) P (F : T -> M) :
  mf (\prod_(x <- r | P x) F x)%M = (\sum_(x <- r | P x) mf (F x))%N.
Proof. exact/big_morph/mf1/mfM. Qed.

Lemma mf_eq0 m : (mf m == 0%N) = (m == 1%M).
Proof. by apply/eqP/eqP=> [|->]; rewrite ?mf1 // => /mf_eq0I. Qed.

Definition mmeasure g := (\max_(m <- msupp g) (mf m).+1)%N.

Lemma mmeasureE g : mmeasure g = (\max_(m <- msupp g) (mf m).+1)%N.
Proof. by []. Qed.

Lemma mmeasure0 : mmeasure 0 = 0%N.
Proof. by rewrite mmeasureE msupp0 big_seq_fset0. Qed.

Lemma mmeasure_mnm_lt g m : m \in msupp g -> (mf m < mmeasure g)%N.
Proof.
move=> km; rewrite mmeasureE (big_fsetD1 m) //=.
by rewrite leq_max ltnS leqnn.
Qed.

Lemma mmeasure_mnm_ge g m : (mmeasure g <= mf m)%N -> m \notin msupp g.
Proof. by apply/contraTN=> /mmeasure_mnm_lt; rewrite leqNgt ltnS. Qed.

Lemma mmeasureC c : mmeasure c%:MP = (c != 0%R) :> nat.
Proof.
rewrite mmeasureE msuppC; case: (_ == 0)=> /=.
by rewrite big_nil. by rewrite big_seq_fset1 mf1.
Qed.

Lemma mmeasureD_le g1 g2 :
  (mmeasure (g1 + g2) <= maxn (mmeasure g1) (mmeasure g2))%N.
Proof.
rewrite {1}mmeasureE; apply/bigmax_leqP_seq => [i ki] _ /=.
have /fsubsetP /(_ i ki) := msuppD_le g1 g2; rewrite in_fsetU leq_max.
by case/orP=> /mmeasure_mnm_lt->; rewrite ?orbT.
Qed.

Lemma mmeasure_sum (T : Type) (r : seq _) (F : T -> {malg G[M]}) (P : pred T) :
  (mmeasure (\sum_(i <- r | P i) F i) <= \max_(i <- r | P i) mmeasure (F i))%N.
Proof.
elim/big_rec2: _ => /= [|i k p _ le]; first by rewrite mmeasure0.
apply: leq_trans (mmeasureD_le _ _) _; rewrite geq_max.
by rewrite leq_maxl /= leq_max le orbC.
Qed.

Lemma mmeasure_eq0 g : (mmeasure g == 0%N) = (g == 0).
Proof.
apply/idP/eqP=> [z_g|->]; last by rewrite mmeasure0.
apply/malgP=> k; rewrite mcoeff0; apply/contraTeq: z_g.
rewrite mcoeff_neq0 => kg; rewrite mmeasureE.
by rewrite (big_fsetD1 k) //= -lt0n leq_max.
Qed.

Lemma malgSpred g : g != 0 -> mmeasure g = (mmeasure g).-1.+1.
Proof. by rewrite -mmeasure_eq0 -lt0n => /prednK. Qed.

Lemma mmeasure_msupp0 g : (mmeasure g == 0%N) = (msupp g == fset0).
Proof. by rewrite mmeasure_eq0 msupp_eq0. Qed.

End MMeasure.

Lemma mmeasureN M (G : zmodType) (mf : measure M) (g : {malg G[M]}) :
  mmeasure mf (- g) = mmeasure mf g.
Proof. by rewrite mmeasureE msuppN. Qed.

(* -------------------------------------------------------------------- *)
Section CmonomDef.

Context (I : choiceType).

Record cmonom : predArgType := CMonom { cmonom_val : {fsfun of _ : I => 0%N} }.

Coercion cmonom_val : cmonom >-> fsfun.

Definition cmonom_key : unit. Proof. by []. Qed.

#[deprecated(since="multinomials 2.5.0", use=CMonom)]
Definition cmonom_of_fsfun   k := locked_with k CMonom.
#[warning="-deprecated-reference"]
Canonical  cmonom_unlockable k := [unlockable fun cmonom_of_fsfun k].

End CmonomDef.

Arguments cmonom_val : simpl never.
Bind Scope monom_scope with cmonom.

Notation "{ 'cmonom' I }" := (cmonom I) : type_scope.
Notation "''X_{1..' n '}'" :=  (cmonom 'I_n) : type_scope.
Notation "{ 'mpoly' R [ n ] }" := {malg R['X_{1..n}]} : type_scope.

#[deprecated(since="multinomials 2.5.0", use=CMonom),
  warning="-deprecated-reference"]
Abbreviation mkcmonom := (cmonom_of_fsfun cmonom_key) (only parsing).
Notation "[ 'cmonom' E | i 'in' P ]" :=
  (CMonom [fsfun[cmonom_key] i in P%fset => E%N | 0%N]) : monom_scope.
Notation "[ 'cmonom' E | i : P ]" :=
  (CMonom [fsfun[cmonom_key] i : P%fset => E%N | 0%N]) : monom_scope.

(* -------------------------------------------------------------------- *)
Section CmonomCanonicals.

Context (I : choiceType).

HB.instance Definition _ := [isNew for @cmonom_val I].
HB.instance Definition _ := [Choice of cmonom I by <:].

(* -------------------------------------------------------------------- *)
Implicit Types (m : cmonom I).

#[deprecated(since="multinomials 2.5.0", note="Use CMonom instead of mkcmonom"),
  warning="-deprecated-syntactic-definition"]
Lemma cmE (f : {fsfun of _ : I => 0%N}) : mkcmonom f =1 CMonom f.
Proof.
#[warning="-deprecated-syntactic-definition"]
by rewrite [mkcmonom]unlock.
Qed.

Lemma cmP m1 m2 : reflect (m1 =1 m2) (m1 == m2).
Proof. by apply: (iffP eqP) => [->//|eq]; apply/val_inj/fsfunP. Qed.

Definition ucm (i : I) : cmonom I := [cmonom 1 | _ in fset1 i]%M.
Definition divcm m1 m2 : cmonom I := [cmonom m1 i - m2 i | i in finsupp m1]%M.

Lemma ucmE i j : ucm i j = (i == j) :> nat.
Proof. by rewrite fsfun_fun in_fsetE; case: eqVneq. Qed.

Lemma divcmE m1 m2 i : divcm m1 m2 i = (m1 i - m2 i)%N.
Proof. by rewrite fsfun_fun; case: finsuppP. Qed.

Let onecm : cmonom I := CMonom [fsfun of _ => 0%N].

Let mulcm m1 m2 : cmonom I :=
  [cmonom m1 i + m2 i | i in finsupp m1 `|` finsupp m2]%M.

Local Fact onecmE i : onecm i = 0%N.
Proof. by rewrite fsfun_ffun insubF. Qed.

Local Fact mulcmE m1 m2 i : mulcm m1 m2 i = (m1 i + m2 i)%N.
Proof.
by rewrite fsfun_fun in_fsetE; case: (finsuppP m1); case: (finsuppP m2).
Qed.

Local Fact mulcmA : associative mulcm.
Proof. by move=> m1 m2 m3; apply/eqP/cmP=> i; rewrite !mulcmE addnA. Qed.

Local Fact mulcmC : commutative mulcm.
Proof. by move=> m1 m2; apply/eqP/cmP=> i; rewrite !mulcmE addnC. Qed.

Local Fact mul1cm : left_id onecm mulcm.
Proof. by move=> m; apply/eqP/cmP=> i; rewrite mulcmE onecmE add0n. Qed.

Local Fact mulcm1 : right_id onecm mulcm.
Proof. by move=> m; apply/eqP/cmP=> i; rewrite mulcmE onecmE addn0. Qed.

Local Fact mulcm_eq1 m1 m2 : mulcm m1 m2 = onecm -> m1 = onecm /\ m2 = onecm.
Proof.
move: m1 m2; have gen m1 m2 : mulcm m1 m2 = onecm -> m1 = onecm.
  move/eqP/cmP=> h; apply/eqP/cmP=> i; move/eqP: (h i).
  by rewrite mulcmE onecmE addn_eq0 => /andP[] /eqP->.
by move=> m1 m2 h; split; move: h; last rewrite mulcmC; apply/gen.
Qed.

HB.instance Definition _ := Choice_isMonomialDef.Build (cmonom I)
  mulcmA mul1cm mulcm1 mulcm_eq1.
HB.instance Definition _ := MonomialDef_isConomialDef.Build (cmonom I) mulcmC.

#[deprecated(since="multinomials 2.5.0", use=expmn)]
Definition expcmn m n : cmonom I := expmn m n.

End CmonomCanonicals.

HB.instance Definition _ (I : countType) := [Countable of cmonom I by <:].

(* -------------------------------------------------------------------- *)
Definition mdeg {I : choiceType} (m : cmonom I) :=
  (\sum_(k <- finsupp m) m k)%N.

Definition mnmwgt {n} (m : cmonom 'I_n) :=
  (\sum_i m i * i.+1)%N.

(* -------------------------------------------------------------------- *)
Section CmonomTheory.

Context {I : choiceType}.

Implicit Types (m : cmonom I) (i : I).

Local Notation "'U_(' i )" := (@ucm I i) : monom_scope.
Local Abbreviation mdeg := (@mdeg I).

Lemma cm1 i : (1%M : cmonom I) i = 0%N.
Proof. exact/onecmE. Qed.

Lemma cmU i j : U_(i)%M j = (i == j) :> nat.
Proof. exact/ucmE. Qed.

Lemma cmUU i : U_(i)%M i = 1%N.
Proof. by rewrite cmU eqxx. Qed.

Lemma cmM i m1 m2 : (m1 * m2)%M i = (m1 i + m2 i)%N.
Proof. exact/mulcmE. Qed.

Lemma cmX i m n : expmn m n i = (n * m i)%N.
Proof. by elim: n => [|n IHn]; rewrite ?cm1// expmnS cmM IHn. Qed.

Lemma cm_prod J (r : seq J) (F : J -> cmonom I) i :
  (\prod_(j <- r) F j)%M i = (\sum_(j <- r) F j i)%N.
Proof. by elim/big_rec2: _ => /=[|? _ ? _ <-]; rewrite (cm1, cmM). Qed.

Lemma mulcmK m : cancel (@mulm _ ^~ m) (@divcm _ ^~ m).
Proof. by move=> m'; apply/eqP/cmP => i; rewrite divcmE mulcmE addnK. Qed.

Lemma mulKcm m : cancel (mulm m) (@divcm _ ^~ m).
Proof. by move=> m'; rewrite mulmC mulcmK. Qed.

Lemma cmE_eq0 m i : (m i == 0%N) = (i \notin finsupp m).
Proof. by rewrite memNfinsupp. Qed.

Lemma cmE_neq0 m i : (m i != 0%N) = (i \in finsupp m).
Proof. by rewrite cmE_eq0 negbK. Qed.

Variant mdom_spec m (i : I) : bool -> nat -> Type :=
| MdomIn  (_ : i \in    finsupp m) : mdom_spec m i true  (m i)
| MdomOut (_ : i \notin finsupp m) : mdom_spec m i false 0%N.

Lemma mdomP m i : mdom_spec m i (i \in finsupp m) (m i).
Proof. by case: finsuppP=> h; constructor. Qed.

Lemma mdom1 : finsupp (1 : cmonom I)%M = fset0 :> {fset I}.
Proof. by apply/fsetP=> i; rewrite in_fset0 -cmE_neq0 cm1 eqxx. Qed.

Lemma mdomU i : finsupp U_(i)%M = [fset i].
Proof. by apply/fsetP=> j; rewrite -!cmE_neq0 cmU in_fset1 eqb0 negbK. Qed.

Lemma mdomD m1 m2 : finsupp (m1 * m2)%M = finsupp m1 `|` finsupp m2.
Proof.
by apply/fsetP=> i; rewrite in_fsetU -!cmE_neq0 cmM addn_eq0 negb_and.
Qed.

Lemma mdegE m : mdeg m = (\sum_(i <- finsupp m) (m i))%N.
Proof. by []. Qed.

Lemma mdegEw m (d : {fset I}) : finsupp m `<=` d ->
  mdeg m = (\sum_(i <- d) (m i))%N.
Proof.
move=> le; rewrite mdegE (big_fset_incl _ le) //.
by move=> i i_in_d; rewrite -cmE_neq0 negbK => /eqP.
Qed.

Lemma mdegU k : mdeg U_(k)%M = 1%N.
Proof. by rewrite mdegE mdomU big_seq_fset1 cmUU. Qed.

Fact mdegM : {morph mdeg: m1 m2 / (m1 * m2)%M >-> (m1 + m2)%N }.
Proof.
move=> m1 m2 /=; rewrite mdegE mdomD.
rewrite (mdegEw (fsubsetUl _ (finsupp m2))).
rewrite (mdegEw (fsubsetUr (finsupp m1) _)).
by rewrite -big_split /=; apply/eq_bigr=> /= i _; rewrite cmM.
Qed.

Fact mdeg_eq0I m : mdeg m = 0%N -> m = 1%M.
Proof.
move=> h; apply/eqP/cmP=> i; move: h; rewrite mdegE cm1.
by case: mdomP=> // ki /eqP; rewrite (big_fsetD1 i) //= addn_eq0 => /andP[/eqP].
Qed.

(* -------------------------------------------------------------------- *)
#[hnf] HB.instance Definition _ := isMeasure.Build (cmonom I)
  mdeg mdegM mdeg_eq0I.

#[deprecated(since="multinomials 2.6.0", use=mf_prod)]
Lemma mdeg_prod (T : Type) r P (F : T -> cmonom I) :
  mdeg (\prod_(x <- r | P x) (F x)) = (\sum_(x <- r | P x) (mdeg (F x)))%N.
Proof. exact: mf_prod. Qed.

#[deprecated(since="multinomials 2.6.0", use=mf1)]
Lemma mdeg1 : mdeg 1%M = 0%N. Proof. exact: mf1. Qed.

Lemma mdeg_eq0 m : (mdeg m == 0%N) = (m == 1%M).
Proof. exact/mf_eq0. Qed.

#[deprecated(since="multinomials 2.5.0", use=mulm_eq1)]
Lemma cmM_eq1 m1 m2 : (m1 * m2 == 1)%M = (m1 == 1%M) && (m2 == 1%M).
Proof. exact: mulm_eq1. Qed.

Lemma cm1_eq1 i : (U_(i) == 1)%M = false.
Proof. by rewrite -mdeg_eq0 mdegU. Qed.

Lemma cmonomEw m (d : {fset I}) : finsupp m `<=` d ->
  m = (\prod_(i <- d) expmn U_(i) (m i))%M.
Proof.
move=> le; apply/eqP/cmP => i; rewrite cm_prod.
case: mdomP=> im; last first.
  apply/esym/big1_fset => /= j jd _; rewrite [LHS]cmX cmU mulnC.
  by case: eqP im => // <-; case: mdomP.
rewrite (big_fsetD1 i) /=; first exact: (fsubsetP le).
rewrite cmX cmUU muln1 big1_fset; last by rewrite addn0.
by move=> j /[!inE] /andP[ji jd] _; rewrite cmX mulnC cmU (negbTE ji).
Qed.

Lemma cmonomE m : m = (\prod_(i <- finsupp m) expmn U_(i) (m i))%M.
Proof. exact/cmonomEw. Qed.

End CmonomTheory.

(* -------------------------------------------------------------------- *)
Section MWeight.

Context (n : nat).

Implicit Types (m : 'X_{1..n}).

Local Abbreviation mnmwgt := (@mnmwgt n).
Local Notation "'U_(' i )" := (@ucm 'I_n i).

Lemma mnmwgtE m : mnmwgt m = (\sum_i m i * i.+1)%N.
Proof. by []. Qed.

Lemma mnmwgtU i : mnmwgt U_(i) = i.+1.
Proof.
rewrite mnmwgtE (bigD1 i) //= cmUU mul1n big1 ?addn0 //.
by move=> j ne_ij; rewrite cmU eq_sym (negbTE ne_ij).
Qed.

Fact mnmwgtM : {morph mnmwgt: m1 m2 / (m1 * m2)%M >-> (m1 + m2)%N}.
Proof.
move=> m1 m2 /=; rewrite !mnmwgtE -big_split /=.
by apply/eq_bigr=> i _; rewrite cmM mulnDl.
Qed.

Fact mnmwgt_eq0I m : mnmwgt m = 0%N -> m = 1%M.
Proof.
move=> h; apply/eqP/cmP=> /= i; move: h; rewrite mnmwgtE cm1 => /eqP.
rewrite sum_nat_eq0 => /forallP /(_ i) /implyP.
by rewrite muln_eq0 orbF => z_mi; apply/eqP/z_mi.
Qed.

(* -------------------------------------------------------------------- *)
#[hnf] HB.instance Definition _ := isMeasure.Build 'X_{1..n}
  mnmwgt mnmwgtM mnmwgt_eq0I.

#[deprecated(since="multinomials 2.6.0", use=mf1)]
Lemma mnmwgt1 : mnmwgt 1%M = 0%N. Proof. exact/mf1. Qed.

Lemma mnmwgt_eq0 m : (mnmwgt m == 0%N) = (m == 1%M). Proof. exact/mf_eq0. Qed.

End MWeight.

(* -------------------------------------------------------------------- *)
Abbreviation msize := (@mmeasure _ _ mdeg).
Abbreviation mweight := (@mmeasure _ _ mnmwgt).

Section MSize.

Context (I : choiceType) (G : nmodType).

Implicit Types (m : cmonom I) (g : {malg G[cmonom I]}).

Local Abbreviation mdeg := (@mdeg I).

Lemma msizeE g : msize g = (\max_(m <- msupp g) (mdeg m).+1)%N.
Proof. exact/mmeasureE. Qed.

Lemma msize_mdeg_lt g m : m \in msupp g -> (mdeg m < msize g)%N.
Proof. exact/mmeasure_mnm_lt. Qed.

Lemma msize_mdeg_ge g m : (msize g <= mdeg m)%N -> m \notin msupp g.
Proof. exact/mmeasure_mnm_ge. Qed.

Definition msize0       := @mmeasure0       _ G mdeg.
Definition msizeC       := @mmeasureC       _ G mdeg.
Definition msizeD_le    := @mmeasureD_le    _ G mdeg.
Definition msize_sum    := @mmeasure_sum    _ G mdeg.
Definition msize_eq0    := @mmeasure_eq0    _ G mdeg.
Definition msize_msupp0 := @mmeasure_msupp0 _ G mdeg.

End MSize.

Definition msizeN (I : choiceType) (G : zmodType) :=
  @mmeasureN (cmonom I) G mdeg.

(* -------------------------------------------------------------------- *)
Section FmonomDef.

Context (I : choiceType).

Record fmonom : predArgType := FMonom { fmonom_val : seq I }.

Coercion fmonom_val : fmonom >-> seq.

Definition fmonom_key : unit. Proof. by []. Qed.

Definition fmonom_of_seq     k := locked_with k FMonom.
Canonical  fmonom_unlockable k := [unlockable fun fmonom_of_seq k].

End FmonomDef.

Arguments fmonom_val : simpl never.
Bind Scope monom_scope with fmonom.

Notation "{ 'fmonom' I }" := (fmonom I) : type_scope.

Local Abbreviation mkfmonom s := (fmonom_of_seq fmonom_key s).

(* -------------------------------------------------------------------- *)
Section FmonomCanonicals.

Context (I : choiceType).

HB.instance Definition _ := [isNew for @fmonom_val I].
HB.instance Definition _ := [Choice of fmonom I by <:].

(* -------------------------------------------------------------------- *)
Implicit Types (m : fmonom I).

Lemma fmE (s : seq I) : mkfmonom s = FMonom s.
Proof. by rewrite unlock. Qed.

Lemma fmP m1 m2 : (m1 == m2) = (m1 == m2 :> seq I).
Proof. by rewrite val_eqE. Qed.

Lemma fmK m : FMonom m = m.
Proof. exact/innew_val. Qed.

Definition ufm i : fmonom I := mkfmonom [:: i].

Lemma ufmE i : ufm i = FMonom [:: i].
Proof. by apply/eqP; rewrite fmP /ufm fmE. Qed.

Let onefm : fmonom I := mkfmonom [::].
Let mulfm m1 m2 : fmonom I := mkfmonom (m1 ++ m2).

Local Fact onefmE : onefm = FMonom [::].
Proof. by apply/eqP; rewrite fmP /onefm fmE. Qed.

Local Fact mulfmE m1 m2 : mulfm m1 m2 = FMonom (m1 ++ m2).
Proof. by apply/eqP; rewrite fmP /mulfm fmE. Qed.

Let fmE := (onefmE, ufmE, mulfmE, fmE).

Local Fact mulfmA : associative mulfm.
Proof. by move=> m1 m2 m3; rewrite !fmE catA. Qed.

Local Fact mul1fm : left_id onefm mulfm.
Proof. by move=> m; rewrite !fmE cat0s fmK. Qed.

Local Fact mulfm1 : right_id onefm mulfm.
Proof. by move=> m; rewrite !fmE cats0 fmK. Qed.

Local Fact mulfm_eq1 m1 m2 : mulfm m1 m2 = onefm -> m1 = onefm /\ m2 = onefm.
Proof. by case: m1 m2 => [[|? ?]] [[|? ?]]; rewrite !fmE. Qed.

HB.instance Definition _ := Choice_isMonomialDef.Build (fmonom I)
  mulfmA mul1fm mulfm1 mulfm_eq1.

End FmonomCanonicals.

#[deprecated(since="multinomials 2.6.0", use=ufm)]
Abbreviation fmu := ufm (only parsing).

HB.instance Definition _ (I : countType) := [Countable of fmonom I by <:].

(* -------------------------------------------------------------------- *)
Definition fdeg (I : choiceType) (m : fmonom I) := size m.

(* -------------------------------------------------------------------- *)
Section FmonomTheory.

Context {I : choiceType}.

Implicit Types (m : fmonom I).

Local Notation "'U_(' i )" := (@ufm I i).
Local Abbreviation fdeg := (@fdeg I).

Lemma fm1 : (1%M : fmonom I) = [::] :> seq I.
Proof. by rewrite /onem /= onefmE. Qed.

Lemma fmU i : U_(i) = [:: i] :> seq I.
Proof. by rewrite ufmE. Qed.

Lemma fmM m1 m2 : (m1 * m2)%M = (m1 ++ m2) :> seq I.
Proof. by rewrite /mulm /= mulfmE. Qed.

Lemma fdegE m : fdeg m = size m.
Proof. by []. Qed.

Lemma fdegU k : fdeg U_(k) = 1%N.
Proof. by rewrite fdegE fmU. Qed.

Fact fdegM : {morph fdeg: m1 m2 / (m1 * m2)%M >-> (m1 + m2)%N }.
Proof. by move=> m1 m2; rewrite !fdegE fmM size_cat. Qed.

Fact fdeg_eq0I m : fdeg m = 0%N -> m = 1%M.
Proof.
rewrite fdegE => /size0nil z_m; apply/eqP.
by rewrite -val_eqE /= z_m fm1.
Qed.

(* -------------------------------------------------------------------- *)
#[hnf] HB.instance Definition _ := isMeasure.Build (fmonom I)
  fdeg fdegM fdeg_eq0I.

#[deprecated(since="multinomials 2.6.0", use=mf1)]
Lemma fdeg1 : fdeg 1%M = 0%N. Proof. exact: mf1. Qed.

#[deprecated(since="multinomials 2.6.0", use=mf_prod)]
Lemma fdeg_prod (T : Type) r P (F : T -> fmonom I) :
  fdeg (\prod_(x <- r | P x) (F x)) = (\sum_(x <- r | P x) (fdeg (F x)))%N.
Proof. exact: mf_prod. Qed.

Lemma fdeg_eq0 m : (fdeg m == 0%N) = (m == 1%M).
Proof. exact/mf_eq0. Qed.

#[deprecated(since="multinomials 2.5.0", use=mulm_eq1)]
Lemma fmM_eq1 m1 m2 : (m1 * m2 == 1)%M = (m1 == 1%M) && (m2 == 1%M).
Proof. exact: mulm_eq1. Qed.

Lemma fm1_eq1 i : (U_(i) == 1)%M = false.
Proof. by rewrite -fdeg_eq0 fdegU. Qed.

Lemma fmonomE m : m = (\prod_(i <- m) ufm i)%M.
Proof.
apply/val_inj => /=; elim: (m : seq _) => [|x xs IHxs].
  by rewrite big_nil fm1.
by rewrite big_cons fmM fmU -IHxs.
Qed.

End FmonomTheory.
