import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Row carry: agreement sets, lifting through folds, set semantics and induction over a graph of steps.
MCA stands for mutual correlated agreement.
Messages are polynomials with natDegree < k (k >= 1); words are arbitrary functions F -> F. -/
open Polynomial
namespace RowCarry
variable {F : Type*} [Field F]

/-- word w agrees with the encoding of p on A -/
def Agr (A : Finset F) (w : F → F) (p : F[X]) : Prop := ∀ x ∈ A, w x = p.eval x

theorem eq_of_agree {p q : F[X]} {A : Finset F} (hp : p.natDegree < A.card)
    (hq : q.natDegree < A.card) (h : ∀ x ∈ A, p.eval x = q.eval x) : p = q :=
  Polynomial.eq_of_natDegree_lt_card_of_eval_eq' p q A h (max_lt hp hq)

/-! ## Folding and mutual correlated agreement (hypothesis) -/
section fold
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- one fold round on the first row variable: f0 + r (f1 - f0) -/
def step {m : ℕ} (r : F) (U : (Fin (m+1) → Bool) → V) : (Fin m → Bool) → V :=
  fun s => U (Fin.cons false s) + r • (U (Fin.cons true s) - U (Fin.cons false s))

/-- fold a stack of 2^m rows by m challenges -/
def fold : (m : ℕ) → (Fin m → F) → ((Fin m → Bool) → V) → V
  | 0, _, U => U (fun i => i.elim0)
  | m+1, r, U => fold m (Fin.tail r) (step (r 0) U)
end fold

/-- challenge r is outside the MCA bad event of the pair (f0,f1): for EVERY A ⊆ D with |A| >= a on
which the folded word agrees with a codeword, both rows agree with codewords on the same A. -/
def MCA (k a : ℕ) (D : Finset F) (f0 f1 : F → F) (r : F) : Prop :=
  ∀ A ⊆ D, a ≤ A.card → (∃ g : F[X], g.natDegree < k ∧ Agr A (f0 + r • (f1 - f0)) g) →
    (∃ g : F[X], g.natDegree < k ∧ Agr A f0 g) ∧ (∃ g : F[X], g.natDegree < k ∧ Agr A f1 g)

/-- no MCA bad event in any round, for any row pair -/
def Good (k a : ℕ) (D : Finset F) : (m : ℕ) → (Fin m → F) → ((Fin m → Bool) → F → F) → Prop
  | 0, _, _ => True
  | m+1, r, U => (∀ s, MCA k a D (U (Fin.cons false s)) (U (Fin.cons true s)) (r 0)) ∧
      Good k a D m (Fin.tail r) (step (r 0) U)

theorem natDegree_line {k : ℕ} {p q : F[X]} (r : F) (hp : p.natDegree < k) (hq : q.natDegree < k) :
    (p + r • (q - p)).natDegree < k :=
  lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hp (lt_of_le_of_lt (natDegree_smul_le _ _)
    (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hq hp))))

/-- Fold transitions composed: if g agrees with fold(W) on A then a
stack N of codewords agrees with W on the SAME A and fold(N) = g. -/
theorem mca_lift {k a : ℕ} {D A : Finset F} (hAD : A ⊆ D) (ha : a ≤ A.card) (hk : k ≤ A.card) :
    ∀ (m : ℕ) (r : Fin m → F) (W : (Fin m → Bool) → F → F), Good k a D m r W →
    ∀ g : F[X], g.natDegree < k → Agr A (fold m r W) g →
    ∃ N : (Fin m → Bool) → F[X], (∀ s, (N s).natDegree < k ∧ Agr A (W s) (N s)) ∧ fold m r N = g
  | 0, _, W, _, g, hg, hA => ⟨fun _ => g, fun s => ⟨hg, by
      have : s = fun i => i.elim0 := funext fun i => i.elim0
      subst this; exact hA⟩, rfl⟩
  | m+1, r, W, hG, g, hg, hA => by
      obtain ⟨N', hN', hf⟩ := mca_lift hAD ha hk m (Fin.tail r) (step (r 0) W) hG.2 g hg hA
      have h := fun s => hG.1 s A hAD ha ⟨N' s, hN' s⟩
      choose g0 hg0 using fun s => (h s).1
      choose g1 hg1 using fun s => (h s).2
      refine ⟨fun s => if s 0 then g1 (Fin.tail s) else g0 (Fin.tail s), fun s => ?_, ?_⟩
      · have e : s = Fin.cons (s 0) (Fin.tail s) := (Fin.cons_self_tail s).symm
        cases hb : s 0
        · have := hg0 (Fin.tail s); rw [← hb, ← e] at this; simpa [hb] using this
        · have := hg1 (Fin.tail s); rw [← hb, ← e] at this; simpa [hb] using this
      · rw [← hf]; show fold m _ _ = _
        congr 1; funext s
        simp only [step, Fin.cons_zero, Fin.tail_cons, ite_true, Bool.false_eq_true, ite_false]
        refine eq_of_agree (A := A) (lt_of_lt_of_le (natDegree_line _ (hg0 s).1 (hg1 s).1) hk)
          (lt_of_lt_of_le (hN' s).1 hk) fun x hx => ?_
        rw [← (hN' s).2 x hx]
        simp [step, (hg0 s).2 x hx, (hg1 s).2 x hx, smul_eq_C_mul]

/-! ## Pointwise relation on the agreement set => identity in F[X] -/

/-- Any polynomial relation Φ in (rows, X) (variables σ; take one N i = X) holds on A iff it holds in F[X], below the degree bound. -/
theorem phi_identity {σ : Type*} (Φ : MvPolynomial σ F) (N : σ → F[X]) (w : σ → F → F)
    (A : Finset F) (hw : ∀ i, Agr A (w i) (N i))
    (hdeg : (MvPolynomial.aeval N Φ).natDegree < A.card) :
    (∀ x ∈ A, MvPolynomial.eval (fun i => w i x) Φ = 0) ↔ MvPolynomial.aeval N Φ = 0 := by
  have key : ∀ x ∈ A, (MvPolynomial.aeval N Φ).eval x = MvPolynomial.eval (fun i => w i x) Φ := by
    intro x hx
    have e : (fun i => w i x) = fun i => (N i).eval x := funext fun i => hw i x hx
    rw [e]; clear hdeg
    induction Φ using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  constructor
  · intro h
    exact eq_of_agree hdeg (by simpa using lt_of_le_of_lt (Nat.zero_le _) hdeg)
      fun x hx => by simp [key x hx, h x hx]
  · intro h x hx; rw [← key x hx, h, eval_zero]

/-- P*Q = R*S from 2k-1 points (covers Union, Diff, Split, Subset, Copy, Equal). -/
theorem prod_identity {k : ℕ} {A : Finset F} (hA : 2*k ≤ A.card + 1) {P Q R S : F[X]}
    (hP : P.natDegree < k) (hQ : Q.natDegree < k) (hR : R.natDegree < k) (hS : S.natDegree < k)
    (h : ∀ x ∈ A, P.eval x * Q.eval x = R.eval x * S.eval x) : P * Q = R * S := by
  have h1 := natDegree_mul_le (p := P) (q := Q)
  have h2 := natDegree_mul_le (p := R) (q := S)
  exact eq_of_agree (A := A) (by omega) (by omega) fun x hx => by simp [h x hx]

theorem union_identity {k : ℕ} {A : Finset F} (hA : 2*k ≤ A.card + 1) {O L R : F[X]}
    {wL wR : F → F} (hO : O.natDegree < k) (hL : L.natDegree < k) (hR : R.natDegree < k)
    (aL : Agr A wL L) (aR : Agr A wR R) (h : ∀ x ∈ A, O.eval x = wL x * wR x) : O = L * R := by
  have := prod_identity hA (P := O) (Q := 1) hO (by simp; omega) hL hR
    fun x hx => by simp [h x hx, aL x hx, aR x hx]
  simpa using this

theorem diff_identity {k : ℕ} {A : Finset F} (hA : 2*k ≤ A.card + 1) {O L R : F[X]}
    {wL wR : F → F} (hO : O.natDegree < k) (hL : L.natDegree < k) (hR : R.natDegree < k)
    (aL : Agr A wL L) (aR : Agr A wR R) (h : ∀ x ∈ A, wR x * O.eval x = wL x) : R * O = L := by
  have := prod_identity hA (P := R) (Q := O) (R := L) (S := 1) hR hO hL (by simp; omega)
    fun x hx => by simp [← h x hx, ← aL x hx, ← aR x hx]
  simpa using this

/-- Split with a sent (absorbed) value a_x per point -/
theorem split_identity {k : ℕ} {A : Finset F} (hA : 2*k ≤ A.card + 1) {O0 O1 L : F[X]}
    {wL : F → F} (h0 : O0.natDegree < k) (h1 : O1.natDegree < k) (hL : L.natDegree < k)
    (aL : Agr A wL L) (h : ∀ x ∈ A, ∃ a, O0.eval x = a ∧ a * O1.eval x = wL x) : O0 * O1 = L :=
  diff_identity hA (wR := fun x => O0.eval x) h1 hL h0 aL (fun _ _ => rfl)
    fun x hx => by obtain ⟨a, rfl, h⟩ := h x hx; exact h

/-- MCA + fold agreement + Union relation on ONE set A of >= max(a, 2k-1)
points gives codewords N with fold N = g and O = N_L * N_R in F[X]. -/
theorem agreement_union {k a m : ℕ} {D A : Finset F} (hAD : A ⊆ D) (ha : a ≤ A.card)
    (hA : 2*k ≤ A.card + 1) (r : Fin m → F) (W : (Fin m → Bool) → F → F) (hG : Good k a D m r W)
    (g O : F[X]) (hg : g.natDegree < k) (hO : O.natDegree < k) (iL iR : Fin m → Bool)
    (h : ∀ x ∈ A, fold m r W x = g.eval x ∧ O.eval x = W iL x * W iR x) :
    ∃ N : (Fin m → Bool) → F[X], (∀ s, (N s).natDegree < k ∧ Agr A (W s) (N s)) ∧
      fold m r N = g ∧ O = N iL * N iR := by
  obtain ⟨N, hN, hf⟩ := mca_lift hAD ha (by omega) m r W hG g hg fun x hx => (h x hx).1
  exact ⟨N, hN, hf, union_identity hA hO (hN iL).1 (hN iR).1 (hN iL).2 (hN iR).2
    fun x hx => (h x hx).2⟩

/-- pin round: points ζ at which two different members of a list of stacks agree on all rows -/
theorem pin_count [DecidableEq F] {ι : Type*} {k : ℕ} (Lam : Finset (ι → F[X]))
    (hdeg : ∀ M ∈ Lam, ∀ i, (M i).natDegree < k) (Z : Finset F)
    (hZ : ∀ z ∈ Z, ∃ M ∈ Lam, ∃ M' ∈ Lam, M ≠ M' ∧ ∀ i, (M i).eval z = (M' i).eval z) :
    Z.card ≤ Lam.card.choose 2 * (k - 1) := by
  classical
  let bad : Finset (ι → F[X]) → Finset F := fun P =>
    Z.filter fun z => ∀ M ∈ P, ∀ M' ∈ P, ∀ i, (M i).eval z = (M' i).eval z
  have hsub : Z ⊆ (Lam.powersetCard 2).biUnion bad := by
    intro z hz
    obtain ⟨M, hM, M', hM', hne, h⟩ := hZ z hz
    refine Finset.mem_biUnion.2 ⟨{M, M'}, Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
    · simp only [bad, Finset.mem_filter, hz, true_and, Finset.mem_insert, Finset.mem_singleton]
      rintro _ (rfl | rfl) _ (rfl | rfl) i <;> simp [h i]
  refine (Finset.card_le_card hsub).trans ?_
  rw [← Finset.card_powersetCard]
  refine Finset.card_biUnion_le_card_mul _ _ _ fun P hP => ?_
  obtain ⟨hPL, hP2⟩ := Finset.mem_powersetCard.1 hP
  obtain ⟨M, M', hne, rfl⟩ := Finset.card_eq_two.1 hP2
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  by_contra hc
  have d1 := hdeg M (hPL (by simp)) i
  have d2 := hdeg M' (hPL (by simp)) i
  exact hi (eq_of_agree (A := bad {M, M'}) (by omega) (by omega) fun x hx =>
    (Finset.mem_filter.1 hx).2 M (by simp) M' (by simp) i)

/-- pin round, full count: points where two different members agree on all rows, or where a
member's nonzero relation polynomial Ψ M (degree ≤ d) vanishes -/
theorem pin_count_psi [DecidableEq F] {ι : Type*} {k d : ℕ} (Lam : Finset (ι → F[X]))
    (hdeg : ∀ M ∈ Lam, ∀ i, (M i).natDegree < k) (Ψ : (ι → F[X]) → F[X])
    (hΨ : ∀ M ∈ Lam, (Ψ M).natDegree ≤ d) (Z : Finset F)
    (hZ : ∀ z ∈ Z, (∃ M ∈ Lam, ∃ M' ∈ Lam, M ≠ M' ∧ ∀ i, (M i).eval z = (M' i).eval z) ∨
      ∃ M ∈ Lam, Ψ M ≠ 0 ∧ (Ψ M).eval z = 0) :
    Z.card ≤ Lam.card.choose 2 * (k - 1) + Lam.card * d := by
  classical
  let Z1 := Z.filter fun z => ∃ M ∈ Lam, ∃ M' ∈ Lam, M ≠ M' ∧ ∀ i, (M i).eval z = (M' i).eval z
  let Z2 := Lam.biUnion fun M => Z.filter fun z => Ψ M ≠ 0 ∧ (Ψ M).eval z = 0
  have hsub : Z ⊆ Z1 ∪ Z2 := by
    intro z hz
    rcases hZ z hz with h | ⟨M, hM, h⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hz, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨M, hM, Finset.mem_filter.2 ⟨hz, h⟩⟩)
  have h1 : Z1.card ≤ Lam.card.choose 2 * (k - 1) :=
    pin_count Lam hdeg Z1 fun z hz => (Finset.mem_filter.1 hz).2
  have h2 : Z2.card ≤ Lam.card * d := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun M hM => ?_
    by_cases h0 : Ψ M = 0
    · simp [h0]
    · calc _ ≤ (Ψ M).roots.toFinset.card := Finset.card_le_card fun z hz =>
            Multiset.mem_toFinset.2 ((mem_roots h0).2 (Finset.mem_filter.1 hz).2.2)
        _ ≤ Multiset.card (Ψ M).roots := Multiset.toFinset_card_le _
        _ ≤ (Ψ M).natDegree := card_roots' _
        _ ≤ d := hΨ M hM
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2))

/-! ## Semantics -/

noncomputable def fS (S : Multiset F) : F[X] := (S.map fun t => X - C t).prod

/-- the degree of f_S is |S| -/
theorem natDegree_fS (S : Multiset F) : (fS S).natDegree = Multiset.card S :=
  natDegree_multiset_prod_X_sub_C_eq_card S

/-- f_{S+T} = f_S f_T -/
theorem fS_add (S T : Multiset F) : fS (S + T) = fS S * fS T := by
  simp only [fS, Multiset.map_add, Multiset.prod_add]

/-- Insert of a multiset T of any size from k + |T| points: O = L * f_T -/
theorem insertAll_identity {k : ℕ} {A : Finset F} {O L : F[X]}
    {wL : F → F} {T : Multiset F} (hO : O.natDegree < k) (hL : L.natDegree < k)
    (hT : k + Multiset.card T ≤ A.card) (aL : Agr A wL L)
    (h : ∀ x ∈ A, O.eval x = wL x * (fS T).eval x) : O = L * fS T := by
  have := natDegree_mul_le (p := L) (q := fS T)
  rw [natDegree_fS] at this
  exact eq_of_agree (A := A) (by omega) (by omega) fun x hx => by simp [h x hx, aL x hx]

/-- the SET invariant: p = c * f_S, c ≠ 0 -/
def IsSet (p : F[X]) (S : Multiset F) : Prop := ∃ c : F, c ≠ 0 ∧ p = C c * fS S

theorem fS_monic (S : Multiset F) : (fS S).Monic := monic_multisetProd_X_sub_C S
theorem fS_roots (S : Multiset F) : (fS S).roots = S := roots_multiset_prod_X_sub_C S

theorem isSet_iff {p : F[X]} {S : Multiset F} :
    IsSet p S ↔ p ≠ 0 ∧ p.roots = S ∧ S.card = p.natDegree := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨mul_ne_zero (by simpa) (fS_monic S).ne_zero, by rw [roots_C_mul _ hc, fS_roots], ?_⟩
    rw [natDegree_C_mul hc, fS, natDegree_multiset_prod_X_sub_C_eq_card]
  · rintro ⟨h0, rfl, hc⟩
    exact ⟨p.leadingCoeff, by simpa, (C_leadingCoeff_mul_prod_multiset_X_sub_C hc).symm⟩

theorem IsSet.unique {p : F[X]} {S T : Multiset F} (h : IsSet p S) (h' : IsSet p T) : S = T :=
  (isSet_iff.1 h).2.1.symm.trans (isSet_iff.1 h').2.1
theorem isSet_base (S : Multiset F) : IsSet (fS S) S := ⟨1, one_ne_zero, by simp⟩

/-- Union -/
theorem IsSet.mul {p q : F[X]} {S T : Multiset F} (h : IsSet p S) (h' : IsSet q T) :
    IsSet (p * q) (S + T) := by
  obtain ⟨c, hc, rfl⟩ := h; obtain ⟨d, hd, rfl⟩ := h'
  exact ⟨c * d, mul_ne_zero hc hd, by simp [fS]; ring⟩
/-- Insert -/
theorem IsSet.insert {p : F[X]} {S : Multiset F} (h : IsSet p S) (t : F) :
    IsSet (p * (X - C t)) (t ::ₘ S) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc, by simp [fS]; ring⟩
/-- Split / Subset: both factors of a SET row are SET rows and partition it -/
theorem IsSet.split {p q : F[X]} {S : Multiset F} (h : IsSet (p * q) S) :
    IsSet p p.roots ∧ IsSet q q.roots ∧ p.roots + q.roots = S := by
  obtain ⟨h0, hr, hc⟩ := isSet_iff.1 h
  have hp := left_ne_zero_of_mul h0
  have hq := right_ne_zero_of_mul h0
  rw [roots_mul h0] at hr
  rw [← hr, natDegree_mul hp hq, Multiset.card_add] at hc
  have := card_roots' p; have := card_roots' q
  exact ⟨isSet_iff.2 ⟨hp, rfl, by omega⟩, isSet_iff.2 ⟨hq, rfl, by omega⟩, hr⟩
/-- Diff -/
theorem IsSet.diff [DecidableEq F] {L R O : F[X]} {S T : Multiset F} (hL : IsSet L S)
    (hR : IsSet R T) (h : R * O = L) : T ≤ S ∧ IsSet O (S - T) := by
  obtain ⟨h1, h2, h3⟩ := (h ▸ hL : IsSet (R * O) S).split
  rw [h1.unique hR] at h3
  subst h3
  exact ⟨Multiset.le_add_right _ _, by simpa using h2⟩
/-- Mem and non-membership ignore the scale c -/
theorem IsSet.mem_iff {p : F[X]} {S : Multiset F} (h : IsSet p S) (x : F) :
    p.eval x = 0 ↔ x ∈ S := by
  obtain ⟨h0, rfl, _⟩ := isSet_iff.1 h
  simp [mem_roots h0]
/-- Part, given the root conditions that the partition hints give -/
theorem IsSet.part {p q : F[X]} {S : Multiset F} (P : F → Prop) [DecidablePred P]
    (h : IsSet (p * q) S) (hp : ∀ t, p.IsRoot t → P t) (hq : ∀ t, q.IsRoot t → ¬ P t) :
    IsSet p (S.filter P) := by
  obtain ⟨h1, _, rfl⟩ := h.split
  rw [Multiset.filter_add, Multiset.filter_eq_self.2 fun t ht => hp t (isRoot_of_mem_roots ht),
    Multiset.filter_eq_nil.2 fun t ht => hq t (isRoot_of_mem_roots ht), add_zero]
  exact h1
/-- overflow is rejected -/
theorem IsSet.card_lt {p : F[X]} {S : Multiset F} {k : ℕ} (h : IsSet p S) (hk : p.natDegree < k) :
    S.card < k := (isSet_iff.1 h).2.2 ▸ hk
/-- a monic SET row is exactly f_S -/
theorem IsSet.eq_of_monic {p : F[X]} {S : Multiset F} (h : IsSet p S) (hm : p.Monic) : p = fS S := by
  obtain ⟨_, rfl, hc⟩ := isSet_iff.1 h
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc).symm
/-! ## Typed slots and induction over a DAG -/
inductive Ty | set | poly | hint | dead

inductive Rule (H F : Type*)
  | base (T : Multiset F)
  | union (l r : H) | diff (l r : H) | insert (l : H) (T : Multiset F) | copy (l : H)
  | split (l sib : H) | subset (l r sib : H) | part (l sib : H) (P : F → Prop)
  | part2 (l r sib : H) (P : F → Prop)

/-- H = handles (acc, slot), any type, any sharing. val = the unique extracted row,
word = the committed row, an arbitrary function. -/
structure Dag (H F : Type*) [Field F] where
  depth : H → ℕ
  ty : H → Ty
  rule : H → Rule H F
  val : H → F[X]
  word : H → F → F

namespace Dag
variable {H : Type*} (G : Dag H F) (k : ℕ) (Adm : F → Prop)

/-- h reads row l on the set A: type check, depth check, and agreement (checked_of_step) -/
def Reads (h l : H) (A : Finset F) : Prop :=
  G.ty l = .set ∧ G.depth l < G.depth h ∧ Agr A (G.word l) (G.val l)

/-- mca_lift joined to the graph: Good, fold agreement with g on A and binding give the
agreement part of Reads for every row word of the step -/
theorem checked_of_step {a m : ℕ} {D A : Finset F} (hAD : A ⊆ D) (ha : a ≤ A.card)
    (hk : k ≤ A.card) (r : Fin m → F) (row : (Fin m → Bool) → H)
    (hG : Good k a D m r fun s => G.word (row s)) (g : F[X]) (hg : g.natDegree < k)
    (hA : Agr A (fold m r fun s => G.word (row s)) g)
    (hbind : ∀ N : (Fin m → Bool) → F[X],
      (∀ s, (N s).natDegree < k ∧ Agr A (G.word (row s)) (N s)) →
      fold m r N = g → N = fun s => G.val (row s)) :
    ∀ s, Agr A (G.word (row s)) (G.val (row s)) := by
  obtain ⟨N, hN, hf⟩ := mca_lift hAD ha hk m r _ hG g hg hA
  have e := hbind N hN hf
  intro s
  have h := (hN s).2
  rw [e] at h
  exact h

/-- what a step without bad challenges establishes for output row h: relations hold POINTWISE, on the
WORDS, on a set of more than 2k points, and for an insertion of T at least k + |T|. sib has no type or depth condition. -/
def Checked (h : H) : Prop := ∃ A : Finset F, 2*k < A.card ∧
  match G.rule h with
  | .base T => G.val h = fS T ∧ ∀ t ∈ T, Adm t
  | .union l r => G.Reads h l A ∧ G.Reads h r A ∧
      ∀ x ∈ A, (G.val h).eval x = G.word l x * G.word r x
  | .diff l r => G.Reads h l A ∧ G.Reads h r A ∧
      ∀ x ∈ A, G.word r x * (G.val h).eval x = G.word l x
  | .insert l T => G.Reads h l A ∧ (∀ t ∈ T, Adm t) ∧ k + Multiset.card T ≤ A.card ∧
      ∀ x ∈ A, (G.val h).eval x = G.word l x * (fS T).eval x
  | .copy l => G.Reads h l A ∧ ∀ x ∈ A, (G.val h).eval x = G.word l x
  | .split l s => G.Reads h l A ∧
      ∀ x ∈ A, (G.val h).eval x * (G.val s).eval x = G.word l x
  | .subset l r s => G.Reads h l A ∧ G.Reads h r A ∧
      ∀ x ∈ A, (G.val h).eval x * (G.val s).eval x = G.word l x * G.word r x
  | .part l s P => G.Reads h l A ∧
      (∀ x ∈ A, (G.val h).eval x * (G.val s).eval x = G.word l x) ∧
      (∀ t, (G.val h).IsRoot t → P t) ∧ ∀ t, (G.val s).IsRoot t → ¬ P t
  | .part2 l r s P => G.Reads h l A ∧ G.Reads h r A ∧
      (∀ x ∈ A, (G.val h).eval x * (G.val s).eval x = G.word l x * G.word r x) ∧
      (∀ t, (G.val h).IsRoot t → P t) ∧ ∀ t, (G.val s).IsRoot t → ¬ P t

open Classical in
/-- the asserted multiset statement at h -/
def Rel (S : H → Multiset F) (h : H) : Prop :=
  match G.rule h with
  | .base T => S h = T
  | .union l r => S h = S l + S r
  | .diff l r => S r ≤ S l ∧ S h = S l - S r
  | .insert l T => S h = S l + T
  | .copy l => S h = S l
  | .split l s => S h + S s = S l
  | .subset l r s => S h + S s = S l + S r
  | .part l _ P => S h = (S l).filter P
  | .part2 l r _ P => S h = (S l + S r).filter P

def Valid : Prop := (∀ h, (G.val h).natDegree < k) ∧ ∀ h, G.ty h = .set → G.Checked k Adm h

/-- Soundness over a DAG of any depth and sharing: every SET row is c f_S, c ≠ 0, |S| < k,
S admitted, and every asserted multiset relation holds, for S = roots. -/
theorem sound (hV : G.Valid k Adm) (h : H) (hs : G.ty h = .set) :
    IsSet (G.val h) (G.val h).roots ∧ (∀ t ∈ (G.val h).roots, Adm t) ∧
      (G.val h).roots.card < k ∧ G.Rel (fun h => (G.val h).roots) h := by
  classical
  induction hd : G.depth h using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  subst hd
  have d := hV.1
  have I : ∀ {l A}, G.Reads h l A → IsSet (G.val l) (G.val l).roots ∧
      (∀ t ∈ (G.val l).roots, Adm t) := fun r =>
    let x := ih _ r.2.1 _ r.1 rfl; ⟨x.1, x.2.1⟩
  suffices H : ∃ S, IsSet (G.val h) S ∧ (∀ t ∈ S, Adm t) ∧
      ((G.val h).roots = S → G.Rel (fun h => (G.val h).roots) h) by
    obtain ⟨S, h1, h2, h3⟩ := H
    have e := (isSet_iff.1 h1).2.1
    exact ⟨e ▸ h1, e ▸ h2, e ▸ h1.card_lt (d h), h3 e⟩
  obtain ⟨A, hA, hc⟩ := hV.2 h hs
  have hA' : 2*k ≤ A.card + 1 := by omega
  unfold Rel
  cases hr : G.rule h <;> rw [hr] at hc <;> simp only at hc ⊢
  case base T => exact ⟨T, hc.1 ▸ isSet_base T, hc.2, id⟩
  case union l r =>
    obtain ⟨a, b, c⟩ := hc
    have e := union_identity hA' (d h) (d l) (d r) a.2.2 b.2.2 c
    refine ⟨_, e ▸ (I a).1.mul (I b).1, fun t ht => ?_, id⟩
    rcases Multiset.mem_add.1 ht with x | x
    exacts [(I a).2 t x, (I b).2 t x]
  case diff l r =>
    obtain ⟨a, b, c⟩ := hc
    have e := (I a).1.diff (I b).1 (diff_identity hA' (d h) (d l) (d r) a.2.2 b.2.2 c)
    exact ⟨_, e.2, fun t ht => (I a).2 t (Multiset.mem_of_le (Multiset.sub_le_self _ _) ht),
      fun x => ⟨e.1, x⟩⟩
  case insert l T =>
    obtain ⟨a, b, hT, c⟩ := hc
    have e := insertAll_identity (d h) (d l) hT a.2.2 c
    refine ⟨_, e ▸ (I a).1.mul (isSet_base T), fun u hu => ?_, id⟩
    rcases Multiset.mem_add.1 hu with x | x
    exacts [(I a).2 u x, b u x]
  case copy l =>
    obtain ⟨a, c⟩ := hc
    have := d h; have := d l
    have e : G.val h = G.val l := eq_of_agree (A := A) (by omega) (by omega)
      fun x hx => (c x hx).trans (a.2.2 x hx)
    exact ⟨_, e ▸ (I a).1, (I a).2, id⟩
  case split l s =>
    obtain ⟨a, c⟩ := hc
    have e := split_identity hA' (d h) (d s) (d l) a.2.2 fun x hx => ⟨_, rfl, c x hx⟩
    have q : IsSet (G.val h * G.val s) (G.val l).roots := by rw [e]; exact (I a).1
    obtain ⟨h1, _, h3⟩ := q.split
    exact ⟨_, h1, fun t ht => (I a).2 t (h3 ▸ Multiset.mem_add.2 (.inl ht)), fun _ => h3⟩
  case subset l r s =>
    obtain ⟨a, b, c⟩ := hc
    have e := prod_identity hA' (d h) (d s) (d l) (d r)
      fun x hx => by rw [c x hx, a.2.2 x hx, b.2.2 x hx]
    have q : IsSet (G.val h * G.val s) ((G.val l).roots + (G.val r).roots) := by
      rw [e]; exact (I a).1.mul (I b).1
    obtain ⟨h1, _, h3⟩ := q.split
    refine ⟨_, h1, fun t ht => ?_, fun _ => h3⟩
    have : t ∈ (G.val l).roots + (G.val r).roots := h3 ▸ Multiset.mem_add.2 (.inl ht)
    rcases Multiset.mem_add.1 this with x | x
    exacts [(I a).2 t x, (I b).2 t x]
  case part l s P =>
    obtain ⟨a, c, p, q⟩ := hc
    have e := split_identity hA' (d h) (d s) (d l) a.2.2 fun x hx => ⟨_, rfl, c x hx⟩
    have z : IsSet (G.val h * G.val s) (G.val l).roots := by rw [e]; exact (I a).1
    exact ⟨_, z.part P p q, fun t ht => (I a).2 t (Multiset.mem_of_mem_filter ht), id⟩
  case part2 l r s P =>
    obtain ⟨a, b, c, p, q⟩ := hc
    have e := prod_identity hA' (d h) (d s) (d l) (d r)
      fun x hx => by rw [c x hx, a.2.2 x hx, b.2.2 x hx]
    have z : IsSet (G.val h * G.val s) ((G.val l).roots + (G.val r).roots) := by
      rw [e]; exact (I a).1.mul (I b).1
    refine ⟨_, z.part P p q, fun t ht => ?_, id⟩
    rcases Multiset.mem_add.1 (Multiset.mem_of_mem_filter ht) with x | x
    exacts [(I a).2 t x, (I b).2 t x]

open Classical in
/-- the game's reference assignment: computed from the boundary lists by the asserted operations
(free Split/Subset outputs are the prover's choice, by definition the roots) -/
def Ref (σ : H → Multiset F) (h : H) : Prop :=
  match G.rule h with
  | .base T => σ h = T
  | .union l r => σ h = σ l + σ r
  | .diff l r => σ h = σ l - σ r
  | .insert l T => σ h = σ l + T
  | .copy l => σ h = σ l
  | .split _ _ => σ h = (G.val h).roots
  | .subset _ _ _ => σ h = (G.val h).roots
  | .part l _ P => σ h = (σ l).filter P
  | .part2 l r _ P => σ h = (σ l + σ r).filter P

theorem roots_eq_ref (hV : G.Valid k Adm) (σ : H → Multiset F)
    (hσ : ∀ h, G.ty h = .set → G.Ref σ h) (h : H) (hs : G.ty h = .set) :
    (G.val h).roots = σ h := by
  induction hd : G.depth h using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  subst hd
  have I : ∀ {l A}, G.Reads h l A → (G.val l).roots = σ l := fun r => ih _ r.2.1 _ r.1 rfl
  have R := (G.sound k Adm hV h hs).2.2.2
  have Q := hσ h hs
  obtain ⟨A, -, hc⟩ := hV.2 h hs
  unfold Rel at R; unfold Ref at Q
  cases hr : G.rule h <;> rw [hr] at hc R Q <;> simp only at hc R Q
  case base => rw [R, Q]
  case union => rw [R, Q, I hc.1, I hc.2.1]
  case diff => rw [R.2, Q, I hc.1, I hc.2.1]
  case insert => rw [R, Q, I hc.1]
  case copy => rw [R, Q, I hc.1]
  case split => exact Q.symm
  case subset => exact Q.symm
  case part => rw [R, Q, I hc.1]
  case part2 => rw [R, Q, I hc.1, I hc.2.1]

/-- the game, deterministic part: membership, non-membership, the multiset of a row equal to f_T, and equality of multisets -/
theorem set_row_conclusions (hV : G.Valid k Adm) (σ : H → Multiset F)
    (hσ : ∀ h, G.ty h = .set → G.Ref σ h) (h : H) (hs : G.ty h = .set) :
    (∀ x, (G.val h).eval x = 0 ↔ x ∈ σ h) ∧ (∀ T, G.val h = fS T → σ h = T) ∧
    (∀ h', G.ty h' = .set → G.val h = G.val h' → σ h = σ h') := by
  have e := G.roots_eq_ref k Adm hV σ hσ
  refine ⟨fun x => e h hs ▸ (G.sound k Adm hV h hs).1.mem_iff x, fun T hT => ?_, fun h' s' x => ?_⟩
  · rw [← e h hs, hT, fS_roots]
  · rw [← e h hs, ← e h' s', x]

/-- terminal checks on WORDS with no SET output: Equal (0 = W_l - W_r) and the subset test
(W_r * Y = W_l, Y any row of degree < k) -/
theorem terminal (hV : G.Valid k Adm) (σ : H → Multiset F)
    (hσ : ∀ h, G.ty h = .set → G.Ref σ h) {h l r : H} {A : Finset F} (hA : 2*k < A.card)
    (a : G.Reads h l A) (b : G.Reads h r A) :
    ((∀ x ∈ A, G.word l x = G.word r x) → σ l = σ r) ∧
    (∀ Y : F[X], Y.natDegree < k → (∀ x ∈ A, G.word r x * Y.eval x = G.word l x) → σ r ≤ σ l) := by
  classical
  have e := G.roots_eq_ref k Adm hV σ hσ
  have dl := hV.1 l; have dr := hV.1 r
  rw [← e l a.1, ← e r b.1]
  refine ⟨fun c => ?_, fun Y hY c => ?_⟩
  · rw [eq_of_agree (A := A) (p := G.val l) (q := G.val r) (by omega) (by omega)
      fun x hx => by rw [← a.2.2 x hx, ← b.2.2 x hx, c x hx]]
  · exact ((G.sound k Adm hV l a.1).1.diff (G.sound k Adm hV r b.1).1
      (diff_identity (by omega) hY dl dr a.2.2 b.2.2 c)).1

/-- c = 1 is kept when no SET row comes from Split/Subset/Part -/
theorem monic (hV : G.Valid k Adm)
    (hn : ∀ h, G.ty h = .set → match G.rule h with
      | .split .. => False | .subset .. => False | .part .. => False | .part2 .. => False
      | _ => True)
    (h : H) (hs : G.ty h = .set) : (G.val h).Monic := by
  induction hd : G.depth h using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  subst hd
  have d := hV.1
  have I : ∀ {l A}, G.Reads h l A → (G.val l).Monic := fun r => ih _ r.2.1 _ r.1 rfl
  have Q := hn h hs
  obtain ⟨A, hA, hc⟩ := hV.2 h hs
  have hA' : 2*k ≤ A.card + 1 := by omega
  cases hr : G.rule h <;> rw [hr] at hc Q <;> simp only at hc Q
  case base T => exact hc.1 ▸ fS_monic T
  case union l r =>
    rw [union_identity hA' (d h) (d l) (d r) hc.1.2.2 hc.2.1.2.2 hc.2.2]
    exact (I hc.1).mul (I hc.2.1)
  case diff l r =>
    have e := diff_identity hA' (d h) (d l) (d r) hc.1.2.2 hc.2.1.2.2 hc.2.2
    exact (I hc.2.1).of_mul_monic_left (e ▸ I hc.1)
  case insert l T =>
    rw [insertAll_identity (d h) (d l) hc.2.2.1 hc.1.2.2 hc.2.2.2]
    exact (I hc.1).mul (fS_monic T)
  case copy l =>
    have := d h; have := d l
    rw [eq_of_agree (A := A) (p := G.val h) (q := G.val l) (by omega) (by omega)
      fun x hx => (hc.2 x hx).trans (hc.1.2.2 x hx)]
    exact I hc.1
end Dag

/-! ## Why the conditions are needed -/
/-- Split scale is adversarial: any c ≠ 0 -/
theorem split_scale (S T : Multiset F) {c : F} (hc : c ≠ 0) :
    (C c * fS S) * (C c⁻¹ * fS T) = fS (S + T) := by
  have : (C c * C c⁻¹ : F[X]) = 1 := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
  calc _ = (C c * C c⁻¹) * (fS S * fS T) := by ring
    _ = _ := by rw [this]; simp [fS]
/-- An insertion of k or more elements into a nonzero row fails at one of any k + |T| points -/
theorem insert_overflow {k : ℕ} {A : Finset F} {O L : F[X]} {T : Multiset F} (hO : O.natDegree < k)
    (hL : L.natDegree < k) (h0 : L ≠ 0) (hk : k ≤ Multiset.card T) (hT : k + Multiset.card T ≤ A.card) :
    ∃ x ∈ A, O.eval x ≠ L.eval x * (fS T).eval x := by
  by_contra! h
  have e := insertAll_identity hO hL hT (fun _ _ => rfl) h
  rw [e, natDegree_mul h0 (fS_monic T).ne_zero, natDegree_fS] at hO
  omega
/-- k + |T| points is tight: on the k - 1 + |T| points of B and T, O = 0 passes the Insert check -/
theorem insert_tight [DecidableEq F] {k : ℕ} (B T : Finset F) (hB : B.card < k) :
    ∃ L : F[X], L.natDegree < k ∧ (0 : F[X]) ≠ L * fS T.val ∧
      ∀ x ∈ B ∪ T, (0 : F[X]).eval x = L.eval x * (fS T.val).eval x := by
  refine ⟨fS B.val, by rw [natDegree_fS]; exact hB, ((fS_monic _).mul (fS_monic _)).ne_zero.symm, fun x hx => ?_⟩
  rcases Finset.mem_union.1 hx with h | h
  · rw [((isSet_base B.val).mem_iff x).2 h]; simp
  · rw [((isSet_base T.val).mem_iff x).2 h]; simp
/-- 2k-1 points is tight: on any 2k-2 points O = 0 passes the Union check with L*R ≠ 0 -/
theorem union_tight [DecidableEq F] {k : ℕ} (B B' : Finset F) (hB : B.card < k) (hB' : B'.card < k) :
    ∃ L R : F[X], L.natDegree < k ∧ R.natDegree < k ∧ (0 : F[X]) ≠ L * R ∧
      ∀ x ∈ B ∪ B', (0 : F[X]).eval x = L.eval x * R.eval x := by
  refine ⟨fS B.val, fS B'.val, (isSet_iff.1 (isSet_base B.val)).2.2 ▸ hB,
    (isSet_iff.1 (isSet_base B'.val)).2.2 ▸ hB', ((fS_monic _).mul (fS_monic _)).ne_zero.symm, ?_⟩
  intro x hx
  rcases Finset.mem_union.1 hx with h | h
  · rw [((isSet_base B.val).mem_iff x).2 h]; simp
  · rw [((isSet_base B'.val).mem_iff x).2 h]; simp
/-- non-vacuity of the MCA hypothesis: honest codeword pairs satisfy it for every challenge -/
theorem mca_honest {k a : ℕ} {D : Finset F} {p q : F[X]} (hp : p.natDegree < k)
    (hq : q.natDegree < k) (r : F) : MCA k a D (fun x => p.eval x) (fun x => q.eval x) r :=
  fun _ _ _ _ => ⟨⟨p, hp, fun _ _ => rfl⟩, ⟨q, hq, fun _ _ => rfl⟩⟩
/-- The MCA hypothesis PROVED in the weak regime 3a >= k + 2|D| (distance below a third of the
minimum distance): at most max(1,|D|) bad challenges per pair. In the Johnson regime (treated in
2026/680) MCA stays a hypothesis. -/
theorem mca_bad_count {k a : ℕ} {D : Finset F} (h3 : k + 2 * D.card ≤ 3 * a) (f0 f1 : F → F)
    (Bad : Finset F) (hB : ∀ r ∈ Bad, ¬ MCA k a D f0 f1 r) : Bad.card ≤ max 1 D.card := by
  classical
  have hB' : ∀ r ∈ Bad, ∃ A ⊆ D, a ≤ A.card ∧ ∃ g : F[X], g.natDegree < k ∧
      (∀ x ∈ A, f0 x + r * (f1 x - f0 x) = g.eval x) ∧
      ¬ ((∃ g : F[X], g.natDegree < k ∧ Agr A f0 g) ∧ (∃ g : F[X], g.natDegree < k ∧ Agr A f1 g)) := by
    intro r hr
    by_contra hc
    apply hB r hr
    rintro A hA ha ⟨g, hg, hag⟩
    by_contra hn
    exact hc ⟨A, hA, ha, g, hg, fun x hx => by simpa using hag x hx, hn⟩
  have inter : ∀ A B : Finset F, A ⊆ D → B ⊆ D → A.card + B.card ≤ D.card + (A ∩ B).card := by
    intro A B hA hB
    have := Finset.card_union_add_card_inter A B
    have := Finset.card_le_card (Finset.union_subset hA hB)
    omega
  by_cases h1 : Bad.card ≤ 1
  · exact h1.trans (le_max_left _ _)
  obtain ⟨r1, m1, r2, m2, hne⟩ := Finset.one_lt_card.1 (not_le.1 h1)
  obtain ⟨A1, s1, c1, g1, d1, e1, -⟩ := hB' r1 m1
  obtain ⟨A2, s2, c2, g2, d2, e2, -⟩ := hB' r2 m2
  have hr : r2 - r1 ≠ 0 := sub_ne_zero.2 hne.symm
  obtain ⟨p0, dp0, a0⟩ : ∃ p : F[X], p.natDegree < k ∧ Agr (A1 ∩ A2) f0 p :=
    ⟨_, natDegree_line ((0 - r1) / (r2 - r1)) d1 d2, fun x hx => by
      have hx := Finset.mem_inter.1 hx
      simp only [smul_eq_C_mul, eval_add, eval_mul, eval_C, eval_sub, ← e1 x hx.1, ← e2 x hx.2]
      field_simp; ring⟩
  obtain ⟨p1, dp1, a1⟩ : ∃ p : F[X], p.natDegree < k ∧ Agr (A1 ∩ A2) f1 p :=
    ⟨_, natDegree_line ((1 - r1) / (r2 - r1)) d1 d2, fun x hx => by
      have hx := Finset.mem_inter.1 hx
      simp only [smul_eq_C_mul, eval_add, eval_mul, eval_C, eval_sub, ← e1 x hx.1, ← e2 x hx.2]
      field_simp; ring⟩
  have key : ∀ r ∈ Bad, ∃ x ∈ D, ¬ (f0 x = p0.eval x ∧ f1 x = p1.eval x) ∧
      f0 x + r * (f1 x - f0 x) = p0.eval x + r * (p1.eval x - p0.eval x) := by
    intro r m
    obtain ⟨A, s, c, g, d, e, hn⟩ := hB' r m
    have i1 := inter A1 A2 s1 s2
    have i2 := inter A (A1 ∩ A2) s (Finset.inter_subset_left.trans s1)
    have dl := natDegree_line r dp0 dp1
    have eg : g = p0 + r • (p1 - p0) := eq_of_agree (A := A ∩ (A1 ∩ A2)) (by omega) (by omega)
      fun x hx => by
        have hx := Finset.mem_inter.1 hx
        rw [← e x hx.1, a0 x hx.2, a1 x hx.2]; simp [smul_eq_C_mul]
    by_contra hc
    have : ∀ x ∈ A, f0 x = p0.eval x ∧ f1 x = p1.eval x := fun x hx => by
      by_contra h
      exact hc ⟨x, s hx, h, by rw [e x hx, eg]; simp [smul_eq_C_mul]⟩
    exact hn ⟨⟨p0, dp0, fun x hx => (this x hx).1⟩, ⟨p1, dp1, fun x hx => (this x hx).2⟩⟩
  choose! φ hφ using key
  refine (Finset.card_le_card_of_injOn φ (fun r m => (hφ r m).1) fun r m r' m' e => ?_).trans
    (le_max_right _ _)
  by_contra hrr
  obtain ⟨-, n, q⟩ := hφ r m
  obtain ⟨-, -, q'⟩ := hφ r' m'
  rw [← e] at q'
  have z : (f1 (φ r) - f0 (φ r)) - (p1.eval (φ r) - p0.eval (φ r)) = 0 :=
    (mul_eq_zero.1 (show (r - r') * _ = 0 by linear_combination q - q')).resolve_left
      (sub_ne_zero.2 hrr)
  exact n ⟨by linear_combination q - r * z, by linear_combination q - r * z + z⟩

/-- completeness shape: an honest graph with two bases, a union, a difference and an insert of
admitted multisets of total size below k is Valid for any A with 2k < |A| -/
theorem dag_example (Adm : F → Prop) (S T E : Multiset F) (hS : ∀ t ∈ S, Adm t)
    (hT : ∀ t ∈ T, Adm t) (hE : ∀ t ∈ E, Adm t) (A : Finset F) (k : ℕ)
    (hk : Multiset.card S + Multiset.card T + Multiset.card E < k) (hA : 2*k < A.card) :
    ∃ G : Dag (Fin 5) F, G.Valid k Adm ∧ (∀ h, G.ty h = .set) ∧ G.rule 2 = .union 0 1 ∧
      G.rule 3 = .diff 2 1 ∧ G.rule 4 = .insert 3 E ∧
      G.val 2 = fS (S + T) ∧ G.val 3 = fS S ∧ G.val 4 = fS (S + E) := by
  refine ⟨⟨![0,0,1,2,3], fun _ => .set, ![.base S, .base T, .union 0 1, .diff 2 1, .insert 3 E],
    ![fS S, fS T, fS (S+T), fS S, fS (S+E)],
    fun h x => (![fS S, fS T, fS (S+T), fS S, fS (S+E)] h).eval x⟩,
    ⟨fun h => ?_, fun h _ => ⟨A, hA, ?_⟩⟩, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · match h with
    | 0 => show (fS S).natDegree < k; rw [natDegree_fS]; omega
    | 1 => show (fS T).natDegree < k; rw [natDegree_fS]; omega
    | 2 => show (fS (S+T)).natDegree < k; rw [natDegree_fS, Multiset.card_add]; omega
    | 3 => show (fS S).natDegree < k; rw [natDegree_fS]; omega
    | 4 => show (fS (S+E)).natDegree < k; rw [natDegree_fS, Multiset.card_add]; omega
  · match h with
    | 0 => exact ⟨rfl, hS⟩
    | 1 => exact ⟨rfl, hT⟩
    | 2 =>
      refine ⟨⟨rfl, (by show (0:ℕ) < 1; omega), fun _ _ => rfl⟩,
        ⟨rfl, (by show (0:ℕ) < 1; omega), fun _ _ => rfl⟩, fun x _ => ?_⟩
      show (fS (S+T)).eval x = (fS S).eval x * (fS T).eval x
      rw [fS_add, eval_mul]
    | 3 =>
      refine ⟨⟨rfl, (by show (1:ℕ) < 2; omega), fun _ _ => rfl⟩,
        ⟨rfl, (by show (0:ℕ) < 2; omega), fun _ _ => rfl⟩, fun x _ => ?_⟩
      show (fS T).eval x * (fS S).eval x = (fS (S+T)).eval x
      rw [fS_add, eval_mul, mul_comm]
    | 4 =>
      refine ⟨⟨rfl, (by show (2:ℕ) < 3; omega), fun _ _ => rfl⟩, hE, (by omega), fun x _ => ?_⟩
      show (fS (S+E)).eval x = (fS S).eval x * (fS E).eval x
      rw [fS_add, eval_mul]
/-- Honest words meet `Good` at every depth and for all challenges. -/
theorem good_honest {k a : ℕ} {D : Finset F} : ∀ (m : ℕ) (r : Fin m → F)
    (N : (Fin m → Bool) → F[X]), (∀ s, (N s).natDegree < k) →
    Good k a D m r fun s x => (N s).eval x
  | 0, _, _, _ => trivial
  | m+1, r, N, hN => by
      refine ⟨fun s => mca_honest (hN _) (hN _) (r 0), ?_⟩
      have e : (step (r 0) fun s x => (N s).eval x) = fun s x => (step (r 0) N s).eval x := by
        funext s x; simp [step, smul_eq_C_mul]
      have := good_honest (k := k) (a := a) (D := D) m (Fin.tail r) (step (r 0) N)
        (fun s => natDegree_line _ (hN _) (hN _))
      rw [← e] at this
      exact this

end RowCarry
#print axioms RowCarry.mca_bad_count
#print axioms RowCarry.dag_example
#print axioms RowCarry.mca_lift
#print axioms RowCarry.phi_identity
#print axioms RowCarry.agreement_union
#print axioms RowCarry.diff_identity
#print axioms RowCarry.split_identity
#print axioms RowCarry.pin_count
#print axioms RowCarry.IsSet.diff
#print axioms RowCarry.IsSet.part
#print axioms RowCarry.Dag.sound
#print axioms RowCarry.Dag.roots_eq_ref
#print axioms RowCarry.Dag.set_row_conclusions
#print axioms RowCarry.Dag.monic
#print axioms RowCarry.union_tight
#print axioms RowCarry.split_scale
#print axioms RowCarry.Dag.terminal
#print axioms RowCarry.pin_count_psi
#print axioms RowCarry.natDegree_fS
#print axioms RowCarry.fS_add
#print axioms RowCarry.insertAll_identity
#print axioms RowCarry.insert_overflow
#print axioms RowCarry.insert_tight
#print axioms RowCarry.Dag.checked_of_step
#print axioms RowCarry.good_honest
