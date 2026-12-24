import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LucasLehmer
/-! The pole check: uniqueness of hints, adaptive tests, decoding, and the counting variant. -/
open Polynomial Finset
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace Pole
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I] [DecidableEq K] {x : I → K}
theorem roots_lt (hx : x.Injective) (k : Nat) (P : I → K[X]) (hP : ∀ i, (P i).natDegree ≤ k)
    (i0 : I) (h0 : (P i0).eval (x i0) ≠ 0) (R : Finset K) (hR : ∀ r ∈ R, ∀ i, r ≠ x i)
    (hz : ∀ r ∈ R, ∑ i, (P i).eval r * (r - x i)⁻¹ ^ (k + 1) = 0) :
    R.card < (k + 1) * Fintype.card I := by
  let N : K[X] := ∑ i, P i * ∏ j ∈ univ.erase i, (X - C (x j)) ^ (k + 1)
  have ev : ∀ r, N.eval r = ∑ i, (P i).eval r * ∏ j ∈ univ.erase i, (r - x j) ^ (k + 1) := by
    intro r; simp [N, eval_finset_sum, eval_prod]
  have hN : N ≠ 0 := by
    intro h
    have := ev (x i0)
    rw [h, eval_zero, sum_eq_single i0] at this
    · refine mul_ne_zero h0 (prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ ?_) this.symm
      exact sub_ne_zero.2 fun e => (mem_erase.1 hj).1 (hx e).symm
    · intro i _ hi
      rw [prod_eq_zero (i := i0) (by simp [hi.symm]) (by simp), mul_zero]
    · simp
  have hd : N.natDegree ≤ k + (Fintype.card I - 1) * (k + 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans (add_le_add (hP i) ?_)
    refine (natDegree_prod_le _ _).trans ?_
    simp [natDegree_pow, card_erase_of_mem]
  have hc : R.card ≤ N.natDegree := by
    refine card_le_degree_of_subset_roots fun r hr => (mem_roots hN).2 ?_
    have hr' : r ∈ R := hr
    rw [IsRoot, ev, ← zero_mul (∏ j, (r - x j) ^ (k + 1)), ← hz r hr', sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have : r - x i ≠ 0 := sub_ne_zero.2 (hR r hr' i)
    rw [← mul_prod_erase univ _ (mem_univ i), mul_assoc, ← mul_assoc _ ((r - x i) ^ (k + 1)),
      ← mul_pow, inv_mul_cancel₀ this, one_pow, one_mul]
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card I = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨i0⟩)).symm⟩
  rw [hn] at hd ⊢
  simp only [Nat.add_sub_cancel] at hd
  nlinarith
def pf (x D c : I → K) (r : K) := ∑ i, D i * (r - x i)⁻¹ ^ 2 + ∑ i, c i * (r - x i)⁻¹
/-- uniqueness: two different claims (D,c), (D',c') agree at fewer than 2h points, where h is the number of rows -/
theorem pf_unique (hx : x.Injective) {D c D' c' : I → K} (hne : D ≠ D' ∨ c ≠ c') (R : Finset K)
    (hR : ∀ r ∈ R, ∀ i, r ≠ x i) (hz : ∀ r ∈ R, pf x D c r = pf x D' c' r) :
    R.card < 2 * Fintype.card I := by
  by_cases hD : D = D'
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (hne.resolve_left (not_not.2 hD))
    have := roots_lt hx 0 (fun i => C (c i - c' i)) (fun i => (natDegree_C _).le) i
      (by simpa [sub_eq_zero] using hi) R hR fun r hr => by
        have := hz r hr
        simp only [pf, hD, add_right_inj] at this
        simp only [eval_C, zero_add, pow_one, sub_mul, sum_sub_distrib, this, sub_self]
    omega
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hD
    refine roots_lt hx 1 (fun i => C (D i - D' i) + C (c i - c' i) * (X - C (x i))) (fun i => ?_) i
      (by simpa [sub_eq_zero] using hi) R hR fun r hr => ?_
    · refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; omega) ?_)
      exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C _).le
    · rw [← sub_eq_zero.2 (hz r hr)]
      simp only [pf, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have : r - x i ≠ 0 := sub_ne_zero.2 (hR r hr i)
      simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X]
      linear_combination (c i - c' i) * (r - x i)⁻¹ * mul_inv_cancel₀ this
/-- list hints: two different lists (D = 0) agree at fewer than h points off the rows, where h is the number of rows -/
theorem list_unique (hx : x.Injective) {c c' : I → K} (hne : c ≠ c') (R : Finset K)
    (hR : ∀ r ∈ R, ∀ i, r ≠ x i) (hz : ∀ r ∈ R, pf x 0 c r = pf x 0 c' r) :
    R.card < Fintype.card I := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have := roots_lt hx 0 (fun i => C (c i - c' i)) (fun i => (natDegree_C _).le) i
    (by simpa [sub_eq_zero] using hi) R hR fun r hr => by
      have := hz r hr
      simp only [pf, add_right_inj] at this
      simp only [eval_C, zero_add, pow_one, sub_mul, sum_sub_distrib, this, sub_self]
  omega
variable {Pr Col : Type} [Fintype Pr] (n : Col → I → Nat) (col : Pr → Col) (row : Pr → I)
/-- left side of the test; n y j is the number in column y, row j: a payload, or a count in the counting variant -/
def lhs (x : I → K) (r : K) := ∑ p, (∑ j, (n (col p) j : K) * (r - x j)⁻¹) * (r - x (row p))⁻¹
def cnt (i : I) : Nat := ∑ p with row p = i, n (col p) i
def cc (x : I → K) (u v i : I) : K := (if i = u then (x u - x v)⁻¹ else 0) - if i = v then (x u - x v)⁻¹ else 0
def canon (x : I → K) (i : I) : K := ∑ p, ∑ j, (n (col p) j : K) * cc x (row p) j i
theorem pair (hx : x.Injective) {r} (hr : ∀ i, r ≠ x i) (u v) : (r - x v)⁻¹ * (r - x u)⁻¹ =
    (if v = u then (r - x u)⁻¹ ^ 2 else 0) + ∑ i, cc x u v i * (r - x i)⁻¹ := by
  simp only [cc, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  split_ifs with h
  · subst h; ring
  · have := sub_ne_zero.2 (hr u)
    have := sub_ne_zero.2 (hr v)
    have : x u - x v ≠ 0 := sub_ne_zero.2 fun e => h (hx e).symm
    field_simp
    ring
theorem lhs_pf (hx : x.Injective) {r} (hr : ∀ i, r ≠ x i) :
    lhs n col row x r = pf x (fun i => cnt n col row i) (canon n col row x) r := by
  simp only [lhs, pf, sum_mul, mul_assoc, pair hx hr, mul_add, sum_add_distrib, canon, cnt]
  congr 1
  · simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, Nat.cast_sum, sum_mul]
    rw [← sum_fiberwise univ row]
    exact sum_congr rfl fun i _ => sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]
  · simp only [mul_sum]
    exact (sum_congr rfl fun p _ => sum_comm).trans sum_comm
def passes (x c : I → K) (r : K) : Prop := lhs n col row x r = ∑ i, c i * (r - x i)⁻¹
/-- completeness of the counting variant -/
theorem cp_complete (hx : x.Injective) (h : ∀ p, n (col p) (row p) = 0) {r} (hr : ∀ i, r ≠ x i) :
    passes n col row x (canon n col row x) r := by
  have : ∀ i, cnt n col row i = 0 := fun i =>
    sum_eq_zero fun p hp => by rw [← (mem_filter.1 hp).2, h]
  simp [passes, lhs_pf n col row hx hr, pf, this]
/-- soundness: with at most A probes per row, at most B in each cell, and q = 0 or A B < q (q the characteristic), an occupied probed cell or a wrong c passes at fewer than 2h points, where h is the number of rows -/
theorem cp_sound (q : Nat) [CharP K q] (hx : x.Injective) (A B : Nat) (hAB : q = 0 ∨ A * B < q)
    (hA : ∀ i, (univ.filter (row · = i)).card ≤ A) (hB : ∀ y i, n y i ≤ B) (c : I → K)
    (bad : (∃ p, n (col p) (row p) ≠ 0) ∨ c ≠ canon n col row x) (R : Finset K)
    (hR : ∀ r ∈ R, ∀ i, r ≠ x i) (hp : ∀ r ∈ R, passes n col row x c r) :
    R.card < 2 * Fintype.card I := by
  refine pf_unique hx (D := fun i => cnt n col row i) (c := canon n col row x) (D' := 0) (c' := c)
    (bad.imp ?_ Ne.symm) R hR fun r hr => ?_
  · rintro ⟨p, hp⟩ e
    have h1 : q ∣ cnt n col row (row p) := (CharP.cast_eq_zero_iff K q _).1 (congrFun e (row p))
    have h2 : n (col p) (row p) ≤ cnt n col row (row p) :=
      single_le_sum (f := fun p' => n (col p') (row p)) (fun _ _ => Nat.zero_le _) (by simp)
    have h3 : cnt n col row (row p) ≤ A * B :=
      (sum_le_card_nsmul _ _ B fun _ _ => hB _ _).trans (Nat.mul_le_mul_right _ (hA _))
    rcases hAB with hq | hAB
    · rw [hq] at h1
      have := Nat.eq_zero_of_zero_dvd h1
      omega
    · have := Nat.le_of_dvd (by omega) h1
      omega
  · rw [← lhs_pf n col row hx (hR r hr), hp r hr]; simp [pf]
/-- the modulus p = 2^61 - 1 is prime (Lucas–Lehmer) -/
theorem prime_p : Nat.Prime (2 ^ 61 - 1) :=
  (lucas_lehmer_sufficiency 61 (by simp) (by norm_num) : (mersenne 61).Prime)
/-- the wrap condition 2 n_max (2T - 1) < p at Section 9's n_max, with T = 2^(b_g + b_u), for both sets and both loads -/
theorem wrap_params : 2 * 67500 * (2 * 2 ^ 35 - 1) < 2 ^ 61 - 1 ∧
    2 * 33750000 * (2 * 2 ^ 33 - 1) < 2 ^ 61 - 1 ∧
    2 * 30000 * (2 * 2 ^ 35 - 1) < 2 ^ 61 - 1 ∧
    2 * 15000000 * (2 * 2 ^ 35 - 1) < 2 ^ 61 - 1 := by
  norm_num
/-- with b_g + b_u = 35 the wrap condition allows n_max = 2^24 and fails at 2^24 + 1 and at the first set's higher load -/
theorem wrap_max : 2 * 2 ^ 24 * (2 * 2 ^ 35 - 1) < 2 ^ 61 - 1 ∧
    ¬ (2 * (2 ^ 24 + 1) * (2 * 2 ^ 35 - 1) < 2 ^ 61 - 1) ∧
    ¬ (2 * 33750000 * (2 * 2 ^ 35 - 1) < 2 ^ 61 - 1) := by
  norm_num
/-- row indices below h ≤ p are distinct residues modulo p -/
theorem cast_inj (p h : Nat) (hh : h ≤ p) :
    Function.Injective (fun i : Fin h => ((i : Nat) : ZMod p)) := by
  intro a b e
  have e' := congrArg ZMod.val e
  simp only [ZMod.val_natCast] at e'
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le a.2 hh), Nat.mod_eq_of_lt (lt_of_lt_of_le b.2 hh)] at e'
  exact Fin.ext e'
/-- the rows 0 ≤ X < h' are distinct in F_p for every h' ≤ 2^21, which covers Section 9 -/
theorem rows_inj (h : Nat) (hh : h ≤ 2 ^ 21) :
    Function.Injective (fun i : Fin h => ((i : Nat) : ZMod (2 ^ 61 - 1))) :=
  cast_inj _ _ (hh.trans (by norm_num))
/-- the condition A * B < q is needed: q copies in one cell pass with c = 0 at every point -/
theorem wrap (q : Nat) [CharP K q] (hq : 0 < q) (r : K) :
    q ≠ 0 ∧ passes (fun (_ : Unit) _ => q) (fun (_ : Unit) => ()) (fun _ => ()) (fun _ : Unit => (0 : K)) 0 r := by
  exact ⟨by omega, by simp [passes, lhs]⟩
/-- non-vacuity: rows 0, 1 in Q; occupant in row 1, probe in row 0; canonical c = (-1, 1) -/
example : canon (K := ℚ) (fun (_ : Unit) (b : Bool) => b.toNat) (fun (_ : Unit) => ()) (fun _ => false)
    (fun b => b.toNat) false = -1 := by simp [canon, cc]
/-- adaptivity: attempts depend on earlier answers; good attempts always pass;
a bad one passes at <= B secrets; then at most q B secrets let any bad attempt among q pass -/
def hist {A : Type} (st : List Bool → A) (ans : A → Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => ans (st (hist st ans k)) :: hist st ans k
theorem adaptive {A : Type} (R : Finset K) (st : List Bool → A) (good : A → Bool) (pass : K → A → Bool)
    (B q : Nat) (hg : ∀ r ∈ R, ∀ a, good a → pass r a)
    (hb : ∀ a, good a = false → (R.filter (pass · a)).card ≤ B) :
    (R.filter fun r => ∃ k < q, good (st (hist st (pass r) k)) = false ∧
      pass r (st (hist st (pass r) k))).card ≤ q * B := by
  have sub : (R.filter fun r => ∃ k < q, good (st (hist st (pass r) k)) = false ∧
      pass r (st (hist st (pass r) k))) ⊆ (range q).biUnion fun k =>
      R.filter fun r => good (st (hist st good k)) = false ∧ pass r (st (hist st good k)) := by
    intro r hr
    obtain ⟨hr, k, hk, h⟩ := mem_filter.1 hr
    by_contra hn
    simp only [mem_biUnion, mem_range, mem_filter, not_exists, not_and] at hn
    have : ∀ k ≤ q, hist st (pass r) k = hist st good k := by
      intro k
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih =>
        intro hk
        simp only [hist, ih (by omega)]
        have a := hg r hr (st (hist st good k))
        have b := hn k (by omega) hr
        revert a b
        cases good (st (hist st good k)) <;> cases pass r (st (hist st good k)) <;> simp
    rw [this k hk.le] at h
    exact hn k hk hr h.1 h.2
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ B fun k _ => ?_).trans (by simp))
  cases h : good (st (hist st good k))
  · simpa using hb _ h
  · simp
/-- the history after k + 1 steps records the answer to attempt k in front of the earlier history -/
theorem hist_succ {A : Type} (st : List Bool → A) (ans : A → Bool) (k : Nat) :
    hist st ans (k + 1) = ans (st (hist st ans k)) :: hist st ans k := rfl
/-- the history after k steps has length k -/
theorem hist_length (ans : Nat → Bool) (k : Nat) : (hist List.length ans k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [hist, ih]
/-- tightness of adaptive: trying attempt k at step k, all bad, attempt k passing only at e k, gives B = 1 and exactly q counted points -/
theorem adaptive_tight (R : Finset K) (q : Nat) (e : Fin q → K) (he : e.Injective)
    (hR : ∀ k, e k ∈ R) :
    (∀ a : Nat, (fun _ : Nat => false) a = false →
      (R.filter fun r => decide (∃ k : Fin q, (k : Nat) = a ∧ e k = r)).card ≤ 1) ∧
    (R.filter fun r => ∃ k < q,
      (fun _ : Nat => false) (List.length (hist List.length
        (fun a => decide (∃ j : Fin q, (j : Nat) = a ∧ e j = r)) k)) = false ∧
      decide (∃ j : Fin q, (j : Nat) = List.length (hist List.length
        (fun a => decide (∃ j : Fin q, (j : Nat) = a ∧ e j = r)) k) ∧ e j = r)).card = q := by
  constructor
  · intro a _
    refine Finset.card_le_one.2 fun r hr s hs => ?_
    simp only [mem_filter, decide_eq_true_eq] at hr hs
    obtain ⟨_, k, hk, rfl⟩ := hr
    obtain ⟨_, j, hj, rfl⟩ := hs
    rw [Fin.ext (hk.trans hj.symm)]
  · have key : ∀ r, (∃ k < q,
        (fun _ : Nat => false) (List.length (hist List.length
          (fun a => decide (∃ j : Fin q, (j : Nat) = a ∧ e j = r)) k)) = false ∧
        decide (∃ j : Fin q, (j : Nat) = List.length (hist List.length
          (fun a => decide (∃ j : Fin q, (j : Nat) = a ∧ e j = r)) k) ∧ e j = r)) ↔
        ∃ j, e j = r := by
      intro r
      simp only [hist_length, decide_eq_true_eq]
      constructor
      · rintro ⟨k, -, -, j, -, hj⟩
        exact ⟨j, hj⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j, j.2, by trivial, j, rfl, rfl⟩
    have : (R.filter fun r => ∃ k < q,
        (fun _ : Nat => false) (List.length (hist List.length
          (fun a => decide (∃ j : Fin q, (j : Nat) = a ∧ e j = r)) k)) = false ∧
        decide (∃ j : Fin q, (j : Nat) = List.length (hist List.length
          (fun a => decide (∃ j : Fin q, (j : Nat) = a ∧ e j = r)) k) ∧ e j = r)) =
        univ.image e := by
      ext r
      rw [mem_filter, key r, mem_image]
      constructor
      · rintro ⟨-, j, hj⟩
        exact ⟨j, mem_univ _, hj⟩
      · rintro ⟨j, -, rfl⟩
        exact ⟨hR j, j, rfl⟩
    rw [this, card_image_of_injective _ he, card_univ, Fintype.card_fin]
/-- decoding: payloads in [T,2T); the sum is 0 iff none, in [T,2T) iff exactly one -/
theorem decode (T : Nat) (hT : 0 < T) (l : List Nat) (h : ∀ a ∈ l, T ≤ a ∧ a < 2 * T) :
    (l.sum = 0 ↔ l = []) ∧ (T ≤ l.sum ∧ l.sum < 2 * T ↔ l = [l.sum]) := by
  match l, h with
  | [], _ => simp
  | [a], h => have := h a (by simp); simp; omega
  | a :: b :: l, h =>
    have := h a (by simp)
    have := h b (by simp)
    simp; omega
/-- a list of entries at most m sums to at most its length times m -/
theorem sum_le_len (m : Nat) : ∀ l : List Nat, (∀ a ∈ l, a ≤ m) → l.sum ≤ l.length * m
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (by simp)
    have h2 := sum_le_len m l fun b hb => h b (by simp [hb])
    simp only [List.sum_cons, List.length_cons]
    rw [Nat.add_mul, one_mul]
    omega
/-- decoding modulo p: with at most 2n terms in [T,2T) and 2n(2T-1) < p, the residue is 0 iff none, in [T,2T) iff exactly one -/
theorem decode_mod (p n T : Nat) (hT : 0 < T) (hp : 2 * n * (2 * T - 1) < p) (l : List Nat)
    (hl : l.length ≤ 2 * n) (h : ∀ a ∈ l, T ≤ a ∧ a < 2 * T) :
    ((l.sum : ZMod p).val = 0 ↔ l = []) ∧
      (T ≤ (l.sum : ZMod p).val ∧ (l.sum : ZMod p).val < 2 * T ↔ l = [l.sum]) := by
  have h1 := sum_le_len (2 * T - 1) l fun a ha => by have := h a ha; omega
  have h2 : l.length * (2 * T - 1) ≤ 2 * n * (2 * T - 1) := Nat.mul_le_mul_right _ hl
  have h3 : (l.sum : ZMod p).val = l.sum := by
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (h1.trans h2) hp)
  rw [h3]
  exact decode T hT l h
/-- attempt a is canonical: its claim (D, c) is the true expansion of its test's left side -/
def canonical {A : Type} (cells : A → Col → I → Nat) (pcol : A → Pr → Col) (prow : A → Pr → I)
    (D c : A → I → K) (x : I → K) (a : A) : Bool :=
  decide (D a = (fun i => (cnt (cells a) (pcol a) (prow a) i : K)) ∧ c a = canon (cells a) (pcol a) (prow a) x)
/-- the vector test of attempt a at the point r -/
def test {A : Type} (cells : A → Col → I → Nat) (pcol : A → Pr → Col) (prow : A → Pr → I)
    (D c : A → I → K) (x : I → K) (r : K) (a : A) : Bool :=
  decide (lhs (cells a) (pcol a) (prow a) x r = pf x (D a) (c a) r)
/-- Theorem 2: among q adaptively chosen attempts, some non-canonical one passes for at most q (2h - 1) points off the rows -/
theorem false_pass_count {A : Type} (hx : x.Injective) (R : Finset K) (hR : ∀ r ∈ R, ∀ i, r ≠ x i)
    (cells : A → Col → I → Nat) (pcol : A → Pr → Col) (prow : A → Pr → I) (D c : A → I → K)
    (st : List Bool → A) (q : Nat) :
    (R.filter fun r => ∃ k < q,
      canonical cells pcol prow D c x (st (hist st (test cells pcol prow D c x r) k)) = false ∧
      test cells pcol prow D c x r (st (hist st (test cells pcol prow D c x r) k))).card ≤
      q * (2 * Fintype.card I - 1) := by
  refine adaptive R st (canonical cells pcol prow D c x) (test cells pcol prow D c x) _ q
    (fun r hr a h => ?_) (fun a ha => ?_)
  · simp only [canonical, decide_eq_true_eq] at h
    simp only [test, decide_eq_true_eq]
    rw [h.1, h.2]
    exact lhs_pf (cells a) (pcol a) (prow a) hx (hR r hr)
  · have hne : D a ≠ (fun i => (cnt (cells a) (pcol a) (prow a) i : K)) ∨
        c a ≠ canon (cells a) (pcol a) (prow a) x := by
      simp only [canonical, decide_eq_false_iff_not] at ha
      exact not_and_or.1 ha
    refine Nat.le_sub_one_of_lt (pf_unique hx hne (R.filter fun r => test cells pcol prow D c x r a)
      (fun r hr => hR r (mem_filter.1 hr).1) fun r hr => ?_)
    have h := (mem_filter.1 hr).2
    simp only [test, decide_eq_true_eq] at h
    exact h.symm.trans (lhs_pf (cells a) (pcol a) (prow a) hx (hR r (mem_filter.1 hr).1))
/-- attempt a of the counting variant is good: all probed cells are empty and c is canonical -/
def cgood {A : Type} (cells : A → Col → I → Nat) (pcol : A → Pr → Col) (prow : A → Pr → I)
    (c : A → I → K) (x : I → K) (a : A) : Bool :=
  decide ((∀ p, cells a (pcol a p) (prow a p) = 0) ∧ c a = canon (cells a) (pcol a) (prow a) x)
/-- the counting test (D = 0) of attempt a at the point r -/
def ctest {A : Type} (cells : A → Col → I → Nat) (pcol : A → Pr → Col) (prow : A → Pr → I)
    (c : A → I → K) (x : I → K) (r : K) (a : A) : Bool :=
  decide (lhs (cells a) (pcol a) (prow a) x r = ∑ i, c a i * (r - x i)⁻¹)
/-- Theorem 8(b): among qt adaptive counting tests, some bad one passes for at most qt (2h - 1) points off the rows -/
theorem cp_adaptive {Att : Type} (q : Nat) [CharP K q] (hx : x.Injective) (A B : Nat)
    (hAB : q = 0 ∨ A * B < q) (cells : Att → Col → I → Nat) (pcol : Att → Pr → Col)
    (prow : Att → Pr → I) (c : Att → I → K)
    (hA : ∀ a i, (univ.filter (prow a · = i)).card ≤ A) (hB : ∀ a y i, cells a y i ≤ B)
    (R : Finset K) (hR : ∀ r ∈ R, ∀ i, r ≠ x i) (st : List Bool → Att) (qt : Nat) :
    (R.filter fun r => ∃ k < qt,
      cgood cells pcol prow c x (st (hist st (ctest cells pcol prow c x r) k)) = false ∧
      ctest cells pcol prow c x r (st (hist st (ctest cells pcol prow c x r) k))).card ≤
      qt * (2 * Fintype.card I - 1) := by
  refine adaptive R st (cgood cells pcol prow c x) (ctest cells pcol prow c x) _ qt
    (fun r hr a h => ?_) (fun a ha => ?_)
  · simp only [cgood, decide_eq_true_eq] at h
    simp only [ctest, decide_eq_true_eq]
    rw [h.2]
    exact cp_complete (cells a) (pcol a) (prow a) hx h.1 (hR r hr)
  · simp only [cgood, decide_eq_false_iff_not] at ha
    have bad := (not_and_or.1 ha).imp (fun h => not_forall.1 h) id
    refine Nat.le_sub_one_of_lt (cp_sound (cells a) (pcol a) (prow a) q hx A B hAB (hA a)
      (fun y i => hB a y i) (c a) bad (R.filter fun r => ctest cells pcol prow c x r a)
      (fun r hr => hR r (mem_filter.1 hr).1) fun r hr => ?_)
    have h := (mem_filter.1 hr).2
    simp only [ctest, decide_eq_true_eq] at h
    exact h
#print axioms false_pass_count
#print axioms cp_adaptive
#print axioms pf_unique
#print axioms list_unique
#print axioms sum_le_len
#print axioms decode_mod
#print axioms prime_p
#print axioms wrap_params
#print axioms wrap_max
#print axioms cast_inj
#print axioms rows_inj
#print axioms wrap
#print axioms cp_complete
#print axioms cp_sound
#print axioms adaptive
#print axioms decode
#print axioms hist_succ
#print axioms hist_length
#print axioms adaptive_tight
theorem cast_eq_of_lt (p : Nat) [CharP K p] (T : Nat) (hp : p = 0 ∨ 2 * T ≤ p) (a b : Nat)
    (ha : a < 2 * T) (hb : b < 2 * T) (h : (a : K) = (b : K)) : a = b := by
  have h' := (CharP.natCast_eq_natCast (R := K) (p := p)).1 h
  unfold Nat.ModEq at h'
  rcases hp with rfl | hp
  · simpa using h'
  · rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'

/-- The value of a list hint at r. A list has at most one payload in each row. -/
def listVal (x : I → K) (u : I → Option Nat) (r : K) : K := ∑ i, (((u i).getD 0 : Nat) : K) * (r - x i)⁻¹

/-- Lemma 5(d) for list hints: two different lists with payloads in [T, 2T) agree at fewer than h' points. -/
theorem list_hint_unique (p : Nat) [CharP K p] (hx : x.Injective) (T : Nat) (hT : 0 < T)
    (hp : p = 0 ∨ 2 * T ≤ p) {u u' : I → Option Nat}
    (hu : ∀ i a, u i = some a → T ≤ a ∧ a < 2 * T) (hu' : ∀ i a, u' i = some a → T ≤ a ∧ a < 2 * T)
    (hne : u ≠ u') (R : Finset K) (hR : ∀ r ∈ R, ∀ i, r ≠ x i)
    (hz : ∀ r ∈ R, listVal x u r = listVal x u' r) : R.card < Fintype.card I := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  refine list_unique hx (c := fun i => (((u i).getD 0 : Nat) : K)) (c' := fun i => (((u' i).getD 0 : Nat) : K))
    ?_ R hR (fun r hr => by simpa [pf, listVal] using hz r hr)
  intro e
  apply hi
  have hc := congrFun e i
  rcases h1 : u i with _ | a <;> rcases h2 : u' i with _ | b
  · rfl
  · simp [h1, h2] at hc
    exfalso
    have := cast_eq_of_lt (K := K) p T hp 0 b (by omega) (hu' i b h2).2 (by simpa using hc)
    have := (hu' i b h2).1
    omega
  · simp [h1, h2] at hc
    exfalso
    have := cast_eq_of_lt (K := K) p T hp a 0 (hu i a h1).2 (by omega) (by simpa using hc)
    have := (hu i a h1).1
    omega
  · simp [h1, h2] at hc
    rw [cast_eq_of_lt (K := K) p T hp a b (hu i a h1).2 (hu' i b h2).2 (by simpa using hc)]

end Pole
#print axioms Pole.list_hint_unique
