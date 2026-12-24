import Refine.SeedEngineFirm.Proof.Fit.Math
/-! # Linear systems, and the equations of Berlekamp and Welch -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Finset Polynomial Classical
variable {A : Type} [_root_.Field A]

/-! ## Gauss-Jordan elimination -/
/-- How far row j of M misses its right side at s. -/
def miss (n : ℕ) (M : ℕ → ℕ → A) (j : ℕ) (s : ℕ → A) : A := ∑ k ∈ range n, M j k * s k - M j n
/-- s solves the h rows of M in n unknowns. -/
def Solves (n h : ℕ) (M : ℕ → ℕ → A) (s : ℕ → A) : Prop := ∀ j < h, miss n M j s = 0
/-- The state after the columns below c: each pivot column is a unit vector, the rows with no pivot are zero in these columns, and the
solutions are those of M0. -/
structure Echelon (n h c : ℕ) (M0 M : ℕ → ℕ → A) (piv : List ℕ) : Prop where
  le : piv.length ≤ h
  lt : ∀ p ∈ piv, p < c
  unit : ∀ r (hr : r < piv.length), ∀ j < h, M j piv[r] = if j = r then 1 else 0
  zero : ∀ j, piv.length ≤ j → j < h → ∀ k < c, M j k = 0
  sol : ∀ s, Solves n h M s ↔ Solves n h M0 s
variable {n h c i : ℕ} {M0 M M' : ℕ → ℕ → A} {piv : List ℕ}

theorem Echelon.start : Echelon n h 0 M M [] := ⟨by simp, by simp, fun r hr => by simp at hr, fun _ _ _ k hk => by omega, fun _ => Iff.rfl⟩
theorem Echelon.skip (R : Echelon n h c M0 M piv) (hz : ∀ j, piv.length ≤ j → j < h → M j c = 0) : Echelon n h (c + 1) M0 M piv :=
  ⟨R.le, fun p hp => (R.lt p hp).trans (by omega), R.unit, fun j h1 h2 k hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    exacts [R.zero j h1 h2 k hk, hz j h1 h2], R.sol⟩
theorem Echelon.step (R : Echelon n h c M0 M piv) (hc : c < n) (h1 : piv.length ≤ i) (h2 : i < h) (hne : M i c ≠ 0)
    (hM : ∀ j < h, ∀ k ≤ n, M' j k = if j = piv.length then M i k * (M i c)⁻¹ else
      M (if j = i then piv.length else j) k - M (if j = i then piv.length else j) c * (M i k * (M i c)⁻¹)) :
    Echelon n h (c + 1) M0 M' (piv ++ [c]) := by
  have hone : M i c * (M i c)⁻¹ = 1 := mul_inv_cancel₀ hne
  have hcol : ∀ j < h, M' j c = if j = piv.length then 1 else 0 := fun j hj => by
    rw [hM j hj c hc.le, hone]
    split_ifs <;> simp
  have hσ : ∀ j < h, (if j = i then piv.length else j) < h := fun j hj => by split_ifs <;> omega
  have hmiss : ∀ j < h, ∀ s, miss n M' j s = if j = piv.length then miss n M i s * (M i c)⁻¹ else
      miss n M (if j = i then piv.length else j) s - M (if j = i then piv.length else j) c * (miss n M i s * (M i c)⁻¹) := fun j hj s => by
    unfold miss
    rw [sum_congr rfl fun k hk => by rw [hM j hj k (mem_range.1 hk).le], hM j hj n le_rfl]
    by_cases e : j = piv.length
    · simp only [if_pos e, sub_mul, sum_mul]
      congr 1
      exact sum_congr rfl fun k _ => by ring
    · simp only [if_neg e, sub_mul, sum_mul, mul_sub, mul_sum, sum_sub_distrib]
      rw [sum_congr rfl fun k _ => (by ring : M (if j = i then piv.length else j) c * (M i k * (M i c)⁻¹) * s k =
        M (if j = i then piv.length else j) c * (M i k * s k * (M i c)⁻¹))]
      ring
  refine ⟨by simp; omega, fun p hp => ?_, fun r hr j hj => ?_, fun j h3 h4 k hk => ?_, fun s => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact (R.lt p hp).trans (by omega)
    · simp at hp; omega
  · by_cases e : r < piv.length
    · rw [List.getElem_append_left e]
      have hp := R.lt _ (List.getElem_mem e)
      rw [hM j hj _ (by omega), R.zero i h1 h2 _ hp, R.unit r e _ (hσ j hj)]
      by_cases e1 : j = piv.length
      · rw [if_pos e1, if_neg (by omega)]; simp
      · rw [if_neg e1]
        by_cases e2 : j = i
        · rw [if_pos e2, if_neg (by omega), if_neg (by omega)]; simp
        · rw [if_neg e2]; simp
    · have e' : r = piv.length := by simp at hr; omega
      subst e'
      rw [List.getElem_append_right le_rfl]
      simpa using hcol j hj
  · simp only [List.length_append, List.length_singleton] at h3
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [hM j h4 k (by omega), if_neg (by omega), R.zero i h1 h2 k hk, R.zero _ (by split_ifs <;> omega) (hσ j h4) k hk]
      simp
    · rw [hcol j h4, if_neg (by omega)]
  · rw [← R.sol s]
    refine ⟨fun hs t ht => ?_, fun hs j hj => by rw [hmiss j hj, hs i h2, hs _ (hσ j hj)]; simp⟩
    have hi : miss n M i s = 0 := by
      have := hs piv.length (by omega)
      rw [hmiss _ (by omega), if_pos rfl] at this
      exact (mul_eq_zero.1 this).resolve_right (inv_ne_zero hne)
    by_cases e : t = i
    · rw [e, hi]
    by_cases e1 : t = piv.length
    · have := hs i h2
      rw [hmiss _ h2, if_neg (by omega), if_pos rfl, hi] at this
      simpa [e1] using this
    · have := hs t ht
      rw [hmiss _ ht, if_neg e1, if_neg e, hi] at this
      simpa using this
theorem Echelon.inj (R : Echelon n h c M0 M piv) {r s : ℕ} (hr : r < piv.length) (hs : s < piv.length) (e : piv[r] = piv[s]) : r = s := by
  have a := R.unit r hr r (hr.trans_le R.le)
  rw [e, R.unit s hs r (hr.trans_le R.le), if_pos rfl] at a
  by_contra c
  simp [c] at a
/-- A system that has a solution is solved by the right sides at the pivots and zeros elsewhere. -/
theorem Echelon.solves (R : Echelon n h n M0 M piv) {s s0 : ℕ → A} (h0 : Solves n h M0 s0) (h1 : ∀ r (hr : r < piv.length), s piv[r] = M r n)
    (h2 : ∀ k < n, k ∉ piv → s k = 0) : Solves n h M0 s := by
  rw [← R.sol]
  intro j hj
  unfold miss
  by_cases e : j < piv.length
  · rw [sum_eq_single piv[j], R.unit j e j hj, if_pos rfl, one_mul, h1, sub_self]
    · intro k hk ne
      by_cases m : k ∈ piv
      · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem m
        rw [R.unit r hr j hj, if_neg fun e => ne (by subst e; rfl), zero_mul]
      · rw [h2 k (mem_range.1 hk) m, mul_zero]
    · exact fun hk => absurd (mem_range.2 (R.lt _ (List.getElem_mem e))) hk
  · have hz (s : ℕ → A) : ∑ k ∈ range n, M j k * s k = 0 := sum_eq_zero fun k hk => by rw [R.zero j (by omega) hj k (mem_range.1 hk), zero_mul]
    have := (R.sol s0).2 h0 j hj
    rw [miss, hz] at this
    rwa [hz]

/-! ## The equations Q(x) = y E(x) -/
variable (d t : ℕ)
/-- Entry k of the row of a point x with the value y. -/
def welch (x y : A) (k : ℕ) : A := if k < d + t + 1 then x ^ k else if k < d + t + 1 + t then 0 - y * x ^ (k - (d + t + 1)) else y * x ^ t
def numer (z : ℕ → A) : A[X] := ∑ k ∈ range (d + t + 1), C (z k) * X ^ k
def locat (z : ℕ → A) : A[X] := X ^ t + ∑ k ∈ range t, C (z (d + t + 1 + k)) * X ^ k
theorem eval_locat (z : ℕ → A) (x : A) : (locat d t z).eval x = x ^ t + ∑ k ∈ range t, z (d + t + 1 + k) * x ^ k := by
  simp [locat, eval_finsetSum]
theorem miss_welch (x y : ℕ → A) (z : ℕ → A) (j : ℕ) : miss (d + t + 1 + t) (fun j => welch d t (x j) (y j)) j z = 0 ↔
    (numer d t z).eval (x j) = y j * (locat d t z).eval (x j) := by
  rw [miss, sum_range_add, sum_congr rfl (g := fun k => z k * x j ^ k) fun k hk => by rw [welch, if_pos (mem_range.1 hk), mul_comm],
    sum_congr rfl (s₁ := range t) (g := fun k => -(y j * (z (d + t + 1 + k) * x j ^ k))) fun k hk => by
      rw [welch, if_neg (by omega), if_pos (by have := mem_range.1 hk; omega), Nat.add_sub_cancel_left]; ring,
    welch, if_neg (by omega), if_neg (by omega), sum_neg_distrib, eval_locat, mul_add, mul_sum]
  simp only [numer, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
theorem numer_degree (z : ℕ → A) : (numer d t z).natDegree ≤ d + t :=
  natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hk; omega)
theorem lower_degree (z : ℕ → A) : (∑ k ∈ range t, C (z (d + t + 1 + k)) * X ^ k : A[X]).degree < t := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => C (z (d + t + 1 + k)) * X ^ k)]
  exact degree_sum_fin_lt _
theorem locat_degree (z : ℕ → A) : (locat d t z).natDegree = t := by
  rw [locat, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact lower_degree d t z), natDegree_X_pow]

variable {d t} {T S : Finset ℕ} {x y : ℕ → A} {g : A[X]}
/-- E vanishes at t points at most. -/
theorem few_marked (ha : Apart x T) (z : ℕ → A) : #T ≤ #{i ∈ T | (locat d t z).eval (x i) ≠ 0} + t := by
  have := card_filter_add_card_filter_not (s := T) fun i => (locat d t z).eval (x i) ≠ 0
  by_contra c
  exact (monic_X_pow_add (lower_degree d t z)).ne_zero (SeedEngine.Interp.eq_zero x {i ∈ T | ¬ (locat d t z).eval (x i) ≠ 0}
    (ha.mono (filter_subset _ _)) (locat d t z) (by rw [locat_degree]; omega) fun i hi => not_not.1 (mem_filter.1 hi).2)
/-- Where E does not vanish, the value is true. -/
theorem unmarked_true (ha : Apart x S) (hS : S ⊆ T) (hg : g.natDegree ≤ d) (on : ∀ l ∈ S, g.eval (x l) = y l) (hs : d + t < #S) {z : ℕ → A}
    (hz : ∀ i ∈ T, (numer d t z).eval (x i) = y i * (locat d t z).eval (x i)) {i : ℕ} (hi : i ∈ T) (h : (locat d t z).eval (x i) ≠ 0) :
    g.eval (x i) = y i := by
  have e : numer d t z = g * locat d t z := SeedEngine.Interp.ext x S ha _ _ ((numer_degree d t z).trans_lt hs)
    (natDegree_mul_le.trans_lt (by rw [locat_degree]; omega)) fun l hl => by rw [hz l (hS hl), eval_mul, on l hl]
  have := hz i hi
  rw [e, eval_mul] at this
  exact mul_right_cancel₀ h this
/-- With few false values the equations have a solution. -/
theorem solvable (hg : g.natDegree ≤ d) (on : ∀ l ∈ S, g.eval (x l) = y l) (hS : S ⊆ T) (hb : #T ≤ #S + t) :
    ∃ z, ∀ i ∈ T, (numer d t z).eval (x i) = y i * (locat d t z).eval (x i) := by
  have hc := card_sdiff_add_card_eq_card hS
  set E : A[X] := (∏ i ∈ T \ S, (X - C (x i))) * X ^ (t - #(T \ S)) with hE
  have m1 : (∏ i ∈ T \ S, (X - C (x i)) : A[X]).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hm : E.Monic := m1.mul (monic_X_pow _)
  have hd : E.natDegree = t := by
    rw [hE, m1.natDegree_mul (monic_X_pow _), natDegree_X_pow, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    omega
  refine ⟨fun k => if k < d + t + 1 then (g * E).coeff k else E.coeff (k - (d + t + 1)), fun i hi => ?_⟩
  have e1 : numer d t (fun k => if k < d + t + 1 then (g * E).coeff k else E.coeff (k - (d + t + 1))) = g * E := by
    conv_rhs => rw [as_sum_range_C_mul_X_pow' (g * E) (n := d + t + 1) (natDegree_mul_le.trans_lt (by omega))]
    exact sum_congr rfl fun k hk => by simp only [if_pos (mem_range.1 hk)]
  have e2 : locat d t (fun k => if k < d + t + 1 then (g * E).coeff k else E.coeff (k - (d + t + 1))) = E := by
    conv_rhs => rw [hm.as_sum, hd]
    rw [locat]
    congr 1
    exact sum_congr rfl fun k _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left]
  rw [e1, e2, eval_mul]
  by_cases h : i ∈ S
  · rw [on i h]
  · have : E.eval (x i) = 0 := by rw [hE, eval_mul, eval_prod, prod_eq_zero (mem_sdiff.2 ⟨hi, h⟩) (by simp), zero_mul]
    rw [this, mul_zero, mul_zero]

end Refine.SeedEngineFirm.Proof.Fit
