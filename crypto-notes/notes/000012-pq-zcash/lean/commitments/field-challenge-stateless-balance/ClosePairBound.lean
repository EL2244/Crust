import Mathlib
/-! Lemma A2(a) and the Ramsey bound in the proof of Lemma B7. -/
open Finset
namespace OpeningExtraction

noncomputable def Rk (n : ℕ) : ℝ := Real.sqrt (2 * n / (n - 1))

theorem close_pair {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset ι) (x : ι → E) (r : ℝ) (n : ℕ) (hn : 2 ≤ n) (hS : S.card = n)
    (hx : ∀ i ∈ S, ‖x i‖ ≤ r) : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ‖x i - x j‖ ≤ Rk n * r := by
  classical
  by_contra hc
  push Not at hc
  have hne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨i0, hi0⟩ := hne
  have hr : 0 ≤ r := (norm_nonneg _).trans (hx i0 hi0)
  have hn1 : (0:ℝ) < n - 1 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set Q : ℝ := 2 * n / (n - 1) * r ^ 2 with hQ
  have hq : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Q < ‖x i - x j‖ ^ 2 := by
    intro i hi j hj hij
    have h := hc i hi j hj hij
    have h0 : 0 ≤ Rk n * r := mul_nonneg (Real.sqrt_nonneg _) hr
    have : (Rk n * r) ^ 2 = Q := by
      rw [mul_pow, Rk, Real.sq_sqrt (by positivity)]
    nlinarith
  have row : ∀ i ∈ S, 2 * n * r ^ 2 < ∑ j ∈ S, ‖x i - x j‖ ^ 2 := by
    intro i hi
    rw [← add_sum_erase S _ hi]
    have hc' : (S.erase i).card = n - 1 := by rw [card_erase_of_mem hi, hS]
    have : ∑ j ∈ S.erase i, Q < ∑ j ∈ S.erase i, ‖x i - x j‖ ^ 2 :=
      sum_lt_sum_of_nonempty (card_pos.mp (by omega))
        (fun j hj => hq i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)
    rw [sum_const, hc', nsmul_eq_mul, Nat.cast_sub (by omega)] at this
    have e : ((n:ℝ) - (1:ℕ)) * Q = 2 * n * r ^ 2 := by
      rw [hQ]; push_cast; field_simp
    simp only [sub_self, norm_zero]
    linarith
  have tot := sum_lt_sum_of_nonempty ⟨i0, hi0⟩ row
  have hin : ∑ i ∈ S, ∑ j ∈ S, inner ℝ (x i) (x j) = ‖∑ i ∈ S, x i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp [inner_sum]
  have up : ∑ i ∈ S, ∑ j ∈ S, ‖x i - x j‖ ^ 2
      ≤ ∑ i ∈ S, ∑ j ∈ S, (2 * r ^ 2 - 2 * inner ℝ (x i) (x j)) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    rw [norm_sub_sq_real]
    have a := pow_le_pow_left₀ (norm_nonneg _) (hx i hi) 2
    have b := pow_le_pow_left₀ (norm_nonneg _) (hx j hj) 2
    linarith
  simp only [sum_sub_distrib, ← mul_sum, hin, sum_const, hS, nsmul_eq_mul] at up tot
  nlinarith [sq_nonneg ‖∑ i ∈ S, x i‖]

/-- Erdos-Szekeres: R(a+1,b+1) ≤ C(a+b,a). -/
theorem ramsey {ι : Type*} (red : ι → ι → Prop) (hs : ∀ i j, red i j → red j i) :
    ∀ (k a b : ℕ), a + b = k → ∀ S : Finset ι, (a + b).choose a ≤ S.card →
    ∃ T ⊆ S, (T.card = a + 1 ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → red i j) ∨
      (T.card = b + 1 ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ red i j) := by
  classical
  intro k
  induction k with
  | zero =>
    intro a b h S hS
    obtain ⟨v, hv⟩ : S.Nonempty := card_pos.mp ((Nat.choose_pos (by omega)).trans_le hS)
    exact ⟨{v}, by simpa, Or.inl ⟨by simp; omega, by simp⟩⟩
  | succ k ih =>
    intro a b h S hS
    obtain ⟨v, hv⟩ : S.Nonempty := card_pos.mp ((Nat.choose_pos (by omega)).trans_le hS)
    rcases a with _ | a
    · exact ⟨{v}, by simpa, Or.inl ⟨by simp, by simp⟩⟩
    rcases b with _ | b
    · exact ⟨{v}, by simpa, Or.inr ⟨by simp, by simp⟩⟩
    have hp : (a + 1 + (b + 1)).choose (a + 1)
        = (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
      rw [show a + 1 + (b + 1) = (a + (b+1)) + 1 by omega, Nat.choose_succ_succ',
        show a + 1 + b = a + (b+1) by omega]
    have hc := card_filter_add_card_filter_not (s := S.erase v) (fun j => red v j)
    rw [card_erase_of_mem hv] at hc
    have ext : ∀ (P : ι → ι → Prop), (∀ i j, P i j → P j i) → ∀ T : Finset ι,
        (∀ j ∈ T, j ≠ v ∧ j ∈ S ∧ P v j) → (∀ i ∈ T, ∀ j ∈ T, i ≠ j → P i j) →
        insert v T ⊆ S ∧ (insert v T).card = T.card + 1 ∧
          ∀ i ∈ insert v T, ∀ j ∈ insert v T, i ≠ j → P i j := by
      intro P hP T h1 h2
      refine ⟨insert_subset hv fun j hj => (h1 j hj).2.1,
        card_insert_of_notMem fun h => (h1 v h).1 rfl, ?_⟩
      intro i hi j hj hij
      rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
      · exact absurd rfl hij
      · exact (h1 j hj').2.2
      · exact hP _ _ (h1 i hi').2.2
      · exact h2 i hi' j hj' hij
    by_cases h1 : (a + (b + 1)).choose a ≤ ((S.erase v).filter (fun j => red v j)).card
    · obtain ⟨T, hT, h | h⟩ := ih a (b+1) (by omega) _ h1
      · obtain ⟨e1, e2, e3⟩ := ext red hs T (fun j hj => by simpa [and_assoc] using hT hj) h.2
        exact ⟨_, e1, Or.inl ⟨by omega, e3⟩⟩
      · exact ⟨T, hT.trans ((filter_subset _ _).trans (erase_subset _ _)), Or.inr h⟩
    · obtain ⟨T, hT, h | h⟩ := ih (a+1) b (by omega)
        ((S.erase v).filter (fun j => ¬ red v j)) (by omega)
      · exact ⟨T, hT.trans ((filter_subset _ _).trans (erase_subset _ _)), Or.inl h⟩
      · obtain ⟨e1, e2, e3⟩ := ext (fun i j => ¬ red i j) (fun i j h h' => h (hs _ _ h')) T
          (fun j hj => by simpa [and_assoc] using hT hj) h.2
        exact ⟨_, e1, Or.inr ⟨by omega, e3⟩⟩

/-- C(a+b,a) points in two balls: a pair close in both. -/
theorem close_both {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (S : Finset ι) (x : ι → E) (y : ι → F) (r s : ℝ) (hS : (a + b).choose a ≤ S.card)
    (hx : ∀ i ∈ S, ‖x i‖ ≤ r) (hy : ∀ i ∈ S, ‖y i‖ ≤ s) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ‖x i - x j‖ ≤ Rk (a+1) * r ∧ ‖y i - y j‖ ≤ Rk (b+1) * s := by
  obtain ⟨T, hT, h | h⟩ := ramsey (fun i j => Rk (a+1) * r < ‖x i - x j‖)
    (fun i j h => by rwa [norm_sub_rev]) _ a b rfl S hS
  · obtain ⟨i, hi, j, hj, hij, hle⟩ := close_pair T x r (a+1) (by omega) h.1 fun i hi => hx i (hT hi)
    exact absurd (h.2 i hi j hj hij) (not_lt.mpr hle)
  · obtain ⟨i, hi, j, hj, hij, hle⟩ := close_pair T y s (b+1) (by omega) h.1 fun i hi => hy i (hT hi)
    exact ⟨i, hT hi, j, hT hj, hij, not_lt.mp (h.2 i hi j hj hij), hle⟩

/-- close_pair is tight at n=2: Rk 2 = 2. -/
example : Rk 2 = 2 := by
  rw [Rk, show (2:ℝ) * (2:ℕ) / ((2:ℕ) - 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
#print axioms close_pair
#print axioms ramsey
#print axioms close_both
end OpeningExtraction
