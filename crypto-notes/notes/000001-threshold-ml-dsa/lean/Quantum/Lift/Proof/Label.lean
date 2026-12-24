import Quantum.Lift.Proof.TwoStepLaw
/-! # A number modulo the size of a set labels the set nearly evenly -/
noncomputable section
namespace Quantum.TwoStep
open Classical Common Finset
variable {Y C : Type} [Fintype Y] [Nonempty Y] {M : ℕ} (num : Y ≃ Fin M) {s : Finset C} (hs : s.Nonempty) {rank : ℕ → C}
  (bij : Set.BijOn rank (Set.Iio #s) s)
theorem label_mass (c : C) : ((unif Y).map (fun y => rank (num y % #s)) c).toReal =
    (Nat.count (fun n => rank (n % #s) = c) M : ℝ) / M := by
  have card : Fintype.card Y = M := by rw [Fintype.card_congr num, Fintype.card_fin]
  rw [PMF.map_apply, ← num.symm.tsum_eq, tsum_fintype, Nat.count_eq_card_filter_range, card_filter, Finset.sum_range]
  simp only [Equiv.apply_symm_apply, PMF.uniformOfFintype_apply, card]
  rw [ENNReal.toReal_sum fun _ _ => by split <;> simp [← card], Nat.cast_sum, sum_div]
  refine sum_congr rfl fun n _ => ?_
  by_cases e : rank (n % #s) = c
  · simp [e]
  · simp [e, Ne.symm e]
include bij in
theorem label_near {δ : ℝ} (big : #s ≤ M) (hδ : #s ≤ δ * (M - #s)) (c : C) :
    let k := ((unif Y).map (fun y => rank (num y % #s)) c).toReal
    |k - (PMF.uniformOfFinset s hs c).toReal| ≤ δ * min k (PMF.uniformOfFinset s hs c).toReal := by
  intro k
  have pos : 0 < #s := hs.card_pos
  have B0 : (0 : ℝ) < #s := by exact_mod_cast pos
  have M0 : (0 : ℝ) < M := by exact_mod_cast pos.trans_le big
  have hk : k = _ := label_mass num c
  by_cases hc : c ∈ s
  · obtain ⟨r, hr, rfl⟩ := bij.surjOn hc
    have same : Nat.count (fun n => rank (n % #s) = rank r) M = Nat.count (· ≡ r [MOD #s]) M := by
      congr 1; funext n
      exact propext ⟨fun e => (bij.injOn (Nat.mod_lt _ pos) hr e).trans (Nat.mod_eq_of_lt hr).symm,
        fun e => by rw [e, Nat.mod_eq_of_lt hr]⟩
    have div : (M : ℝ) = #s * (M / #s : ℕ) + (M % #s : ℕ) := by exact_mod_cast (Nat.div_add_mod M #s).symm
    have rest : ((M % #s : ℕ) : ℝ) ≤ #s := by exact_mod_cast (Nat.mod_lt M pos).le
    have rest0 : (0 : ℝ) ≤ (M % #s : ℕ) := by positivity
    have near : |k - 1 / #s| ≤ 1 / M := by
      rw [hk, same, Nat.count_modEq_card _ pos, div_sub_div _ _ M0.ne' B0.ne', abs_div, abs_of_pos (mul_pos M0 B0),
        div_le_div_iff₀ (mul_pos M0 B0) M0, one_mul]
      refine mul_le_mul_of_nonneg_right ?_ M0.le |>.trans_eq (mul_comm ..)
      split <;> push_cast <;> exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have δ0 : 0 ≤ δ := by
      by_contra n
      have : (#s : ℝ) ≤ M := by exact_mod_cast big
      nlinarith [not_le.1 n]
    rw [PMF.uniformOfFinset_apply, if_pos hc, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div]
    refine near.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (b := (1 / #s - 1 / M : ℝ)) (le_min ?_ ?_) δ0))
    · rw [div_sub_div _ _ B0.ne' M0.ne', ← mul_div_assoc, div_le_div_iff₀ M0 (mul_pos B0 M0)]; nlinarith
    · linarith [(abs_le.1 near).1]
    · linarith [one_div_pos.2 M0]
  · have : Nat.count (fun n => rank (n % #s) = c) M = 0 :=
      Nat.count_iff_forall_not.2 fun n _ e => hc (e ▸ bij.mapsTo (Nat.mod_lt _ pos))
    rw [hk, this, PMF.uniformOfFinset_apply, if_neg hc]; simp
end Quantum.TwoStep
