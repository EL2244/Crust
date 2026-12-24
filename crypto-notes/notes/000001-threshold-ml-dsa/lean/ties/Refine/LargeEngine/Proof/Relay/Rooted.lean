import Refine.LargeEngine.Statement.Relay
noncomputable section
namespace Refine.LargeEngine

theorem root_succ (θ e : ℤ) (m : ℕ) (h : 1 ≤ m) : liftRoot θ e (m + 1) =
    liftRoot θ e m + (liftRoot θ e m * liftRoot θ e m + liftRoot θ e m - θ) % 2 ^ (m + 1) / 2 ^ m * 2 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  unfold liftRoot
  simp only [Nat.add_sub_cancel]
  rw [List.range'_concat, List.foldl_append]
  simp [add_comm]

theorem rooted_holds : Rooted := by
  intro θ e m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have : liftRoot θ e 1 = e % 2 := by simp [liftRoot]
    rw [this]
    refine ⟨by omega, by omega, by omega, fun ⟨k, hk⟩ => ?_⟩
    rcases Int.emod_two_eq_zero_or_one e with h | h <;> rw [h] <;> omega
  | succ m hm ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    rw [root_succ _ _ _ hm]
    set y := liftRoot θ e m
    have hp : (0 : ℤ) < 2 ^ m := by positivity
    have hq : (2 : ℤ) ^ (m + 1) = 2 ^ m * 2 := pow_succ _ _
    set d := (y * y + y - θ) % 2 ^ (m + 1) / 2 ^ m with hd
    have d0 : 0 ≤ d := Int.ediv_nonneg (Int.emod_nonneg _ (by positivity)) hp.le
    have d1 : d < 2 := by
      rw [hd, Int.ediv_lt_iff_lt_mul hp]
      have := Int.emod_lt_of_pos (y * y + y - θ) (show (0 : ℤ) < 2 ^ (m + 1) by positivity)
      rw [hq] at this ⊢; linarith
    obtain ⟨j, hj⟩ : ∃ j : ℤ, (2 : ℤ) ^ m = 2 * j := ⟨2 ^ (m - 1), by rw [← pow_succ']; congr 1; omega⟩
    have hd' : d = 0 ∨ d = 1 := by omega
    refine ⟨by positivity, by rcases hd' with h | h <;> rw [h, hq] <;> linarith, by rw [hj]; rcases hd' with h | h <;> rw [h] <;> omega, fun ev => ?_⟩
    obtain ⟨c, hc⟩ := h3 ev
    have e1 : y * y + y - θ = 2 ^ m * c := by rw [← hc]; ring
    have e2 : d = c % 2 := by
      rw [hd, e1, hq, Int.mul_emod_mul_of_pos _ _ hp, Int.mul_ediv_cancel_left _ hp.ne']
    have e3 : (y + d * 2 ^ m) ^ 2 + (y + d * 2 ^ m) - θ = 2 ^ m * (c + d + 2 * (y * d) + d * d * 2 ^ m) := by
      have : θ = y * y + y - 2 ^ m * c := by linarith
      rw [this]; ring
    rw [e3, hq]
    refine mul_dvd_mul_left _ ?_
    rw [hj]
    have : (2 : ℤ) ∣ c + d := by omega
    exact dvd_add (dvd_add this (Dvd.intro _ rfl)) (Dvd.dvd.mul_left (Dvd.intro _ rfl) _)
end Refine.LargeEngine
