import NunatakCores.Proof.Plan
import Common.KeyOnly.Main
import Common.Hops.Main
/-! # The steps joined -/
noncomputable section
namespace NunatakCores
open Classical Finset Function Common Common.KeyOnly
variable {p : Profile}

theorem toNma_late (Q : ℕ) (A : Adversary p (Bytes × Sig)) : toNma (late p Q) A = forger Q A := by
  funext k
  have e : simHost (late p Q) k = simHost (programmed Q simSettle) k := by funext x s; cases x <;> rfl
  rw [forger, toNma, toNma, e]
theorem small (Q : ℕ) : (Q : ℝ) / 2 ^ 395 + Q / 2 ^ 395 + Q / 2 ^ 300 ≤ Q / 2 ^ 299 := by
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have p0 : (0 : ℝ) < 2 ^ 299 := pow_pos two_pos _
  rw [show 395 = 299 + 96 from rfl, show 300 = 299 + 1 from rfl, pow_add, pow_add]
  generalize (2 : ℝ) ^ 299 = e at *
  have : 0 ≤ Q / e := div_nonneg q0 p0.le
  simp only [← div_div]
  generalize Q / e = x at *
  linarith

theorem unforgeable (hd : DetachPhase) (hl : StepLate) (hf : StepFresh) (hs : StepSwap) : Unforgeable := by
  intro p Q A h m ok calls
  obtain ⟨light, good, fresh, bad⟩ := hf p Q ok
  have sends : Sends Sum.isLeft (fun _ : Unit => (A : Forger (late p Q))) m := fun _ => by
    have : (fun x : Bytes ⊕ Ask p => !x.isLeft) = Sum.isRight := funext fun x => by cases x <;> rfl
    exact this ▸ calls.2
  have e0 : (0 : ℝ) < 2 ^ 4604 := pow_pos two_pos _
  have e1 : (0 : ℝ) < 2 ^ 512 := pow_pos two_pos _
  obtain ⟨near, last⟩ := first_and_last_step (late p Q) (lateCaps Q) Stock.key A (.counted h) m 2 (one_div_pos.2 e0).le light sends
    ((Hop.meets _ _ _ _ _).1 _ _ fun _ => calls.1)
  have h1 := hd p Q A ok
  have h2 := hl p Q A ok
  have h3 := (no_test_on_attempts (late p Q) (lateCaps Q) good A fresh).1
  have h4 := counter_for_the_test (late p Q) (lateCaps Q) good A fresh
  have h5 := hs p Q A ok
  have h6 := small Q
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have k1 : (Gains.counted h).freshE 1 (((1 + 2) * 2 + 7) * (m + 2)) Q (1 / 2 ^ 4604) = Q * (h + 13 * (m + 2)) / 2 ^ 4604 := by
    simp only [Gains.counted]; push_cast
    generalize (2 : ℝ) ^ 4604 = e
    ring
  have k2 : (Gains.counted h).collide 1 (m * (4 * 2) + 3) (1 / 2 ^ 512) ≤ (h + 13 * (m + 2)) ^ 2 / 2 ^ 513 := by
    simp only [Gains.counted]; push_cast
    rw [show 513 = 512 + 1 from rfl, pow_succ (2 : ℝ) 512]
    generalize (2 : ℝ) ^ 512 = e at *
    rw [mul_one_div, div_div, mul_comm 2 e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_nonneg hm hh]
  have near : Pr (KeyOnly.game (late p Q) (lateCaps Q) A) ≤ Pr (written (late p Q) (lateCaps Q) A) + Q * (h + 13 * (m + 2)) / 2 ^ 4604 := by
    rw [← k1]
    refine (Real.sqrt_le_sqrt_iff (add_nonneg ENNReal.toReal_nonneg ?_)).1 (near.trans_eq (add_zero _))
    rw [k1]; positivity
  rw [toNma_late] at last
  simp only [bound, sum_add_distrib]
  linarith
end NunatakCores
