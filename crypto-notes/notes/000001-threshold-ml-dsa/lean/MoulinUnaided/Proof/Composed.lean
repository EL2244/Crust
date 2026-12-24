import MoulinUnaided.Statement.Composed
import MoulinUnaided.Proof.Core.All
import MoulinUnaided.Proof.CheapToCore
/-! # The steps join -/
noncomputable section
namespace MoulinUnaided
open Common Common.Threshold Moulin

theorem online_of (a : ToCore) (b : Core.Simulated) : Online := fun Q C A h => (a Q C A h).trans (b Q _)
theorem secure_of (on : Online) (count : Counted) (ideal : IdealSigner.Classical) : Secure := by
  rintro Q C A α n M ⟨h1, range, calls, sends, cap⟩
  obtain ⟨c, s⟩ := count Q C A n M calls sends
  obtain ⟨f, l, m⟩ := ideal Q.signer α _ _ _ range c s (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + 462 * M : ℕ) : ℝ) + ((64 * (96 * M + 2) : ℕ) : ℝ) = hashed n M := by
    unfold hashed; push_cast; ring
  simp only [Gains.counted, e, mul_one_div] at f m
  have o := on Q C A h1
  unfold Caps.extra reduction
  simp only [Caps.signer] at f l m o ⊢
  exact ⟨by linarith, by linarith⟩
/-- What is left to discharge: the step to the core and the bound on the ideal signer. -/
theorem secure_of_toCore (a : ToCore) (ideal : IdealSigner.Classical) : Secure := secure_of (online_of a Core.simulated) counted ideal
theorem small : Small := fun Q n M h1 hr hb ha hn => by
  have x : hashed n M ≤ 2 ^ 193 := by
    have : ((n + 462 * M + 64 * (96 * M + 2) : ℕ) : ℝ) ≤ (2 ^ 193 : ℕ) := Nat.cast_le.2 (by omega)
    unfold hashed; push_cast at this; linarith
  have x0 : 1 ≤ hashed n M := by unfold hashed; have := n.cast_nonneg (α := ℝ); have := M.cast_nonneg (α := ℝ); linarith
  have y : hashed n M * (hashed n M - 1) ≤ 2 ^ 193 * 2 ^ 193 := mul_le_mul x (by linarith) (by linarith) (by positivity)
  have r : (Q.resharings : ℝ) ≤ 2 ^ 22 := by exact_mod_cast hr
  have b : (Q.batches : ℝ) ≤ 2 ^ 55 := by exact_mod_cast hb
  have a : (Q.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast ha
  have c : Q.checks ≤ (2 + 3 * 2 ^ 22 + 2 * 2 ^ 55 + 2 ^ 60) / 16476570255361 ^ 3 := by
    rw [Caps.checks, h1, show ((Moulin.P : ℕ) : ℝ) = 16476570255361 by norm_num]
    exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
  have z : hashed n M * (hashed n M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 193 * 2 ^ 193 / 2 / 2 ^ 512 := by gcongr
  have w : (2 : ℝ) ^ 193 * 2 ^ 193 / 2 / 2 ^ 512 = 1 / 2 ^ 127 := by
    rw [show (2 : ℝ) ^ 512 = 2 ^ 193 * 2 ^ 193 * 2 ^ 126 by rw [← pow_add, ← pow_add]]; norm_num
  exact (add_le_add (z.trans_eq w) c).trans (by norm_num)
end MoulinUnaided
