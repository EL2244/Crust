import MoulinUnaided.AtStock.Statement
import MoulinUnaided.JoinedQuantumWire.Deep.Proof
import Common.LowBits.Main
/-! # The step to the stock signer under each figure -/
set_option exponentiation.threshold 600
noncomputable section
namespace MoulinUnaided.AtStock
open Common Common.LowBits Moulin MoulinUnaided.Joined

theorem step (C D pre S) {L : ℕ} (l : 814 ≤ L) (l' : L ≤ 2 ^ 64) :
    IdealSigner.toForgery C D ≤ forgers C D pre S L + (1 / 2 ^ 198 + 1 / 2 ^ 171) := by
  have a := IdealSigner.toStock_holds C D pre S (2 ^ 38) L l l'
  have b : (1 / 2 ^ 200 + cone (2 ^ 38) + (2 ^ 38 : ℕ) / 2 ^ 512 : ℝ) ≤ 1 / 2 ^ 199 := LowBits.Main.total
  have c : (2 * (1 / 2 ^ 199) : ℝ) = 1 / 2 ^ 198 := by norm_num
  unfold IdealSigner.toStock at a
  unfold forgers
  linarith
theorem power (C D pre S) {L : ℕ} (l : 814 ≤ L) (l' : L ≤ 2 ^ 64) {e e' : ℝ} (e0 : 0 ≤ e) (h : 1 / 2 ^ 198 + 1 / 2 ^ 171 + e ≤ e') :
    (IdealSigner.toForgery C D + e) ^ (0.9978 : ℝ) ≤ (forgers C D pre S L + e') ^ (0.9978 : ℝ) :=
  Real.rpow_le_rpow (add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) e0)
    (by linarith [step C D pre S l l']) (by norm_num)
attribute [local irreducible] forgers IdealSigner.toForgery Joined.QuantumWire.caller Joined.QuantumWire.inEngine
theorem classical (h : Requests.Tries.Plain.Figure) : Classical :=
  fun G Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d b ε ε' pre S _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ l l' =>
  (h G Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d b ε ε' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁).2.2.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun _ _ => power _ _ pre S l l' (by positivity) (by norm_num)) (by norm_num)))
theorem layers (h : Joined.QuantumWire.Deep.Figure) : Layers := fun f Q Z C R n 𝒜 s q d k M pre S _ ok z u l l' => by
  have up := Joined.total_monoBorn (Q := Q) (n := n) (A := Joined.QuantumWire.inEngine 𝒜.shadow) (add_le_add (mul_le_mul_of_nonneg_left
    (power Q.signer (Joined.QuantumWire.caller 𝒜.shadow) pre S l l' (e := 1 / 2 ^ 148) (e' := 1 / 2 ^ 147) (by positivity) (by norm_num))
    (show (0 : ℝ) ≤ 1.02 by norm_num)) (le_refl (1 / 2 ^ 71 : ℝ)))
  exact (h f Q Z C R n 𝒜 s q d k M ok z u).1.trans
    (add_le_add (add_le_add up (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt up) (by positivity))) le_rfl)
theorem cubic {a c N x : ℝ} (x0 : 0 ≤ x) (N0 : 0 ≤ N) (ha : x ≤ a) (hc : x ≤ c) :
    8 * x ^ 3 * (1 / 2 ^ 512) ≤ (2 * √(2 * a * c) + N) ^ 2 * ((c + N) * (1 / 2 ^ 512)) := by
  have p : 2 * x ^ 2 ≤ 2 * a * c := by nlinarith [mul_le_mul ha hc x0 (x0.trans ha)]
  have s := Real.sq_sqrt (show 0 ≤ 2 * a * c by nlinarith [sq_nonneg x])
  have t : 8 * x ^ 2 ≤ (2 * √(2 * a * c) + N) ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * a * c), sq_nonneg N, mul_nonneg (Real.sqrt_nonneg (2 * a * c)) N0]
  calc 8 * x ^ 3 * (1 / 2 ^ 512) = 8 * x ^ 2 * (x * (1 / 2 ^ 512)) := by ring
    _ ≤ _ := mul_le_mul t (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity) (by positivity)
theorem passes : Passes := fun Q q d h M => by
  have k : (0 : ℝ) ≤ Q.checks := by unfold Caps.checks; positivity
  have one : (1 : ℝ) < 8 * (2 ^ 170) ^ 3 * (1 / 2 ^ 512) := by norm_num
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  constructor <;> intro l
  · have l' : (2 : ℝ) ^ 169 ≤ h := by exact_mod_cast l
    simp only [QuantumWire.added, QuantumWire.gains, Gains.under, Gains.quantum, show max 1 2 = 2 from rfl, Nat.cast_ofNat,
      show max ((2 : ℝ) * 2 - 1) 0 = 3 by norm_num]
    exact (one.trans_le (cubic (by positivity) (Nat.cast_nonneg _) (by linarith) (by linarith))).trans_le (le_add_of_nonneg_right k)
  · have l' : (2 : ℝ) ^ 170 ≤ (h + 462 * M : ℕ) := by exact_mod_cast l.trans (Nat.le_add_right _ _)
    simp only [Quantum.added, Quantum.gains, Gains.quantum, Nat.cast_one, show max ((2 : ℝ) * 1 - 1) 0 = 1 by norm_num]
    exact (one.trans_le (cubic (by positivity) (Nat.cast_nonneg _) (by linarith) (by linarith))).trans_le (le_add_of_nonneg_right k)
end MoulinUnaided.AtStock
