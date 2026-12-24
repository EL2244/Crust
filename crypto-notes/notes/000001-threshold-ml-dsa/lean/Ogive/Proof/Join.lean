import Ogive.Proof.Plan.Forms
/-! # The steps, joined -/
noncomputable section
namespace Ogive
open Classical Common Common.Hop Real
open Rime.Constants (Good ec eps)
set_option exponentiation.threshold 900

theorem one_le_ec : 1 ≤ ec := by
  have : (0 : ℝ) < eps := by unfold eps; positivity
  have : eps < 1 := by unfold eps; exact zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)
  unfold ec; rw [le_div_iff₀ (by linarith)]; linarith
theorem Core.bound_of (fresh : FreshInputs) (grid : GridDraws) (a : Core.Starts) (b : Core.Exacts) (c : Core.Tuples) (d : Core.Rejects)
    (e : Core.Loops) (k : Core.Keys) (t : Core.Solves) : Core.Bound := by
  intro ρ M Λ Λ' Even χ h n α εc G δ δp δn δv dA dE ε₂ ε₃ B near snd hA hE calls h₂ h₃
  have e1 := one_le_ec
  have α1 := snd.signs.1
  have p1 : 0 ≤ 1 - 1 / α := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have s5 := e grid ρ M Λ' Even χ α εc G δ B snd
  rw [k ρ M χ B] at s5
  have s6 := s5.trans (mul_le_mul_of_nonneg_left (add_le_add ((add_le_add_left (t ρ M B) _).trans_eq (add_comm ..)) h₃) (by positivity))
  have s4 := (d ρ M Λ' Even χ α εc G δ B snd).trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (chance_nonneg _ _) s6 p1) (rpow_nonneg (by linarith [snd.signs.2.2.1]) _)) _)
  have s3 := (c fresh ρ M Λ' Even χ B n snd.shift calls).trans (add_le_add h₂ s4)
  have s2 := (b ρ M Λ Λ' Even χ h δp δn δv B near).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (chance_nonneg _ _) s3 (by norm_num)) (exp_pos _).le)
  refine (a ρ M Λ Even dA dE B near.piece.1 hA hE).trans (add_le_add_right (s2.trans_eq ?_) _)
  simp only [add_assoc]
theorem fresh_le (m n : ℕ) : (m : ℝ) * (n + 8 * m) / 2 ^ 830 ≤ m * (n + 2 ^ 12 * m) / 2 ^ 830 := by
  gcongr; norm_num
theorem gain_pow {K X α : ℝ} (K0 : 0 ≤ K) (X0 : 0 ≤ X) (α0 : 0 < α) (m : ℕ) : (K ^ α * X) ^ (m / α : ℝ) = K ^ m * X ^ (m / α : ℝ) := by
  rw [mul_rpow (rpow_nonneg K0 _) X0, ← rpow_mul K0, mul_div_cancel₀ _ α0.ne', rpow_natCast]

theorem Three.coreStep_of (h : Core.Bound) (bad : FewBad) (snd : Three.Sounds) (near : Three.Nears) : Three.CoreStep := by
  intro Γ κ δ fit hδ B Qh calls
  have := h Γ.ρ _ _ _ _ _ 3 Qh _ _ _ _ _ _ _ _ _ (Three.ε₂ Γ Qh) (Three.ε₃ Γ) B (near Γ κ δ fit hδ) (snd Γ κ δ fit hδ) bad.1 bad.2.1 calls
    (fresh_le _ _) (le_of_eq (by
      show (Γ.Qa : ℝ) * (1 / 2 ^ 197 + if Γ.ρ.L = 0 then 0 else (((2 ^ 20 : ℕ) : ℝ) / 2 ^ 700)) = _
      unfold Three.ε₃; split_ifs <;> push_cast <;> ring))
  refine this.trans_eq ?_
  have e1 := one_le_ec
  have k0 : 0 ≤ δ.kit := hδ.2.1.kit.1
  have o0 : 0 ≤ Γ.ρ.omega κ.α κ.cut := le_trans (by positivity) fit.weights.2.le
  have α0 : 0 < κ.α := by linarith [fit.sizes.2.2.2]
  rw [gain_pow (by positivity) (by positivity) α0]
  simp only [Three.coreBound, Three.coreTerm, Three.εA, Three.Λs, Three.εcut, Three.keyTerm, Three.targetTerm, Three.model]
  congr 3
  · push_cast; ring
  · ring
theorem Pairs.coreStep_of (h : Core.Bound) (bad : FewBad) (snd : Pairs.Sounds) : Pairs.CoreStep := by
  intro slots Γ K α δp δn row α2 near B Qh calls
  obtain ⟨Λ, s, n⟩ := snd slots Γ K α row α2
  have := h Γ.ρ _ _ _ _ _ 1 Qh _ _ _ _ _ _ _ _ _ (Pairs.ε₂ Γ Qh) (Pairs.ε₃ Γ) B (n δp δn near) s bad.1 bad.2.2 calls
    (fresh_le _ _) (by
      show (Γ.Qa : ℝ) * (1 / 2 ^ 401 + if Γ.ρ.L = 0 then 0 else (((2 ^ 12 : ℕ) : ℝ) / 2 ^ 700)) ≤ _
      unfold Pairs.ε₃; rw [div_eq_mul_one_div (Γ.Qa : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      split_ifs <;> norm_num)
  refine this.trans_eq ?_
  have e1 := one_le_ec
  have α0 : 0 < α := by linarith
  rw [gain_pow (by positivity) (exp_pos _).le α0, ← exp_mul]
  simp only [Pairs.coreBound, Pairs.coreTerm, Pairs.εA, Pairs.keyTerm, Pairs.targetTerm, Pairs.model, Pairs.loss]
  congr 3
  · push_cast; ring
  · rw [mul_zero, add_zero]; congr 4; push_cast; ring
theorem Three.unforgeable_of (front : Three.FrontStep) (core : Three.CoreStep) (hosts : Three.Hosts) : Three.Unforgeable :=
  fun Γ κ δ fit near 𝒜 q n cnt => (front Γ 𝒜 q n cnt).trans (add_le_add_right (mul_le_mul_of_nonneg_left (rpow_le_rpow (chance_nonneg _ _)
    (core Γ κ δ fit near _ _ ((hosts Γ).1 𝒜 q n cnt)) (by norm_num)) (exp_pos _).le) _)
theorem Pairs.unforgeable_of (front : Pairs.FrontStep) (core : Pairs.CoreStep) (hosts : Pairs.Hosts) : Pairs.Unforgeable :=
  fun slots Γ K α δp δn row α2 near 𝒜 q n cnt => (front slots Γ 𝒜 q n cnt).trans
    (add_le_add_right (core slots Γ K α δp δn row α2 near _ _ ((hosts slots Γ).1 𝒜 q n cnt)) _)
end Ogive
