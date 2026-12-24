import LowerBounds.Rounds.Witness.OneOracleChances
import LowerBounds.Rounds.Proof.Level
import LowerBounds.Rounds.Proof.OneOracleAssemble
/-! # The bound of `OneOracle65` is not empty

The protocol `shares` has three hosts, one round, a stock key in two shares and one public commitment. It meets each
premise of `OneOracle65` on the standard's verifier with `f = 1`, `Q = 16`, `q = 8`, `K = 1` and one class. No forger with a
guess is cheap, so the claim gives the birthday forger of the coordinator and one signer. It costs at most $2^{118}$
calls for each success. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle Fips204
attribute [local irreducible] challenges Key.pk restOf times wZero ballSize
set_option exponentiation.threshold 600

theorem share_ge : (0.499 : ℝ) ≤ ((1 : ℕ) : ℝ) * (0.999 - 1 / 2 ^ 11) / (((3 : ℕ) : ℝ) - 1) := by norm_num

theorem gamma_le {p : ℝ} (hp : 0.499 ≤ p) :
    4.02 * (√(((1 : ℕ) : ℝ) * (8 : ℕ) * Fintype.card Unit * ballSize 49) / p) ≤ 2 ^ 118 := by
  have h : √(((1 : ℕ) : ℝ) * (8 : ℕ) * Fintype.card Unit * ballSize 49) ≤ 0.124 * 2 ^ 118 := by
    rw [Real.sqrt_le_left (by positivity), ball49]; norm_num
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  have : (0 : ℝ) < 2 ^ 118 := by positivity
  nlinarith

variable {ℓ nb : ℕ} (hℓ : 1952 ≤ ℓ) {X₀ : Xof} {b : Bound} {k : Key} (hA : expandA ml65 X₀ b k.rho = some k.A)
  (c₀ : Chal) (h1 : 221 ≤ b.ball) (h2 : b.ball ≤ nb)

include hA h1 h2 in
/-- For each stock key whose matrix expands within the bound, the coordinator and one signer forge at this cost. -/
theorem shares_fall :
    let S := shares hℓ k X₀ b c₀ nb
    let m := requests 1 8 (Fintype.card Unit) (ballSize 49)
    let m' := targets 1 8 (Fintype.card Unit) (ballSize 49)
    ∃ F ∈ S.sets 1, (2 * (16 : ℕ) + m * (8 : ℕ) + m' : ℝ) ≤ 2 ^ 118 * S.success X₀ b c₀ (plain wZero _) 2 F m m' := by
  intro S m m'
  have hg := gamma_le share_ge
  rcases one_oracle65_proof 3 ℓ nb _ _ _ Unit S X₀ b c₀ (plain wZero _) 2 1 16 8 1 0.999 hℓ h1 h2 one_pos (by norm_num)
    (fun j g hj hg hjg => by have := (triangle_proof 3 _ _ _ _ _ _ _ _ _ S.net j g hj hg hjg).1; omega)
    (shares_bounded hℓ k X₀ b c₀) one_pos (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) (shares_signs hℓ hA c₀ h1 h2))
    (by linarith [show (2 : ℝ) ^ 118 ≤ 4.02 * 2 ^ 200 by norm_num]) with ⟨t, -, ht⟩ | ⟨F, hF, -, hc, -⟩
  · have := mul_le_mul_of_nonneg_left (shares_guess hℓ hA c₀ (nb := nb) (by omega) t)
      (show (0 : ℝ) ≤ 2 ^ 192 by positivity)
    exact absurd (ht.trans_le this) (by norm_num)
  · exact ⟨F, hF, hc.trans (mul_le_mul_of_nonneg_right hg (pr_nonneg _))⟩

/-- Such keys and challenges exist, at the least bounds of Appendix C and for any short secret vectors: with zeros in
place of SHAKE128 the matrix expands. -/
theorem keys_exist (s1 : Vector R 5) (s2 : Vector R 6) (n1 : norm s1 ≤ 4) (n2 : norm s2 ≤ 4) : Nonempty Chal ∧
    ∃ k : Key, k.s1 = s1 ∧ k.s2 = s2 ∧ expandA ml65 ⟨fun _ _ => 0, fun _ _ => 0⟩ Bound.least k.rho = some k.A := by
  obtain ⟨A, hA⟩ := expand_zero (fun _ _ => 0) Bound.least (by decide) (List.replicate 32 0)
  exact ⟨Fintype.card_pos_iff.1 (by rw [card_chal, ball49]; norm_num),
    ⟨List.replicate 32 0, A, s1, s2, by simp, n1, n2⟩, rfl, rfl, hA⟩

end LowerBounds.Rounds.Witness
