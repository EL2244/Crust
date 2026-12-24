import Glaze.Game.Quantum.At228.Quantum.Statement.Argument
import Glaze.Game.Quantum.Proof.Argument.Sizes
/-! # The terms of lemma P in numbers, at the set for 228 bits -/
set_option exponentiation.threshold 700
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument
open Real
open Game.Quantum (challengeReads digestReads extractions)
open Game.Quantum.Argument (two_rpow_le)
open Game.Quantum.Argument.Numbers (cast_le challenges_le extractions_le reads_le root_le)
section
variable {q d h m cap : ℕ} (hq : q ≤ 2 ^ 128) (hd : d ≤ 2 ^ 64) (hh : h ≤ 2 ^ 101) (hm : m ≤ 2 ^ 85) (hc : cap ≤ 2 ^ 85)
theorem tiny {x : ℝ} (h0 : 0 ≤ x) : x / 2 ^ 6000 ≤ x / 2 ^ 512 :=
  div_le_div_of_nonneg_left h0 (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
include hq hd hh hm hc
theorem round_le {ε a : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) (e : 2 ^ 192 * ε ≤ a ^ 2) : roundLoss q d h m cap ε ≤ (4.45 * a + 1 / 2 ^ 50) ^ 2 := by
  have q' := cast_le hq; have d' := cast_le hd; have r := reads_le hh hm hc; have c := challenges_le hh hm; have x := extractions_le hm
  have a₁ : √(d * q * ε) ≤ a := root_le ha (le_trans (by
    refine mul_le_mul_of_nonneg_right ?_ hε
    calc (d : ℝ) * q ≤ 2 ^ 64 * 2 ^ 128 := by gcongr
      _ = _ := by norm_num) e)
  have a₂ : √(shifting q h m cap) ≤ 1 / 2 ^ 190 := root_le (by positivity) (by
    unfold shifting; rw [div_le_iff₀ (by positivity)]; linarith)
  have a₃ : √(5 * challengeReads h m * ε) ≤ a / 1024 := root_le (by positivity) (by
    have : 5 * (challengeReads h m : ℝ) * ε ≤ 5 * 2 ^ 102 * ε := by gcongr
    rw [div_pow]; linarith)
  have a₄ : √2 ≤ 1.4143 := root_le (by norm_num) (by norm_num)
  have a₅ : 6 * ((q : ℝ) + digestReads h m cap) * √(shifting q h m cap) ≤ 6 * 2 ^ 129 * (1 / 2 ^ 190) := by
    gcongr; linarith
  have a₆ : π * √(d * q * ε) ≤ 3.1416 * a := by have := pi_lt_d4; gcongr
  unfold roundLoss
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  calc _ ≤ 1.4143 * (3.1416 * a + 6 * 2 ^ 129 * (1 / 2 ^ 190)) + a / 1024 := by gcongr
    _ ≤ _ := by norm_num; linarith
theorem root_small : proofRoot q d h m cap ≤ 1.001 / 2 ^ 31 := by
  have q' := cast_le hq; have d' := cast_le hd; have r := reads_le hh hm hc; have c := challenges_le hh hm; have x := extractions_le hm
  have m' := cast_le hm
  have s : (q : ℝ) + digestReads h m cap ≤ 2 ^ 129 := by linarith
  have s' : (q : ℝ) + challengeReads h m ≤ 2 ^ 129 := by linarith
  have b₁ : ((q : ℝ) + digestReads h m cap) * m / 2 ^ 512 ≤ 2 ^ 129 * 2 ^ 85 / 2 ^ 512 := by gcongr
  have b₂ : ((q : ℝ) + challengeReads h m) * m / 2 ^ 6000 ≤ 2 ^ 129 * 2 ^ 85 / 2 ^ 512 := (tiny (by positivity)).trans (by gcongr)
  have a₁ : √((d : ℝ) * q / 2 ^ 256) ≤ 1 / 2 ^ 32 := root_le (by positivity) (by
    calc (d : ℝ) * q / 2 ^ 256 ≤ 2 ^ 64 * 2 ^ 128 / 2 ^ 256 := by gcongr
      _ = _ := by norm_num)
  have a₂ := root_le (y := 1 / 2 ^ 100) (by positivity) (b₁.trans (by norm_num))
  have a₃ := root_le (y := 1 / 2 ^ 100) (by positivity) (b₂.trans (by norm_num))
  have a₄ : √((extractions m : ℝ) / 2 ^ 512) ≤ 1 / 2 ^ 199 := root_le (by positivity) (by
    rw [div_le_iff₀ (by positivity)]; linarith)
  have a₅ : 8 * ((q : ℝ) + digestReads h m cap) * √((extractions m : ℝ) / 2 ^ 512) ≤ 8 * 2 ^ 129 * (1 / 2 ^ 199) := by gcongr
  calc proofRoot q d h m cap ≤ 2 * (1 / 2 ^ 32) + 17 * (1 / 2 ^ 100) + 1 / 2 ^ 100 + 8 * 2 ^ 129 * (1 / 2 ^ 199) := by
        unfold proofRoot; dsimp only; gcongr
    _ ≤ _ := by norm_num
theorem plain_small : proofPlain q d h m cap ≤ (3.15 / 2 ^ 18) ^ 2 := by
  have q' := cast_le hq; have r := reads_le hh hm hc; have c := challenges_le hh hm; have m' := cast_le hm
  have s : (q : ℝ) + digestReads h m cap ≤ 2 ^ 129 := by linarith
  have s' : (q : ℝ) + challengeReads h m ≤ 2 ^ 129 := by linarith
  have b₁ : ((q : ℝ) + digestReads h m cap) * m / 2 ^ 512 ≤ 2 ^ 129 * 2 ^ 85 / 2 ^ 512 := by gcongr
  have b₂ : ((q : ℝ) + challengeReads h m) * m / 2 ^ 6000 ≤ 2 ^ 129 * 2 ^ 85 / 2 ^ 512 := (tiny (by positivity)).trans (by gcongr)
  have r₁ := round_le hq hd hh hm hc (ε := 2⁻¹ ^ 242) (a := 1 / 2 ^ 25) (by positivity) (by positivity) (by norm_num)
  have r₂ := round_le hq hd hh hm hc (ε := 2⁻¹ ^ 263) (a := 1 / 2 ^ 25) (by positivity) (by positivity) (by norm_num)
  have r₃ := round_le hq hd hh hm hc (ε := 2⁻¹ ^ 252) (a := 1 / 2 ^ 25) (by positivity) (by positivity) (by norm_num)
  have r₄ := round_le hq hd hh hm hc (ε := 2⁻¹ ^ 229) (a := 0.7072 / 2 ^ 18) (by positivity) (by positivity) (by norm_num)
  have b₃ : (digestReads h m cap : ℝ) / 2 ^ 256 ≤ 2 ^ 102 / 2 ^ 256 := by gcongr
  have b₄ : (18 * (m : ℝ)) ^ 2 / 2 ^ 512 ≤ (18 * 2 ^ 85) ^ 2 / 2 ^ 512 := by gcongr
  unfold proofPlain; dsimp only
  exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b₃
    (mul_le_mul_of_nonneg_left b₁ (by norm_num))) b₂) r₁) r₂) r₃) r₄) b₄) (by norm_num)
/-- The root of all terms of the argument. -/
theorem both_small : proofRoot q d h m cap + √(proofPlain q d h m cap) ≤ 3.151 / 2 ^ 18 :=
  (add_le_add (root_small hq hd hh hm hc) (root_le (by positivity) (plain_small hq hd hh hm hc))).trans (by norm_num)
end
theorem argumentSizes : ArgumentSizes := by
  intro q hq d hd h hh m hm cap hc
  have root := root_small hq hd hh hm hc; have plain := plain_small hq hd hh hm hc; have both := both_small hq hd hh hm hc
  have pos : 0 ≤ proofRoot q d h m cap := by unfold proofRoot; positivity
  have e₁ : (2 : ℝ) ^ (61.9 : ℝ) ≤ 2 ^ 62 / 1.01 := two_rpow_le 619 (by positivity) (by norm_num) (by norm_num)
  have e₂ : (2 : ℝ) ^ (32.6 : ℝ) ≤ 2 ^ 36 / 10 := two_rpow_le 326 (by positivity) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · calc proofRoot q d h m cap ^ 2 ≤ (1.001 / 2 ^ 31) ^ 2 := by gcongr
      _ ≤ 1 / (2 ^ 62 / 1.01) := by norm_num
      _ ≤ _ := by gcongr
  · calc proofPlain q d h m cap ≤ 1 / (2 ^ 36 / 10) := plain.trans (by norm_num)
      _ ≤ _ := by gcongr
  · calc (√(proofPlain q d h m cap) + proofRoot q d h m cap) ^ 2 ≤ (3.151 / 2 ^ 18) ^ 2 := by rw [add_comm]; gcongr
      _ ≤ 1 / (2 ^ 36 / 10) := by norm_num
      _ ≤ _ := by gcongr
/-- The part of a round that digests cost has no depth. -/
theorem digests_le {q h : ℕ} (d m cap : ℕ) {ε s : ℝ} (hs : 0 ≤ s) (le : s ≤ q + h) : 360 * s ^ 3 / 2 ^ 512 ≤ roundLoss q d h m cap ε := by
  have l : s ≤ (q : ℝ) + digestReads h m cap := le.trans (by
    have : (h : ℝ) ≤ digestReads h m cap := by exact_mod_cast (by unfold digestReads argumentCalls; omega : h ≤ digestReads h m cap)
    linarith)
  have a : 5 * s / 2 ^ 512 ≤ shifting q h m cap := by
    unfold shifting; gcongr
    have : (0 : ℝ) ≤ extractions m := by positivity
    linarith
  have b : √(5 * s / 2 ^ 512) ≤ √(shifting q h m cap) := sqrt_le_sqrt a
  calc 360 * s ^ 3 / 2 ^ 512 = (√2 * (0 + 6 * s * √(5 * s / 2 ^ 512)) + 0) ^ 2 := by
        rw [add_zero, zero_add, mul_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by positivity)]; ring
    _ ≤ _ := by unfold roundLoss; gcongr <;> positivity
theorem last_le (q d h m cap : ℕ) : roundLoss q d h m cap (2⁻¹ ^ 229) ≤ proofPlain q d h m cap := by
  have z (ε) : 0 ≤ roundLoss q d h m cap ε := sq_nonneg _
  unfold proofPlain; dsimp only
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (add_nonneg (add_nonneg (add_nonneg (by positivity) (z _)) (z _)) (z _))) (by positivity)
theorem voids : Void := by
  refine fun q d h m cap => ⟨fun l => le_trans ?_ (last_le ..), fun l => ?_, fun l => ?_⟩
  · have l' : (2 : ℝ) ^ 225 ≤ d * q := by exact_mod_cast l
    have a : 1 / 4 ≤ √((d : ℝ) * q * 2⁻¹ ^ 229) := le_sqrt_of_sq_le (le_trans (by norm_num) (mul_le_mul_of_nonneg_right l' (by positivity)))
    have b : (1.4 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
    have c := pi_gt_three.le
    refine one_le_pow₀ (le_add_of_le_of_nonneg ?_ (sqrt_nonneg _))
    calc (1 : ℝ) ≤ 1.4 * (3 * (1 / 4) + 0) := by norm_num
      _ ≤ _ := by gcongr; positivity
  · have l' : (2 : ℝ) ^ 254 ≤ d * q := by exact_mod_cast l
    have : 1 / 2 ≤ √((d : ℝ) * q / 2 ^ 256) := le_sqrt_of_sq_le (by rw [le_div_iff₀ (by positivity)]; linarith)
    unfold proofRoot; dsimp only; rw [add_assoc, add_assoc]
    exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  · have r (ε) : 1 ≤ roundLoss q d h m cap ε := le_trans (by norm_num) (digests_le d m cap (s := 2 ^ 168) (by positivity) (by exact_mod_cast l))
    exact ⟨r 0, (r _).trans (last_le ..)⟩
end Glaze.Game.At228.Quantum.Argument
