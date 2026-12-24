import Glaze.Game.Quantum.Statement.Argument
/-! # The terms of lemma P in numbers -/
noncomputable section
namespace Glaze.Game.Quantum.Argument
open Real
namespace Numbers
variable {q d h m cap : ℕ} (hq : q ≤ 2 ^ 96) (hd : d ≤ 2 ^ 64) (hh : h ≤ 2 ^ 101) (hm : m ≤ 2 ^ 85) (hc : cap ≤ 2 ^ 85)
theorem root_le {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := sqrt_le_iff.2 ⟨hy, h⟩
theorem cast_le {n k : ℕ} (h : n ≤ 2 ^ k) : (n : ℝ) ≤ 2 ^ k := by exact_mod_cast h
theorem tiny {x : ℝ} (h0 : 0 ≤ x) : x / 2 ^ 6000 ≤ x / 2 ^ 256 :=
  div_le_div_of_nonneg_left h0 (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
include hh hm hc in
theorem reads_le : (digestReads h m cap : ℝ) ≤ 2 ^ 102 := cast_le (by unfold digestReads argumentCalls; omega)
include hh hm in
theorem challenges_le : (challengeReads h m : ℝ) ≤ 2 ^ 102 := cast_le (by unfold challengeReads; omega)
include hm in
theorem extractions_le : (extractions m : ℝ) ≤ 2 ^ 113 := cast_le (by unfold extractions; omega)
include hq hd hh hm hc
set_option exponentiation.threshold 600 in
theorem round_le {ε a : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) (e : 2 ^ 160 * ε ≤ a ^ 2) : roundLoss q d h m cap ε ≤ (4.5 * a + 1 / 2 ^ 27) ^ 2 := by
  have q' := cast_le hq; have d' := cast_le hd; have r := reads_le hh hm hc; have c := challenges_le hh hm; have x := extractions_le hm
  have a₁ : √(d * q * ε) ≤ a := root_le ha (le_trans (by
    refine mul_le_mul_of_nonneg_right ?_ hε
    calc (d : ℝ) * q ≤ 2 ^ 64 * 2 ^ 96 := by gcongr
      _ = _ := by norm_num) e)
  have a₂ : √(shifting q h m cap) ≤ 1 / 2 ^ 134 := root_le (by positivity) (by
    unfold shifting; rw [div_le_iff₀ (by positivity)]; linarith)
  have a₃ : √(5 * challengeReads h m * ε) ≤ a / 32 := root_le (by positivity) (by
    have : 5 * (challengeReads h m : ℝ) * ε ≤ 5 * 2 ^ 102 * ε := by gcongr
    rw [div_pow]; linarith)
  have a₄ : √2 ≤ 1.415 := root_le (by norm_num) (by norm_num)
  have a₅ : 6 * ((q : ℝ) + digestReads h m cap) * √(shifting q h m cap) ≤ 6 * 2 ^ 103 * (1 / 2 ^ 134) := by
    gcongr; linarith
  have a₆ : π * √(d * q * ε) ≤ 3.15 * a := by have := pi_lt_d2; gcongr
  unfold roundLoss
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  calc _ ≤ 1.415 * (3.15 * a + 6 * 2 ^ 103 * (1 / 2 ^ 134)) + a / 32 := by gcongr
    _ ≤ _ := by norm_num; linarith
end Numbers
open Numbers
theorem two_rpow_le {x y : ℝ} (k : ℕ) (hy : 0 ≤ y) (e : x * (10 : ℕ) = k) (h : 2 ^ k ≤ y ^ 10) : (2 : ℝ) ^ x ≤ y := by
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) hy ?_
  rwa [← rpow_natCast, ← rpow_mul (by norm_num), e, rpow_natCast]
set_option exponentiation.threshold 600 in
theorem argumentSizes : ArgumentSizes := by
  intro q hq d hd h hh m hm cap hc
  have q' := cast_le hq; have d' := cast_le hd; have r := reads_le hh hm hc; have c := challenges_le hh hm; have x := extractions_le hm
  have m' := cast_le hm
  have s : (q : ℝ) + digestReads h m cap ≤ 2 ^ 103 := by linarith
  have s' : (q : ℝ) + challengeReads h m ≤ 2 ^ 103 := by linarith
  have b₁ : ((q : ℝ) + digestReads h m cap) * m / 2 ^ 384 ≤ 2 ^ 103 * 2 ^ 85 / 2 ^ 384 := by gcongr
  have b₂ : ((q : ℝ) + challengeReads h m) * m / 2 ^ 6000 ≤ 2 ^ 103 * 2 ^ 85 / 2 ^ 256 := (tiny (by positivity)).trans (by gcongr)
  have root : proofRoot q d h m cap ≤ 1.001 / 2 ^ 15 := by
    have a₁ : √((d : ℝ) * q / 2 ^ 192) ≤ 1 / 2 ^ 16 := root_le (by positivity) (by
      calc (d : ℝ) * q / 2 ^ 192 ≤ 2 ^ 64 * 2 ^ 96 / 2 ^ 192 := by gcongr
        _ = _ := by norm_num)
    have a₂ := root_le (y := 1 / 2 ^ 40) (by positivity) (b₁.trans (by norm_num))
    have a₃ := root_le (y := 1 / 2 ^ 34) (by positivity) (b₂.trans (by norm_num))
    have a₄ : √((extractions m : ℝ) / 2 ^ 384) ≤ 1 / 2 ^ 135 := root_le (by positivity) (by
      rw [div_le_iff₀ (by positivity)]; linarith)
    have a₅ : 8 * ((q : ℝ) + digestReads h m cap) * √((extractions m : ℝ) / 2 ^ 384) ≤ 8 * 2 ^ 103 * (1 / 2 ^ 135) := by gcongr
    calc proofRoot q d h m cap ≤ 2 * (1 / 2 ^ 16) + 17 * (1 / 2 ^ 40) + 1 / 2 ^ 34 + 8 * 2 ^ 103 * (1 / 2 ^ 135) := by
          unfold proofRoot; dsimp only; gcongr
      _ ≤ _ := by norm_num
  have plain : proofPlain q d h m cap ≤ (0.29 / 2 ^ 15) ^ 2 := by
    have r₁ := round_le hq hd hh hm hc (ε := 2⁻¹ ^ 206) (a := 1 / 2 ^ 23) (by positivity) (by positivity) (by norm_num)
    have r₂ := round_le hq hd hh hm hc (ε := 2⁻¹ ^ 219) (a := 1 / 2 ^ 23) (by positivity) (by positivity) (by norm_num)
    have r₃ := round_le hq hd hh hm hc (ε := 2⁻¹ ^ 217) (a := 1 / 2 ^ 23) (by positivity) (by positivity) (by norm_num)
    have r₄ := round_le hq hd hh hm hc (ε := 2⁻¹ ^ 198) (a := 1 / 2 ^ 19) (by positivity) (by positivity) (by norm_num)
    have b₃ : (digestReads h m cap : ℝ) / 2 ^ 192 ≤ 2 ^ 102 / 2 ^ 192 := by gcongr
    have b₄ : (18 * (m : ℝ)) ^ 2 / 2 ^ 512 ≤ (18 * 2 ^ 85) ^ 2 / 2 ^ 512 := by gcongr
    unfold proofPlain; dsimp only
    refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b₃
      (mul_le_mul_of_nonneg_left b₁ (by norm_num))) b₂) r₁) r₂) r₃) r₄) b₄) (by norm_num)
  have pos : 0 ≤ proofRoot q d h m cap := by unfold proofRoot; positivity
  have e₁ : (2 : ℝ) ^ (29.9 : ℝ) ≤ 2 ^ 30 / 1.01 := two_rpow_le 299 (by positivity) (by norm_num) (by norm_num)
  have e₂ : (2 : ℝ) ^ (29.2 : ℝ) ≤ 2 ^ 30 / 1.7 := two_rpow_le 292 (by positivity) (by norm_num) (by norm_num)
  refine ⟨?_, plain.trans (by norm_num), ?_⟩
  · calc proofRoot q d h m cap ^ 2 ≤ (1.001 / 2 ^ 15) ^ 2 := by gcongr
      _ ≤ 1 / (2 ^ 30 / 1.01) := by norm_num
      _ ≤ _ := by gcongr
  · have := root_le (by positivity) plain
    calc (√(proofPlain q d h m cap) + proofRoot q d h m cap) ^ 2 ≤ (0.29 / 2 ^ 15 + 1.001 / 2 ^ 15) ^ 2 := by gcongr
      _ ≤ 1 / (2 ^ 30 / 1.7) := by norm_num
      _ ≤ _ := by gcongr
set_option exponentiation.threshold 600 in
/-- The part of a round that digests cost has no depth. -/
theorem digests_le {q h : ℕ} (d m cap : ℕ) {ε s : ℝ} (hs : 0 ≤ s) (le : s ≤ q + h) : 360 * s ^ 3 / 2 ^ 384 ≤ roundLoss q d h m cap ε := by
  have l : s ≤ (q : ℝ) + digestReads h m cap := le.trans (by
    have : (h : ℝ) ≤ digestReads h m cap := by exact_mod_cast (by unfold digestReads argumentCalls; omega : h ≤ digestReads h m cap)
    linarith)
  have a : 5 * s / 2 ^ 384 ≤ shifting q h m cap := by
    unfold shifting; gcongr
    have : (0 : ℝ) ≤ extractions m := by positivity
    linarith
  have b : √(5 * s / 2 ^ 384) ≤ √(shifting q h m cap) := sqrt_le_sqrt a
  calc 360 * s ^ 3 / 2 ^ 384 = (√2 * (0 + 6 * s * √(5 * s / 2 ^ 384)) + 0) ^ 2 := by
        rw [add_zero, zero_add, mul_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by positivity)]; ring
    _ ≤ _ := by unfold roundLoss; gcongr <;> positivity
set_option exponentiation.threshold 600 in
theorem voids : Void := by
  refine fun q d h m cap => ⟨fun l => ?_, fun l => ?_, fun l => ?_⟩
  · have l' : (2 : ℝ) ^ 190 ≤ d * q := by exact_mod_cast l
    have : 1 / 2 ≤ √((d : ℝ) * q / 2 ^ 192) := le_sqrt_of_sq_le (by rw [le_div_iff₀ (by positivity)]; linarith)
    unfold proofRoot; dsimp only; rw [add_assoc, add_assoc]
    exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  · have r (ε) : 1 / 4 ≤ roundLoss q d h m cap ε :=
      le_trans (by norm_num) (digests_le d m cap (s := 2 ^ 125) (by positivity) (by exact_mod_cast l))
    have r₁ := r (2⁻¹ ^ 206); have r₂ := r (2⁻¹ ^ 219); have r₃ := r (2⁻¹ ^ 217); have r₄ := r (2⁻¹ ^ 198)
    unfold proofPlain; dsimp only
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [add_assoc, add_assoc, add_assoc]
    exact le_add_of_nonneg_of_le (by positivity) (by linarith)
  · exact le_trans (by norm_num) (digests_le d m cap (s := 2 ^ 126) (by positivity) (by exact_mod_cast l))
theorem void (h m cap : ℕ) : 1 ≤ proofRoot (2 ^ 128) (2 ^ 64) h m cap ∧ 1 ≤ roundLoss (2 ^ 128) (2 ^ 64) h m cap 0 :=
  ⟨(voids ..).1 (by norm_num), (voids ..).2.2 (by omega)⟩
end Glaze.Game.Quantum.Argument
