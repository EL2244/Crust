import Glaze.Committees.Proof.Rows.Count
import Glaze.Committees.Proof.Rows.Fit
import Glaze.Committees.Proof.Attempt.One
/-! # Lemma 4 on the samplers of the rows -/
noncomputable section
namespace Glaze.Committees
open Classical Function Common Real
open Ogive hiding noise
open Ogive.Ints hiding noiseLaw plain
open Ogive.Ints.Nonce (piece_near sample_near sample_le exact_cells size_lt)
open Rime.Constants (vector Fits FitsDist)
open AllLive (wt shift Filter)

theorem fits : ∀ r ∈ rows, FitsDist r.ρ.dist ∧ Fits (32 * r.ρ.V, 1) (r.ρ.V, 1) ∧
    Rime.Lemmas.Sampler.bound (32 * r.ρ.V) 1 < 2 ^ 22 ∧ Rime.Lemmas.Sampler.bound r.ρ.V 1 < 2 ^ 20 := by decide +kernel
theorem wt_nonneg (v : Pair) : 0 ≤ wt v v :=
  add_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
theorem count_close {ρ : Row} {τ} (F : Fit ρ τ) (g5 : ρ.g = 5) {T : Program} (hT : T.Within ρ) {Y y o X} (hy : Rime.gaussianSample (32 * ρ.V, 1) (ρ.V, 1) Y = some y)
    (fil : Filter (sampleInBall o)) (pass : ρ.Passes X) :
    Close errors.count ((·.elim 0 fun ξ : Noise => (T ξ.2.1 ξ.2.2 y (sampleInBall o) X - ξ.1) >>> (60 : ℕ)) <$> given noiseLaw (·.isSome))
      (ρ.exactCount y (sampleInBall o) X) := by
  have d : 0 < Row.D₂ := lt_of_lt_of_le (by norm_num) D₂_ge
  have short := shorts ρ X o (by have := F.wide; omega) pass fil
  have ν : (0 : ℝ) ≤ wt (shift (sampleInBall o) X) (shift (sampleInBall o) X) / (288 * ρ.V) :=
    div_nonneg (by exact_mod_cast wt_nonneg _) (by positivity)
  have lo : 1 ≤ (ρ.B ^ 2 - wt (shift (sampleInBall o) X) (shift (sampleInBall o) X) / (288 * ρ.V)) / Row.D₂ ^ 2 := by
    rw [one_le_div (by positivity)]; linarith [F.pad.1]
  have hi : (ρ.B ^ 2 - wt (shift (sampleInBall o) X) (shift (sampleInBall o) X) / (288 * ρ.V)) / Row.D₂ ^ 2 ≤ 37 ^ 2 := by
    rw [div_le_iff₀ (by positivity), ← mul_pow]; linarith [pow_le_pow_left₀ F.B_pos.le F.pad.2.le 2]
  have c := given_close (C := (ρ.Λ / 3 + ρ.B ^ 2 / 2 + wt y (shift (sampleInBall o) X) / (96 * ρ.V)) / (log 2 / 2 ^ 65)) (sqrt_nonneg _)
    (sqrt_le_iff.2 ⟨by norm_num, (sub_le_self _ zero_le_one).trans hi⟩) (fun j k => T j k y (sampleInBall o) X) fun ξ ⟨b, e, h⟩ => by
      have := hT b e ξ Y y o X h hy fil pass
      simp only [Row.exactTotal, g5] at this
      rw [add_div, div_div]; exact this
  have e := Score.rounded_eq (g := 5) (m := ρ.Λ / 3 + ρ.B ^ 2 / 2 + wt y (shift (sampleInBall o) X) / (96 * ρ.V)) (by norm_num) lo
  rw [Row.exactCount, Row.u₁, g5, ← e]
  exact c
theorem errors_le : 0 ≤ errors.count ∧ errors.nonce + errors.count ≤ 2166 / 2 ^ 92 := by
  obtain ⟨u0, u1⟩ := unit_le; obtain ⟨v0, v1⟩ := vector_mem
  have := two_rpow_le (x := -118.1) (n := 118) (by norm_num)
  refine ⟨by unfold errors; positivity, ?_⟩
  change vector + (8 * unit + _ + _ + _) ≤ _
  norm_num at *; linarith
attribute [local irreducible] Rime.gaussianSample in
theorem sampledNear : Sampled := by
  refine ⟨?_, fun Qa a Qs b => ?_⟩
  · rintro r h Γ ⟨e, ⟨T, hT, e'⟩, -⟩
    obtain ⟨piece, cells, one, two⟩ := fits r h
    have F := (rowsFit r h).1
    have g5 := (sized r h).2.1
    obtain ⟨⟨y, hy⟩, n⟩ := sample_near cells
    obtain ⟨x, -, ex⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    refine ⟨⟨?_, ?_, ?_, errors_le.2.trans (by norm_num)⟩, ?_⟩
    · rw [e, e']
      refine ⟨piece_near _ piece, fun A _ => ?_, fun A => ⟨⟨x, PMF.mem_support_uniformOfFintype (α := Rime.Strings) x, Option.isSome_iff_exists.2 ⟨y, ex⟩⟩,
        fun x y e => ⟨size_lt (sample_le cells e).1 one, size_lt (sample_le cells e).2 two, .inl F.sizes.1⟩⟩⟩
      rw [exact_cells F.sizes.1]
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] at n
      exact n
    · rw [e, e']; exact ⟨some_noise, fun A x y o X hy fil pass => count_close F g5 hT hy fil pass⟩
    · rw [e, e']; exact ⟨by unfold errors; positivity, excess _ _ g5⟩
    · have c := errors_le.1
      have q : (0 : ℝ) ≤ Γ.Qa := Nat.cast_nonneg _
      have : errors.nonce + errors.count = 2824 * 2 ^ (-92.43 : ℝ) + 2 * 2 ^ (-118.1 : ℝ) + 1 / 2 ^ 86 + 1 / 2 ^ 90 := by unfold errors vector; ring
      rw [Three.Λs, printedLoss, ← this, Nat.cast_zero]
      change vector + 3 * Γ.Qa * (vector + errors.count) ≤ (3 * Γ.Qa + 1) * (vector + errors.count) + _
      linarith
  · have a' : (Qa : ℝ) ≤ 2 ^ 70 := by exact_mod_cast a
    have b' : (Qs : ℝ) ≤ 2 ^ 64 := by exact_mod_cast b
    have : errors.nonce + errors.count = 2824 * 2 ^ (-92.43 : ℝ) + 2 * 2 ^ (-118.1 : ℝ) + 1 / 2 ^ 86 + 1 / 2 ^ 90 := by unfold errors vector; ring
    have m := mul_le_mul (show 3 * (Qa : ℝ) + 1 ≤ 3 * 2 ^ 70 + 1 by linarith) errors_le.2 (by rw [this]; positivity) (by positivity)
    have k := mul_le_mul (show 36 * (Qs : ℝ) * 640 ≤ 36 * 2 ^ 64 * 640 by linarith) (two_rpow_le (x := -105.1) (n := 105) (by norm_num)) (by positivity) (by positivity)
    rw [printedLoss, ← this]
    norm_num at m k ⊢; linarith
end Glaze.Committees
