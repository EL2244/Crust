import ShortLived.Proof.Plan
import ShortLived.Proof.Sets
/-! # The one-signer bound from the steps of its plan -/
noncomputable section
namespace ShortLived.Plan
open Common Common.Ladder

theorem bound_of (hS : Sets) (hL : Laws) (hA : Ahead) (hK : Keeps) (hC : Copies) (hD : Deconvolves) (hR : Returns)
    (hE : Ends) : Bound := by
  intro S W eS μ fit 𝒜 q w hq hw
  have h1 := hS S W eS μ fit 𝒜 q w ⟨hq, hw⟩
  have h2 := hL S W eS μ fit 𝒜
  rw [hA S W 𝒜, hK S W eS μ fit 𝒜] at h2
  have h3 := hC S W eS μ fit 𝒜
  have h4 := hD S W eS μ fit 𝒜
  have h5 := hR S W eS μ fit 𝒜
  have h6 := hE S W 𝒜
  have split : World.rom.Pr (do let a ← World.rom.matrix; toKey W 𝒜 a (image a.2 (← sample Stock.key))) =
      World.rom.mlwe65 (toKey W 𝒜) + World.rom.Pr (do let a ← World.rom.matrix; toKey W 𝒜 a (← sample (unif _))) := by
    simp only [World.mlwe65, World.mlwe, lwe, World.Pr]; ring
  have k0 : 0 ≤ (1 + eS) ^ (S.cap + 1) := pow_nonneg (by linarith [fit.widths.1]) _
  have c0 : 0 < chi S := Real.exp_pos _
  set d := Real.exp (1280 * slack (Widths.post S.B W.s1 W.y1) + 1536 * slack (Widths.post S.B W.s2 W.y2)) with hd
  have d0 : 0 < d := Real.exp_pos _
  have key : keyFactor S W eS = (1 + eS) ^ (S.cap + 1) * chi S * d := rfl
  have fin : endFactor S W eS = (1 + eS) ^ (S.cap + 1) * chi S * d * chi S := rfl
  rw [key, fin]
  rw [split] at h4
  have a := h5.trans (mul_le_mul_of_nonneg_left h6 c0.le)
  have b := h4.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl a) d0.le)
  have c := h3.trans (mul_le_mul_of_nonneg_left b c0.le)
  have e := h2.trans (mul_le_mul_of_nonneg_left c k0)
  nlinarith [e, h1]

/-- The same chain under the rules on oracles, with the rule form of the first step. -/
theorem boundRules_of (hS : SetsRules) (hL : Laws) (hA : Ahead) (hK : Keeps) (hC : Copies) (hD : Deconvolves) (hR : Returns)
    (hE : Ends) : BoundRules := by
  intro S W eS μ fit 𝒜 w v hw hv
  have h1 := hS S W eS μ fit 𝒜 w v hw hv
  have h2 := hL S W eS μ fit 𝒜
  rw [hA S W 𝒜, hK S W eS μ fit 𝒜] at h2
  have h3 := hC S W eS μ fit 𝒜
  have h4 := hD S W eS μ fit 𝒜
  have h5 := hR S W eS μ fit 𝒜
  have h6 := hE S W 𝒜
  have split : World.rom.Pr (do let a ← World.rom.matrix; toKey W 𝒜 a (image a.2 (← sample Stock.key))) =
      World.rom.mlwe65 (toKey W 𝒜) + World.rom.Pr (do let a ← World.rom.matrix; toKey W 𝒜 a (← sample (unif _))) := by
    simp only [World.mlwe65, World.mlwe, lwe, World.Pr]; ring
  have k0 : 0 ≤ (1 + eS) ^ (S.cap + 1) := pow_nonneg (by linarith [fit.widths.1]) _
  have c0 : 0 < chi S := Real.exp_pos _
  set d := Real.exp (1280 * slack (Widths.post S.B W.s1 W.y1) + 1536 * slack (Widths.post S.B W.s2 W.y2)) with hd
  have d0 : 0 < d := Real.exp_pos _
  have key : keyFactor S W eS = (1 + eS) ^ (S.cap + 1) * chi S * d := rfl
  have fin : endFactor S W eS = (1 + eS) ^ (S.cap + 1) * chi S * d * chi S := rfl
  rw [key, fin]
  rw [split] at h4
  have a := h5.trans (mul_le_mul_of_nonneg_left h6 c0.le)
  have b := h4.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl a) d0.le)
  have c := h3.trans (mul_le_mul_of_nonneg_left b c0.le)
  have e := h2.trans (mul_le_mul_of_nonneg_left c k0)
  nlinarith [e, h1]
end ShortLived.Plan
