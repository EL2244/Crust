import Ml87.Glaze.Joined.Proof.Fixed.Priced
import Ml87.Glaze.Joined.Proof.Fixed.Score
import Ml87.Glaze.Joined.Proof.Fixed.Base
import Ml87.Glaze.Joined.Proof.Fixed.Newton
import Ml87.Glaze.Joined.Proof.Fixed.Mask
import Ml87.Glaze.Joined.Proof.Fixed.Coin
-- A copy of `Glaze.Joined.Proof.Fixed.Main` at the constants of ML-DSA-87.
/-! # Samplers in fixed point: the theorems -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Real Fixed

theorem priced : Priced := Fix.priced
theorem testPriced : TestPriced := Fix.testPriced
theorem testMeets : TestMeets := Fix.testMeets
theorem seriesSharp : SeriesSharp := fun _ row _ _ h => ⟨normalSeries, radiusSeries, keepSeries, fun _ _ pass => Fix.newtonSteps row h pass⟩
theorem programsMeet : ProgramsMeet := by
  intro L row σ sharp
  obtain ⟨ρ, mem⟩ := List.exists_mem_of_ne_nil rows (by decide +kernel)
  obtain ⟨σ₀, exact⟩ := sharpExists ρ mem
  have latent := latentProgram ρ { σ with inverse := σ₀.inverse, phi := σ₀.phi } ⟨sharp.normal, sharp.radius, sharp.keep, exact.key⟩
  refine ⟨fun z long => (latent z long).1, fun _ _ s hs u => sharp.radius s hs u, Fix.baseProgram row, fun x κ pass => ?_⟩
  obtain ⟨M, fills, centre⟩ := Fix.centreProgram row sharp pass
  refine ⟨M, fills, fun z ω s hs u long => ?_⟩
  obtain ⟨n1, n2⟩ := (latent z long).2 ω s hs u
  refine ⟨fun n _ reg => ⟨fun i => sharp.keep _, centre _ _ n n1 n2 reg⟩, fun c fit => ?_⟩
  obtain ⟨t1, t2⟩ := Fix.scoreProgram row pass fit (g := ((L.programs σ).draw ((L.programs σ).fix z) ω s u :)) n1 n2 (by
    rw [norm_smul, LinearIsometryEquiv.norm_map, norm_directionAt long, mul_one, Real.norm_of_nonneg (Latent.radiusAt_mem hs u).1]; exact sharp.radius s hs u)
  refine ⟨t1, fun v kept => ⟨σ.normal v / 2 ^ 80, sharp.normal v kept, t2 _ ?_⟩⟩
  have a := abs_le.1 (sharp.normal v kept)
  obtain ⟨W, -, mass, near⟩ := normalCells
  obtain ⟨y, hy⟩ := MeasureTheory.nonempty_of_measure_ne_zero ((mass v).trans_ne (by simp))
  obtain ⟨b1, b2⟩ := (near y).1 (hy.symm ▸ kept)
  rw [show W y = v from hy] at b1
  have : |(σ.normal v : ℝ)| ≤ 12 * 2 ^ 80 := by
    rw [abs_le] at b1 b2 ⊢
    constructor <;> linarith [a.1, a.2, b1.1, b1.2, b2.1, b2.2]
  exact_mod_cast this

end Glaze.Game.Joined
