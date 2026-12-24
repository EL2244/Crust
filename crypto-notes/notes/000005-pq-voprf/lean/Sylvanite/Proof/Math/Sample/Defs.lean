import Sylvanite.Spec.Math.Sample.Defs
import Sylvanite.Proof.Math.Sample.Prob
import Sylvanite.Proof.Math.Privacy.Poisson
/-!
The ideal laws that the samplers are compared with: a uniform 32-bit value, one pooled magnitude, one base sample and
the coset law, with the centred 128-bit fraction.
-/
namespace Sylvanite.Sample

open scoped ENNReal
open Sylvanite.Privacy Sylvanite.Spec.Sample

/-- A uniform 32-bit value. -/
noncomputable def halfLaw : PMF ℕ := (PMF.uniformOfFintype (Fin (2 ^ 32))).map (·.val)

/-- One pooled magnitude. -/
noncomputable def poolLaw : PMF ℕ := (PMF.uniformOfFintype (Fin (2 ^ 127))).map (slowMag ·.val)

/-- One base sample with a pooled magnitude of its own. -/
noncomputable def base1 : PMF ℤ :=
  halfLaw.bind fun x => poolLaw.map fun r =>
    signed x (if fastMag (x / 2) = 96 then r else fastMag (x / 2))

/-- The 128-bit fraction `c / 2^128` reduced to [-1/2, 1/2). -/
noncomputable def centred (c : ℕ) : ℝ := c / 2 ^ 128 - (c / 2 ^ 127 : ℕ)

/-- The ideal law of one coset output `k`: for a uniform `i < 2^κ`, the point `k + c` is Gaussian
on `ℤ + c` with width `s` about `1/2 - i / 2^κ`. -/
noncomputable def cosetIdeal (κ : ℕ) (s c : ℝ) : PMF ℤ :=
  (PMF.uniformOfFintype (Fin (2 ^ κ))).bind fun i => dGauss s (1 / 2 - (i : ℕ) / 2 ^ κ - c)

end Sylvanite.Sample
