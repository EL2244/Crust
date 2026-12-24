import Rime.Proof.Figures.Plan
open Common
noncomputable section
namespace Rime.Constants
open Shared.Games Real
open scoped ENNReal
def Nonces : Prop := ∀ V : ℕ, Used (32 * V, 1) (V, 1) →
  moment 16384 (sampLaw (32 * V, 1) (V, 1)) (wide 1 V 0) ≤ .ofReal (exp (16383 * vector))
def Dithered : Prop := ∀ ℓ ∈ lines, ∀ pick, moment 16384
  ((sampLaw (2 ^ 32 - 16, 1) (2 ^ 28, 1)).map fun dv k => dither dv (live ℓ.K pick k)) (each ℓ.K fun _ => xiLaw) ≤
    .ofReal (exp (16383 * vector))
def Step : Prop := ∀ ℓ ∈ lines, ∀ P ∈ ℓ.places, ∀ A (s : Pair) c w u (a m y f r : ℝ), 2 ≤ a → 0 < m → 0 < 1 - 1 / Core.placeM P - m →
  0 ≤ y → 0 ≤ f → 0 ≤ r → let x := onCoset A (wide 1 P.V 0) w; let k := verdictLaw P c (scaled s)
  moment a (x.bind k) (three (1 / Core.placeM P) m) ≤ 1 + .ofReal f → x.bind k .accept ≠ 0 →
  x.bind k .accept ≤ .ofReal ((1 + y) / Core.placeM P) →
  moment a (after x k (· = .accept)) ((onCoset A (wide 1 P.V 0) u).map fun z => (z.1 - scale c s.1, z.2 - scale c s.2)) ≤
    1 + .ofReal r →
  moment a (Core.realStep P A s c w) (Core.idealStep P (m / (1 - 1 / Core.placeM P)) A u) ≤
    .ofReal (1 + f + (1 + y) ^ a * r / Core.placeM P)
end Rime.Constants
