import Refine.Glaze.Statement.Parts.Normal
import Glaze.Statement.KeyCheck
import Glaze.Statement.CombTable
/-! # The score, as integer programs (section 6 of specs/glaze.md) -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives read intProduct par)

namespace Score
/-- The padded score in nats with 80 bits after the point, -(<kc, g_0> + sqrt(b^2 - |kc|^2) g' + b^2 / 2S) / S, where inverse
is 1 / S with 126 bits after the point. -/
def padded (inverse b : ℤ) (kc : R) (x : Latent) : ℤ :=
  let root : ℤ := Nat.sqrt ((b ^ 2 - sq kc.toList).toNat * 2 ^ 160)
  let dot := ∑ i : Fin 256, kc[i] * x.g[i.val]!
  let sum := dot + rounded (root * x.g[256]!) 80 + rounded (b ^ 2 * 2 ^ 32 * inverse) 79
  (-rounded (sum * inverse) 126)
/-- The units in a nat, with 80 bits after the point. -/
def perNat : ℤ := 719126489148627781855033222098769391
/-- theta + 2^-14 z - 2^-29 nats, exact at 94 bits, in units with 56 bits after the point. -/
def inUnits (θ z : ℤ) : ℤ := rounded ((θ * 2 ^ 14 + z - 2 ^ 65) * perNat) 118
/-- The score in units, with the dither of a fresh normal value. -/
def dithered (θ : ℤ) (f : Flow) (i : ℕ) : Option (ℤ × ℕ) :=
  (Normal.standard f i).map fun (z, j) => (roundedUp (inUnits θ z) 56, j)
end Score

/-- The bound b has 16 bits, and the inverse of the scale is below 2^-18. -/
def Scaled (d : params.Derived) : Prop :=
  0 ≤ d.b.val ∧ d.b.val < 2 ^ 16 ∧ 0 ≤ d.inverse_scale.val ∧ d.inverse_scale.val < 2 ^ 108
/-- **score::padded** returns the padded score for each latent in range and each kappa c no longer than b. -/
def Pads : Prop :=
  (∀ d kc x, Scaled d → ranges.latent (latentOf x) → sq (ip kc).toList ≤ d.b.val ^ 2 →
    score.padded d kc d.b x ⦃ θ => θ.val = Score.padded d.inverse_scale.val d.b.val (ip kc) (latentOf x) ⦄) ∧
  ∀ (d : params.Derived) kc x, Scaled d → ranges.latent x → sq kc.toList ≤ d.b.val ^ 2 →
    ranges.theta (Score.padded d.inverse_scale.val d.b.val kc x)
/-- **The padded score is the model's** within 2^-80 nat. Let the rest of the model have kappa / S and the length b / S, and let
the word inverse be 2^126 / S within 2. Then the program, on kappa c and g, gives -<k, g> - B^2/2 of the model's party. -/
def PadsAsModel : Prop := ∀ (r : ℕ) (K : Glaze.Checked r) (S : ℝ) (inverse b : ℤ) (kappa chal : R) (x : Latent),
  2 ^ 18 ≤ S → |inverse - 2 ^ 126 / S| ≤ 2 → 0 ≤ b → b < 2 ^ 16 → (∀ i, K.kappa i = (kappa[i] : ℤ) / S) → K.len = b / S →
  ranges.latent x → sq (intProduct kappa chal).toList ≤ b ^ 2 →
  |(Score.padded inverse b (intProduct kappa chal) x : ℝ) / 2 ^ 80 -
    (K.party fun i => (chal[i] : ℤ)).padded (WithLp.toLp 2 fun i => (x.g[i.val]! : ℤ) / 2 ^ 80)| ≤ 1 / 2 ^ 80
/-- **score::dithered** computes dithered for each score in range, and its value is below 2^62. -/
def Dithers : Prop :=
  (∀ d f i (θ : I128), Gives d f i → ranges.theta θ.val →
    Runs (score.dithered d θ) (Score.dithered θ.val f i) fun r y => r.1.val = y.1 ∧ Gives r.2 f y.2) ∧
  ∀ θ f i, ranges.theta θ → ∀ y ∈ Score.dithered θ f i, |y.1| < 2 ^ 62 ∧ i + 24 ≤ y.2
/-- **The unit is the model's.** Before its last rounding the dithered score is within 2^-56 unit of the exact value, and after
it within half a unit more. -/
def InUnits : Prop := ∀ θ z : ℤ, ranges.theta θ → |z| < 2 ^ 84 →
  let exact : ℝ := (θ / 2 ^ 80 + z / 2 ^ 80 / 2 ^ 14 - 1 / 2 ^ 29) / Glaze.unit
  |(Score.inUnits θ z : ℝ) / 2 ^ 56 - exact| ≤ 1 / 2 ^ 56 ∧ |(roundedUp (Score.inUnits θ z) 56 : ℝ) - exact| ≤ 1 / 2 + 1 / 2 ^ 56

end Refine.Glaze
