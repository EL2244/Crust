import Ogive.Statement.Three.Front
/-! # Lemmas that stand alone: fresh inputs, the dither, verdict bits, the word, and draws on a grid -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Real
open scoped ENNReal
open Rime.Constants (wide Good ec RealPair)

/-- **Lemma 1 (c).** For a uniform matrix, given high bits are among the eight candidates of Steer with a mean chance under 2^-830 over the shift, whatever the
opened sum is. -/
def FreshInputs : Prop := ∀ hid : ℕ, ∃ μ : Mat → ℝ≥0∞, mean (unif Mat) μ ≤ 1 / 2 ^ 830 ∧
  ∀ A w w1, (boxInt 5 (-4) 8).toOuterMeasure {y | ∃ j, (Rime.cells A hid (w + A.app (modq y))).w1 j = w1} ≤ μ A
/-- **The dither** (Lemma 1 of proofs/glaze-committees.md), with a normal pad. -/
def Dithers : Prop := ∀ (ρ : Row) (m σ : ℝ), ∑' n, (rounded ρ.g m σ n).toReal * ρ.ϱ ^ n = ρ.ϱ ^ m * exp ((σ * ρ.u₁) ^ 2 / 2)
/-- **Verdict bits.** Step 3 of the circuit gives b_v from both ends and the carry, and in the range the bit at the true value is [E ≥ n]. -/
def Verdicts : Prop := ∀ (ρ : Row) (E : ℕ) (r : ρ.Circle), ρ.lo < ρ.G → E ≤ ρ.hi →
  (∀ v : ρ.Circle, ρ.verdict E r v = (if r.val ≤ v.val then 1 else 0) + (if (r.val + E + ρ.lo) % ρ.G < v.val then 1 else 0) +
    if ρ.G ≤ r.val + E + ρ.lo then 1 else 0) ∧
  ∀ n : ℤ, -(ρ.lo : ℤ) ≤ n → n ≤ ρ.hi → (ρ.verdict E r (r + n + ρ.lo) = 1 ↔ n ≤ E)
/-- **The word.** On true values o the rows and pads of all places sum to the word Σ b_k e_k, which is zero before the first pass and 1 at it. -/
def Words : Prop := ∀ (Γ : Setting) (s : ℕ) o b (x : Fin 3 → Masks Γ), s ≤ 64 →
  let bit (k : Fin 64) : ZMod 2 := ∑ g, b g k (∑ g, o g k + Γ.ρ.lo)
  let word := ∑ p, Three.Front.share p o (Three.tables s p o b x)
  word = ∑ k : Fin 64 with k.val < s, bit k • Three.clip s k (∑ g, Three.veiled g (x g) k) ∧
    ∀ e : Fin 64, e.val < s → (∀ k < e, bit k = 0) → word e = bit e
/-- **Lemma 5, the draws.** Take a good matrix and the Gaussian of h nonces around any centre, given that the image less t lies on the grid. The value of this
vector is within e_s of uniform. The simulator's draw fails with a chance under 2^-700, and else it has this law. An exact nonce is the case h = 1, m = 0, t = 0. -/
def GridDraws : Prop := ∀ (ρ : Row) A, 1183 ^ 2 < ρ.V → ρ.Gridded → Good A → ∀ (h : ℕ) (m : RealPair) t, 1 ≤ h →
  let law := given (wide h ρ.V m) fun z => ρ.OnGrid (image A z - t)
  RimeCapped.Within ec ((fun z => ρ.value (Common.image A z - t)) <$> law) (unif _) ∧
    Core.drawOn ρ A h m t none ≤ (if ρ.L = 0 then 0 else 1 / 2 ^ 700) ∧ RimeCapped.sure (Core.drawOn ρ A h m t) = law
end Ogive
