import Whiteout.Proof.General.Clock
import Whiteout.Proof.General.Simulated
/-! # The statements on the capped loop -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
set_option linter.unusedSectionVars false
namespace Whiteout.General.Cap
open AdaptiveHints.Proof
variable {τ : Ty} [Nonempty τ.Salt] {P : Par τ} (𝒜 : Adv τ) {L : Led P} {w : Wid τ}

instance (H : Hyp P L w) (Lc n : ℕ) : IsMarkovKernel (capK 𝒜 H Lc n) :=
  Kernel.IsMarkovKernel.map _ measurable_fst

instance (H : Hyp P L w) (Lc n : ℕ) : IsMarkovKernel (capOut 𝒜 H Lc n) := by
  unfold capOut; infer_instance

noncomputable def m0c (w : Wid τ) : ℝ≥0∞ :=
  ENNReal.ofReal (loS w.α w.ε (Fintype.card τ.κ)) / ((τ.K2 : ℝ≥0∞) + 1)

def KOpen1 (H : Hyp P L w) : Prop := ∀ p : X4 τ × Hid τ, p.1.1.op P 𝒜 = 1 →
  ∀ F : X4 τ × Hid τ → ℝ≥0∞, Measurable F →
    tryT 𝒜 H p {q | (p, q) ∈ accS 𝒜 H} * ∫⁻ x, F x ∂(Solve.K 𝒜 H p) =
      ∫⁻ q, {q | (p, q) ∈ accS 𝒜 H}.indicator (fun q => F (openG 𝒜 L (p, q))) q ∂(tryT 𝒜 H p)

def CapMass (H : Hyp P L w) : Prop := Smoothing P w → ∀ p : X4 τ × Hid τ, Clock.Inv L p.1.1 →
  p.1.1.op P 𝒜 = 1 → m0c w ≤ tryT 𝒜 H p {q | (p, q) ∈ accS 𝒜 H}

def Step8c (H : Hyp P L w) : Prop := ∀ emb ζ sol, Extract P emb ζ sol → ∀ Lc n,
  ∫⁻ x, B1c 𝒜 H Lc n x ∂(Rounded.inIdeal (unif τ.G).toMeasure w.a) ≤ solveProb P emb ζ (B2c 𝒜 H sol Lc) n

end Whiteout.General.Cap
