import Glaze.Game.Statement.Tested
import Glaze.Game.Proof.Untested.JoinTools
import Common.Tools.GaussReject
/-! # The same network against all rules: the parts of the proof -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Glaze.Game.Run Real
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (P : Probe Γ) (g : Table Γ)

/-- One turn, with the coin and a test on the true sum. -/
def bareAt (W : Score → Prop) : PoolDraw Γ := fun k d mu => do
  let x := Γ.Δ.rest d P.S P.i
  let e ← sample (each Γ.ρ.K fun _ => listed (Γ.Δ.shape x)); let w ← sample Γ.R.twist; let E ← sample Γ.ρ.coin
  let y ← sample (committed Γ.ρ k.1.2 x (e P.n) w)
  let some p ← steered Γ.rules (world Γ).hash k mu (cells (image k.1.2 y.2)) | pure none
  let θ ← sample (scored Γ.ρ x (e P.n).1.κ y.1.2 p.c)
  pure (if (∀ n, (e n).1.Fits) ∧ W (E.1 + θ - (Γ.ρ.T - 1) * Γ.ρ.half : ℤ) ∧ (e P.n).1.Proves Γ.ρ w p.c y.1.1 θ then
    some (p.c, modq y.2.1 + scale p.c (modq d.secret.1)) else none)
abbrev bareStrict : PoolDraw Γ := bareAt P Γ.ρ.InWindow
def StrictGives : Prop := ∀ Γ Qa Qs (P : Probe Γ), Γ.ρ ∈ rows → P.Fits Qa Qs → Gives strict P (P.ask strict) (bareStrict P)
/-- A simulated pool: a uniform image, its pick, a pass with the chance `a`, and a nonce around `-c x`. -/
def thinned (ρ : Row) (A : Mat) (pick : Common.Vec 6 Fq → Option Chal) (x : RealPair) (s : Common.Vec 5 ℤ) (a : ℝ≥0∞) : PMF (Option Heard) :=
  inside.bind fun t => (pick t).elim (.pure none) fun c => (biased a).bind fun b =>
    if b then (coset ρ A (-shifted c x) t).map fun y => some (c, modq y.1 + scale c (modq s)) else .pure none
def NearAt (W : Row → Score → Prop) (b : ℕ) : Prop := ∀ Γ : Setting, Γ.ρ ∈ rows → ∃ a : ℝ≥0∞, 2⁻¹ ^ b ≤ a ∧ a ≤ 1 ∧
  ∀ (P : Probe Γ) (g : Table Γ) r k d mu, Sane P r k d → ∃ q : PMF (Option Heard),
    Coupled Eq 1 (2⁻¹ ^ 163) (fixed g (bareAt P (W Γ.ρ) k d mu)) q ∧
    renyi 64 q (thinned Γ.ρ k.1.2 (pickOf g k mu) (realRest Γ d P.S P.i) d.secret.1 a) ≤ 1 + 2⁻¹ ^ 65
def StrictNear : Prop := NearAt Row.InWindow 11
def ThinnedSolves : Prop := ∀ Γ (P : Probe Γ) r k d, Sane P r k d → size d.secret.1 ≤ 2 ^ 15 →
  ∀ pick : Common.Vec 6 Fq → Option Chal, (∀ t, ∀ c ∈ pick t, Fit c) → ∀ a, ∀ n ≤ 2 ^ 64,
    mean (Join.listLaw (thinned Γ.ρ k.1.2 pick (realRest Γ d P.S P.i) d.secret.1 a) n)
      (fun l => ind (Varied l ∧ ¬ ∀ i, |leastSquares l i - P.handed d i| ≤ 1)) ≤ 2⁻¹ ^ 63
/-- `narrow`, where each pick is kept with the chance `a`. -/
def narrowAt (a : ℝ≥0∞) (k : Public) (M : Bytes) (n : ℕ) : (world Γ).Prog Prop := do
  let mu ← digest (world Γ).hash k.pk M
  let p ← each n fun _ => do
    let p ← steered Γ.rules (world Γ).hash k mu (← sample (Common.unif (Pad 10)))
    pure (if ← sample (biased a) then p else none)
  pure ¬ ∀ j, 2 ^ 40 ≤ ∑ b, (p b).elim 0 fun p => ‖value (fun k => p.c k) j‖ ^ 2
def RarelyNarrowAt : Prop := ∀ (Γ : Setting) a k M (n : ℕ), a ≤ 1 → n ≤ 2 ^ 64 → 2 ^ 40 ≤ n * a.toReal * steers →
  (world Γ).env.law (narrowAt (Γ := Γ) a k M n) True ≤ 2⁻¹ ^ 100

end Glaze.Game.Untested.Proof
