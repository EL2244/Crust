import Rime.Mldsa87.Witness.Adaptive.Spec
import Rime.Mldsa87.Witness.GameControls.RunStatement
/-! # Rime at ML-DSA-87 under adaptive corruption: controls with primitives that may fail

Lost and Late promise a win under Works and Passes, which only toy primitives are shown to meet. The claims here drop both premises
for the same two adversaries. Each wins unless a piece of the run fails its draw or its check, a primitive fails at a
value of the run, or (for late) two identity keys are equal. No claim bounds the chance of the first two events. -/
open Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Model.Adaptive Rime.Mldsa87.MaskedForm.Witness.Controls
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Recorded
open Rime.Recorded (noted)
variable {ρ : Row} {W : World ρ.n}

/-- At the rows with N = T + 1, on typed oracles, robber wins with N - 1 corruptions with a chance of at least 1 - halts. -/
def LostInRun : Prop := ∀ ρ ∈ allowed, ρ.n = ρ.t + 1 → ∀ W : World ρ.n, Exact W → (∀ j, j ≤ W.h) → W.C = univ.erase W.h →
  ∀ D : PieceSet (setting ρ W), W.h ∈ D.1 → ∀ d (k : Counts) least weak e, 1 ≤ k.qRun → 1 ≤ k.qG → 2 ^ 12 ≤ k.qH →
  1 - halts ⟨false, e⟩ D d k least weak ≤ Adaptive.chance (typed (signer ρ W)) ⟨false, e⟩ ρ.n k least weak (robber k D d)
variable (x : Tests) (D : PieceSet (setting ρ W)) (d : Output ρ W) (k : Counts) (least : Prop) (weak : Bool)
/-- The run of late after its corruptions, in the static game: seeds are drawn, the description on all identity keys is
named, and rest plays with the values y that late derives. It gives the verdict, and whether rest stopped at the pieces. -/
def image : X (signer ρ W) (Bool × Bool) := do
  let seed ← sample (unif (Fin ρ.n → Key))
  let xi : Fin ρ.n → Key ← each ρ.n fun j => call (Ora.h (.identity (seed j)))
  let y : Fin ρ.n → Key ← each ρ.n fun j => call (Ora.h (.identity (if j ∈ W.C then seed j else 0)))
  let p : Description (setting ρ W) := ⟨[], fun j => (W.identity.gen (xi j)).1⟩
  let r ← (rest D p y).run.serve (Model.host x (typed _))
    ⟨seed, fun j => some (p.keys j), some p, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩
  (·, decide (r.1 = .error true)) <$> Model.final k least weak (r.1.toOption.getD d, 0) r.2
/-- The chance that rest stops at the pieces in this run, or that a primitive fails at the values of the run. -/
def stalls : ℝ := (lazy Ora.law ((fun o => decide (o.1.2 = true ∨ ¬ WorksAt o.2)) <$> noted (image x D d k least weak)) (fun _ => none) true).toReal
/-- At the rows with N = T + 1, on typed oracles, late wins with a chance of at least 1 - clash - stalls. Under Once stalls
is below 1, and under Works and Passes it is 0. -/
def LateInRun : Prop := ∀ ρ ∈ allowed, ρ.n = ρ.t + 1 → ∀ W : World ρ.n, Exact W → (∀ j, j ≤ W.h) → W.C = univ.erase W.h →
  ∀ D : PieceSet (setting ρ W), W.h ∈ D.1 → ∀ d (k : Counts) least weak e, 1 ≤ k.qRun → 1 ≤ k.qG →
  1 - clash W - stalls ⟨false, e⟩ D d k least weak ≤ Adaptive.chance (typed (signer ρ W)) ⟨false, e⟩ (ρ.t + 1) k least weak (late D d) ∧
  (Once W → stalls ⟨false, e⟩ D d k least weak < 1) ∧ (Works W → Controls.Passes W → stalls ⟨false, e⟩ D d k least weak = 0)
end Rime.Mldsa87.MaskedForm.Witness.Adaptive
