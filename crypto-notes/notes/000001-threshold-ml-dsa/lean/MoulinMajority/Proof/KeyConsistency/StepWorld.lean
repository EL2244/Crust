import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Proof.KeyConsistency.AboveReveal
import MoulinMajority.Proof.KeyConsistency.StepWorldTotsStep
import MoulinMajority.Proof.Simulation.ShapeDigest
noncomputable section
namespace MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Key.SW
variable {G : Setup} {g : Oracles}

theorem step_sane (keeps : Keeps) (planned : Planned) (_passed : AllCommitted) (ok : G.Ok) (x : Move G) (z : Upst G) (a : ℕ → Omega)
    (h : z.Inv g) (_ha : ∀ m, a m ≠ 0 → RevealsAt g x z m) :
    ∀ r ∈ (upStep0 g x (z.plant a)).support, r.2.1.Sane Task.plan := fun r hr => by
  have k := keeps G Task.plan ok (planned G ok)
  exact k.2.1 x _ _ (sane_plant z a h.1) (k.2.2 (later G g) _ x (z.plant a) r hr)
theorem step_makes (keeps : Keeps) (planned : Planned) (passed : AllCommitted) (ok : G.Ok) (x : Move G) (z : Upst G) (a : ℕ → Omega)
    (h : z.Inv g) (ha : ∀ m, a m ≠ 0 → RevealsAt g x z m) :
    ∀ r ∈ (upStep0 g x (z.plant a)).support, r.2.makes ≤ G.maxKeys := fun r hr =>
  makes_le passed planned ok (step_sane keeps planned passed ok x z a h ha r hr)
theorem step_tots (keeps : Keeps) (planned : Planned) (passed : AllCommitted) (ok : G.Ok) (x : Move G) (z : Upst G) (a : ℕ → Omega)
    (h : z.Inv g) (ha : ∀ m, a m ≠ 0 → RevealsAt g x z m) :
    ∀ r ∈ (upStep0 g x (z.plant a)).support, r.2.2.2 = false → ∀ (no : ℕ) (I : SessionId G) (v : Party G → OutputShares),
      r.2.1.committed[no]? = some (I, v) → ∀ ρ, I.1 = .keygen ρ → ∀ d : Transcript G, d.sid = some I →
        KeyTots (G.params ρ).row (r.2.1.tots d) :=
  step_tots' keeps planned passed ok x z a h
end MoulinMajority
