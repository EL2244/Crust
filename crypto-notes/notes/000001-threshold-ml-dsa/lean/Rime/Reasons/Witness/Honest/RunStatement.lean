import Rime.Reasons.Witness.HonestStatement
import Rime.Witness.Honest.RunStatement
/-! # Rime with reasons: an honest run names no party, with primitives that may fail

Stops takes Kind, which only toy primitives are shown to meet. StopsInRun asks only that the primitives work at the digests, coins
and seeds in the record of the run. It does not bound the chance of a stop or of such a failure. -/
open Rime.Model Rime.Witness.Honest Rime.Recorded
noncomputable section
namespace Rime.Reasons.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n}

/-- The setup and the honest coordinator's run. It gives the identity keys and the end. -/
def carried (x : Tests) (p : Description (setting ρ W)) (S : SignerSet (setting ρ W)) (ctx msg : Bytes) (salt : Fin ρ.n → Key) :
    X (signer ρ W) (Keys ρ W × Except (Turn × (Fin ρ.n → Option Why)) Unit) := do
  let y ← setup
  let r ← (carrier p S ctx msg salt).run.serve (answer (reasons W) x) y.2
  pure (y.1, r.1)
/-- At a stop of a run at whose values the primitives work, some party gives a reason, and each reason is one that the
turn can show. -/
def StopsInRun : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, W.C = ∅ → Correct W → ∀ (g : (z : Ora (signer ρ W)) → z.Ans) x p S ctx msg salt t w,
  p.name.length < 256 → Injective p.keys → List.length ctx < 256 →
  ∀ o ∈ (fixed g (noted (carried x p S ctx msg salt))).support, (∀ i, o.1.1 i = some (p.keys i)) → WorksAt o.2 → o.1.2 = .error (t, w) →
  (∃ i, (w i).isSome) ∧ ∀ i, ∀ v ∈ w i, t.Shows v
end Rime.Reasons.Witness
