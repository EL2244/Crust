import Graupel.Adaptive.Whole.Statement.Sums
/-! # Graupel under adaptive corruption, for calls in superposition: from sums to one ideal signer

The layer of Adaptive.Whole.Statement.Sums asks the ideal signer for an unlock string when the string is first read. A
read of a corrupted party's coins is a call of the PRF under a shown key, so it can come in superposition. The layer of
this file asks for all strings of a party when the party is corrupted, and it keeps them with the coins that were
explained. It answers all other requests by the same code under the same rules. -/
noncomputable section
namespace Graupel.Falls.Sums.Steady
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof
open Common (Layer)

/-- Marks the requests that answer an oracle call: a call of an oracle below, and a look at coins. -/
def looks : Call → Bool | .ora _ | .look _ => true | _ => false
/-- Asks for the string at the point z, if it is an unlock string of party i that the signer below holds. -/
def fetch (i : Party) (s : Held) (z : Place) : Below Held := match z, s.string z with
  | ⟨j, string, .unlock, x⟩, some τ => if j = i then
      (fun n => { s with written := update s.written ⟨j, string, .unlock, x⟩ (some (n.getD 0)) }) <$> below (.round (.string τ j))
    else pure s
  | _, _ => pure s
variable (E : Evaluator) (n : ℕ)
/-- **From sums to one ideal signer, with looks that keep the state.** A look at the coins of a corrupted party reads what
was written, or else one private oracle. A corruption that is served goes on through the points whose coins entered a sum,
and fetches the party's unlock strings, at one message each. -/
def toSign : Layer (Public engine) Call.Reply Output (Public engine) (Signer.Reply caps engine) Output :=
  { Sums.toSign E n with
    host := fun
      | .look z, s => (·, s) <$> if z.j ∈ s.2.1.fallen then some <$> (s.2.2.written z).elim (call (Sum.inr z)) pure else pure none
      | .fall i, s => (Sums.toSign E n).host (.fall i) s >>= fun r =>
          if r.1.isSome then (r.1, r.2.1, r.2.2.1, ·) <$> s.2.1.taken.foldlM (fetch i) r.2.2.2 else pure r
      | x, s => (Sums.toSign E n).host x s }
end Graupel.Falls.Sums.Steady
