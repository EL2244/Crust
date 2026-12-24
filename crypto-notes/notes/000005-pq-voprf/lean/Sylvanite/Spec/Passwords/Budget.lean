import Sylvanite.Spec.Passwords.World
import Sylvanite.Spec.Final.Claims
/-! What an adversary of a password game may spend. -/
namespace Sylvanite.Pw
open Final Final.Model

/-- Hash queries; new server keys; thefts of server keys; calls that run a client of the OPRF; all calls. -/
structure Budget where
  (hash keys thefts own calls : ℕ)

/-- How the calls of a game count, and how many evaluations, key validations, client sessions and hashes
one unit can cause. `all` says that a theft may give every key. -/
structure Weights (G : Type) where
  (key theft own call : G → ℕ)
  (evals loads sessions blocks : ℕ)
  all : Bool := false

variable {Leak G α : Type} {RG : G → Type} {M : Model Bytes H}

structure Weights.Bounds (w : Weights G) (A : Adv M Leak G RG α) (b : Budget) : Prop where
  hash : Model.Hashes A b.hash
  keys : Calls A (Sum.elim w.key fun _ => 0) b.keys
  thefts : Calls A (Sum.elim w.theft fun _ => 0) b.thefts
  own : Calls A (Sum.elim w.own fun _ => 0) b.own
  calls : Calls A (Sum.elim w.call fun _ => 0) b.calls
  pos : 0 < b.keys

/-- The calls that the OPRF then gets. -/
def Weights.count (w : Weights G) (b : Budget) : Count :=
  { hash := b.hash, key := b.keys, upkeep := 0, eval := w.evals * b.calls, value := 0, check := 0, session := 0
    close := 0, load := w.loads * b.calls, start := w.sessions * b.own, finish := w.sessions * b.own }

/-- The hashes of the honest parties, and the keys that are compromised. -/
def Weights.extra (w : Weights G) (b : Budget) : ℕ × ℕ :=
  (w.blocks * b.calls, (if w.all then b.keys else 1) * b.thefts)

end Sylvanite.Pw
