import Rime.Estimates.Model.Functions
import Rime.Model.Protocol
/-! # Suites 7 and 11: the win on the challenge hash

A signature is trivial if its challenge hash is that of a pick which each honest signer of a session on the message
recorded for one attempt. Sign records the picks that it flags, so no response need have followed. -/
noncomputable section
namespace Rime.Estimates.Recorded
open Classical Finset Function Shared.Games Common
variable {G : Setting} {Q : Type} {R : Q → Type}
/-- The records under one key. -/
abbrev Log (G : Setting) := List (Party G × Note G)
/-- The challenge inputs that the records of a key name. -/
def points (l : Log G) : List Bytes := l.flatMap fun | (_, .answer _ pts) => pts.map (·.2) | _ => []
/-- Each input with its challenge hash. -/
def heads (hash : Bytes → Prog Q R Out) : List Bytes → Prog Q R (List (Bytes × Bytes))
  | [] => pure []
  | x :: l => do let o ← hash x; let r ← heads hash l; pure ((x, take 48 o) :: r)
/-- Party i recorded, for attempt k of the session ct, an input that meets has. -/
def Gave (l : Log G) (has : Bytes → Prop) (i : Party G) (ct : Dig) (k : ℕ) : Prop :=
  ∃ pts x, (i, .answer ct pts) ∈ l ∧ (k, x) ∈ pts ∧ has x
/-- A notion of a trivial signature, on the records, the message and the inputs with its challenge hash. -/
abbrev Notion (G : Setting) := Log G → (msg : Bytes) → (has : Bytes → Prop) → Prop
/-- A session on the message is bound, and each honest signer of it sent its flag set for one attempt whose input meets
has. -/
def Released : Notion G := fun l msg has => ∃ (S : SignerSet G) (ct : Dig) (k : ℕ),
  (∃ j, (j, .bind S ct msg) ∈ l) ∧ ∀ j ∈ S.1, Honest j → Gave l has j ct k
/-- 48 zero bytes, the challenge hash of an attempt with no pick. -/
def zero : Bytes := List.replicate 48 0
/-- The string y verifies and is not trivial. A challenge hash of 48 zero bytes is never trivial. -/
def verdict (Trivial : Notion G) (hash : Bytes → Prog Q R Out) (k : PK) (l : Log G) (ctx M y : Bytes) : Prog Q R Bool := do
  let a ← pointOf hash k (format ctx M) y; let c ← heads hash (points l)
  pure (decide (ctx.length < 256 ∧ a.isSome ∧ ¬ (y.take 48 ≠ zero ∧ Trivial l (format ctx M) fun x => (x, y.take 48) ∈ c)))

end Rime.Estimates.Recorded
