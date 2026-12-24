import Graupel.Statement.Reductions.Pads
import Graupel.Statement.Protocol
/-! # Graupel under adaptive corruption: the records on pads, and the gate with late keys

The first part keeps the public record of padded inputs: who counts as corrupted on an input, and who has sent on it. The
second part answers the gate of step W1 with no key drawn ahead. The masked openers of a signer are uniform while one of
its gate values is unread. When the last one is read, the key is drawn, and from then on the gate's oracle at this key
gives the masks that fit the openers. The flag bad marks orders of calls that the protocol does not make. It serves the
proof, and no reply depends on it. -/
noncomputable section
open Classical Finset Function Common
namespace Graupel.Falls

/-! ## Padded inputs -/
/-- The corrupted parties, the inputs in use, and for each of them the signers whose pads with all others are fixed
(out) and the signers that have sent. -/
structure Book (X : Type) where (marked : Finset Party) (seen : List X) (out sent : X → Finset Party) (bad : Bool)
namespace Book
variable {X M : Type} (name : X → M) (set : X → Finset Party) (b : Book X)
/-- No input is in use. -/
def start : Book X := ⟨∅, [], fun _ => ∅, fun _ => ∅, false⟩
/-- Takes an input into use. The signers that are corrupted by then are out. Two inputs must not share a name. -/
def touch (x : X) : Book X := if x ∈ b.seen then b else
  { b with seen := x :: b.seen, out := update b.out x (b.marked ∩ set x), bad := b.bad || decide (∃ y ∈ b.seen, name y = name x) }
/-- The signers that count as honest on the input. -/
def honest (x : X) : Finset Party := set x \ b.out x
/-- All of them but j have sent. -/
def Last (x : X) (j : Party) : Prop := (b.honest set x).erase j ⊆ b.sent x
/-- Signer j sends once, while it is not corrupted and each corrupted signer is out. -/
def send (x : X) (j : Party) : Book X := let b := b.touch name set x
  { b with sent := update b.sent x (insert j (b.sent x))
           bad := b.bad || decide ¬ (j ∈ set x ∧ j ∉ b.marked ∧ j ∉ b.sent x ∧ b.marked ∩ set x ⊆ b.out x) }
/-- All honest signers send at once, on an input that is not in use. -/
def all (x : X) : Book X := let b' := b.touch name set x
  { b' with sent := update b'.sent x (b'.honest set x), bad := b'.bad || decide (x ∈ b.seen ∨ b'.honest set x = ∅) }
/-- Party i is corrupted. -/
def mark (i : Party) : Book X := { b with marked := insert i b.marked }
/-- The corrupted signer i goes out on an input in use, and another signer stays. -/
def drop (x : X) (i : Party) : Book X :=
  { b with out := update b.out x (insert i (b.out x))
           bad := b.bad || decide ¬ (x ∈ b.seen ∧ i ∈ b.marked ∧ i ∈ b.honest set x ∧ ((b.honest set x).erase i).Nonempty) }
/-- The pad of the pair i, k at the name n is read. One of the two is corrupted, and out on the input of this name. -/
def edge (n : M) (i k : Party) : Book X :=
  { b with bad := b.bad || decide ¬ ((i ∈ b.marked ∨ k ∈ b.marked) ∧
      ∀ x ∈ b.seen, name x = n → i ∈ b.honest set x → k ∈ b.honest set x → i = k) }
end Book

/-! ## The gate -/
namespace Gate
/-- The point of a gate value: the pair, the view, and the signer whose key it enters. -/
abbrev Edge := (Party × Party) × Digest × Party
/-- The gate value of j for the key of i on the view d. -/
def edgeOf (d : Digest) (i j : Party) : Edge := ((min i j, max i j), d, i)
/-- The private oracles: the gate's oracle at a view, a signer, a key and an attempt, and a mask for each view, signer and
attempt. -/
abbrev Cell := (Digest × Party × Key × Attempt) ⊕ Digest × Party × Attempt
/-- The gate values read so far, the signer sets and masked openers of messages whose key is not drawn ahead, the keys
drawn since, and the openers that were freed. -/
structure State where
  (value : Edge → Option Key) (star : Digest → Party → Option (Finset Party × ByAttempt Opener)) (key : Digest → Party → Option Key)
  (freed : Digest → Party → ByAttempt Opener)
/-- Nothing is read or sent. -/
def State.start : State := ⟨fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ _ => none⟩
variable {Z : Type} {V : Z → Type} (s : State) (cell : Cell → Prog Z V Opener)
/-- The xor of the values that were read for the key of i, over the signers P. -/
def State.sum (d : Digest) (i : Party) (P : Finset Party) : Key :=
  ((List.finRange 128).filterMap fun j => if j ∈ P then s.value (edgeOf d i j) else none).foldl xor 0
/-- e is the last unread value for the key of a message that waits. -/
def State.Closes (e : Edge) (P : Finset Party) (j : Party) : Prop :=
  j ∈ P.erase e.2.2 ∧ e = edgeOf e.2.1 e.2.2 j ∧ ∀ k ∈ (P.erase e.2.2).erase j, (s.value (edgeOf e.2.1 e.2.2 k)).isSome
/-- Reads a gate value. A new value is uniform. If it is the last one for a key, this key is the xor of all values. -/
def State.edge (e : Edge) : PMF (Key × State) := (s.value e).elim ((unif Key).map fun v =>
  let s' := { s with value := update s.value e (some v) }
  (v, match s.star e.2.1 e.2.2 with
    | some (P, _) => if ∃ j, s.Closes e P j then { s' with
        key := update s.key e.2.1 (update (s.key e.2.1) e.2.2 (some (s'.sum e.2.1 e.2.2 (P.erase e.2.2)))) } else s'
    | none => s')) fun v => .pure (v, s)
/-- A call of the gate's oracle. At a key that was drawn late it gives the mask that fits the freed opener. -/
def State.ask (d : Digest) (i : Party) (κ : Key) (a : Attempt) : Prog Z V Opener :=
  if s.key d i = some κ then ((s.star d i).bind (·.2 a)).elim (cell (.inr (d, i, a))) fun m => pure (xor m ((s.freed d i a).getD 0))
  else cell (.inl (d, i, κ, a))
/-- The opener of i for attempt a on the view d is freed. -/
def State.free (d : Digest) (i : Party) (a : Attempt) (o : Opener) : State :=
  { s with freed := update s.freed d (update (s.freed d) i (update (s.freed d i) a (some o))) }
/-- Reads the values e j of the parties of l, in order. -/
def State.edges (e : Party → Edge) : List Party → State → PMF (ByParty Key × State)
  | [], s => .pure (fun _ => none, s)
  | j :: l, s => (s.edge (e j)).bind fun r => (State.edges e l r.2).map fun t => (update t.1 j (some r.1), t.2)
/-- The message of i on the view d, for the signers P and the attempts I. If a value for its key is unread, the masked
openers are uniform. Otherwise the key is known, and the freed openers are masked by the oracle. Then it reads its values
for the other signers. -/
def State.send (d : Digest) (i : Party) (P : Finset Party) (I : Finset Attempt) : Prog Z V ((ByAttempt Opener × ByParty Key) × State) := do
  let r ← if ∃ j ∈ P.erase i, s.value (edgeOf d i j) = none then
      (fun (u : Attempt → Opener) => let m a := if a ∈ I then some (u a) else none
        (m, { s with star := update s.star d (update (s.star d) i (some (P, m))) })) <$> sample (unif _)
    else (·, s) <$> each 56 fun a =>
      if a ∈ I then (fun u => some (xor ((s.freed d i a).getD 0) u)) <$> s.ask cell d i (s.sum d i (P.erase i)) a else pure none
  (fun t => ((r.1, t.1), t.2)) <$> sample (State.edges (fun j => edgeOf d j i) (P.erase i).sort r.2)
end Gate
end Graupel.Falls
