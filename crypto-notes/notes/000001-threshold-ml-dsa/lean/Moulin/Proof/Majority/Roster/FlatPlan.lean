import MoulinUnaided.Whole.Commit.CheckKeys
import MoulinUnaided.Whole.Parts.Marks
open MoulinUnaided.Whole.CheckKeys
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (honest)
open Moulin.Engine (Task)
open Moulin.Engine.Maj (Act Move Digest Echo Point)
open Moulin.Engine.Maj.Com (Reply)
open MoulinUnaided.Whole.LatticeCommit (ComKeys)
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
variable {G : Setup}

abbrev Gates (G : Setup) := List (Passed G)
abbrev Marks.gs (m : Marks G) : Gates G := m.gates
variable (gs : Gates G)
def Gates.side (r : ℕ) : Bool := (gs.map (·.side)).getD r false
def Gates.rank (r : ℕ) : ℕ := Marking.rank (gs.map (·.side)) r
def Gates.pick (s : Bool) (r : ℕ) : Option ℕ := (gs[r]?.filter (·.side = s)).map fun _ => gs.rank r
def Gates.count (s : Bool) : ℕ := gs.countP (·.side = s)
def Passed.makes (g : Passed G) : Bool := g.task.kind matches .make _
def Gates.record (y : StoredShare) : StoredShare :=
  { y with run := gs.rank y.run, of := gs[y.run]?.elim 0 fun g => if y.of = g.key then g.own else g.own + 1 + y.of }
def Gates.run (r : ℕ) : Run G → Run G
  | .keygen _ ρ rid => .keygen (gs[r]?.elim 0 (·.own)) ρ rid
  | .batch P key => .batch P (gs.record key)
  | .reshare P key ρ rid => .reshare P (gs.record key) ρ rid
def Gates.member (a : PartyRun G) : PartyRun G := ⟨a.seen, match a.stage with | .stored key => .stored (gs.record key) | y => y⟩
def Gates.Wrote (y : StoredShare) : Prop := ∃ g ∈ gs[y.run]?, g.key = y.of

def Then.At (make : Bool) (n : ℕ) (L : Seen G) : Then G → Prop
  | .rho .. => make ∧ L.length = n | .tee .. => make ∧ L.length = n + 3 | _ => ¬ make
def Shaped (r : ℕ) (make : Bool) (a : PartyRun G) : Prop := match a.stage with
  | .made .. => make ∧ a.seen = []
  | .sums _ _ k => Then.At make 1 a.seen k | .coms _ _ k => Then.At make 2 a.seen k | .opens _ _ k => Then.At make 3 a.seen k
  | .entered .. | .resharing .. | .serving .. | .waiting | .listed .. => ¬ make
  | .stored key => key.run = r ∧ gs.Wrote key
  | .idle | .done => True
def Ran (g : Passed G) (u : Run G) : Prop := u.of = g.key ∧ u.parties = g.task.old ∧ match u with
  | .keygen .. => g.makes | .batch _ key | .reshare _ key .. => ¬ g.makes ∧ gs.Wrote key
def Grew (r : ℕ) (relay : Bool) (must : Prop) (z z' : State G) : Prop := ∃ new, z'.tags = new ++ z.tags ∧ (must → new ≠ []) ∧
  (∀ y ∈ new, y.2.1 = r) ∧ z'.stored.map (·.2.run) =
    if new ≠ [] ∧ (relay ∨ ∃ g ∈ gs[r]?, g.makes ∧ ∀ y ∈ new, y.2.2.1.length = 7) then r :: z.stored.map (·.2.run) else z.stored.map (·.2.run)
def Gates.tries (r : ℕ) (j : Party G) : Item G → Option ℕ
  | .request ts _ => some (if ∃ g ∈ gs[r]?, lead g.task.old = some j then #ts else 0) | _ => none
def Waved (r : ℕ) (n : Option ℕ) (z z' : State G) : Prop :=
  z'.requests.map (·.run) = z.requests.map (·.run) ++ (n.map fun _ => r).toList ∧ z'.met = z.met + n.getD 0

abbrev seven (z : Post G) : State G := z.2.2.2.w.1
def Marks.Sees (m : Marks G) (z : State G) : Prop := m.waves = z.requests.map (fun a => (m.gs.side a.run, a.run)) ∧
  m.recs = z.stored.map (fun y => m.gs.side y.2.run) ∧ m.tags = z.tags ∧ m.met = z.met
abbrev post (G : Setup) := bound (G := G) true fun (_ : Unit) _ => pure false
def later (O : (z : Ora) → z.Ans) (y : Call G) (h : Outer y) (z : Post G) : PMF (CheckLayer.Reply (.up ⟨y, h⟩) × Post G) :=
  fixed O ((post G).answer (.up ⟨y, h⟩, none) z)

end MoulinUnaided.Whole.Marking
