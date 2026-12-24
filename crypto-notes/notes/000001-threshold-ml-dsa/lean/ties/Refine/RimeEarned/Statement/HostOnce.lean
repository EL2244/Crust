import Refine.RimeEarned.Statement.HostBound
/-! # Single use on the histories of one host

Sessions get numbers at their Commit, and each change of a session is recorded beside the host of the specification. The claim
reads these changes, and not the replies that left. -/
noncomputable section
namespace Refine.RimeEarned
open Classical Rust Fips204 RimeCapped List

namespace Host
/-- The flagged attempts of a state. -/
def State.ready : State → ℕ → Option Ready | .flagged d => d.ready | _ => fun _ => none
/-- A change of a session: its number, the host before the call, and its state before and after. Before a new session stands
ended. -/
structure Use where (label : ℕ) (host : Host) (before after : State)
/-- The change erases the flagged attempt j, as a response to it does (Once). -/
def Use.answers (u : Use) (j : ℕ) : Prop := (u.before.ready j).isSome ∧ u.after.ready j = none
/-- The host, the numbers of its sessions in their order, the next number, and the changes so far, the last one first. -/
structure Trace where (host : Host) (names : List ℕ) (made : ℕ) (uses : List Use)
/-- The trace after a call that leaves h'. If the call only drops sessions, the others keep their numbers. Else each session keeps
its place, a new one takes the next number, and each change to a state that has not ended is recorded. -/
def Trace.next (t : Trace) (h' : Host) : Trace :=
  if h'.slots <+ t.host.slots then
    { t with host := h', names := ((t.host.slots.zip t.names).filter (·.1 ∈ h'.slots)).map (·.2) } else
  let names := t.names ++ [t.made]
  let pairs : List ((Slot × Slot) × ℕ) := ((t.host.slots ++ [default]).zip h'.slots).zip names
  let changed := pairs.filter fun x => x.1.1 ≠ x.1.2 ∧ x.1.2.state ≠ .ended
  ⟨h', names.take h'.slots.length, t.made + 1, changed.map (fun x => ⟨x.2, t.host, x.1.1.state, x.1.2.state⟩) ++ t.uses⟩
/-- The histories of one host with their traces. -/
inductive Traced (φ : Fns) (rowOf : Bytes → Row) : Ledger → Trace → Prop
  | start (machine process limits keyOf) : Traced φ rowOf (.new machine process limits keyOf) ⟨.new machine process limits, [], 0, []⟩
  | call {w w' t} : Traced φ rowOf w t → Call φ rowOf w w' → Traced φ rowOf w' (t.next w'.host)
/-- The change u is the Commit that makes a session under a new number, or a step of the party on a state that an earlier change
of this session left. -/
def Use.Comes (φ : Fns) (u : Use) (earlier : List Use) : Prop :=
  ((∀ v ∈ earlier, v.label ≠ u.label) ∧ u.before = .ended ∧
    ∃ account fresh b d reply, (RimeEarned.commit φ u.host.proc account fresh b).1 = .ok (d, reply) ∧ u.after = .committed d) ∨
  (∃ v ∈ earlier, v.label = u.label ∧ v.after = u.before) ∧
    ∃ account gid a b reply, (u.host.step φ account gid a b u.before).1 = .next u.after reply
/-- The later change u is at a later step than v, or both are at Respond and answer no attempt in common. -/
def Use.After (u v : Use) : Prop :=
  v.before.waits < u.before.waits ∨ v.before.waits = 6 ∧ u.before.waits = 6 ∧ ∀ j, ¬ (v.answers j ∧ u.answers j)
end Host
/-- Each session has a number of its own, each state descends from the Commit of its session, a session passes each of Open,
Refine, Reveal and Sign once at most, and each of its attempts is answered once at most. -/
def SingleUse : Prop := ∀ φ rowOf w t, Host.Traced φ rowOf w t →
  t.host = w.host ∧ t.names.length = w.host.slots.length ∧ t.names.Nodup ∧
  ∀ u earlier, u :: earlier <:+ t.uses → u.Comes φ earlier ∧ ∀ v ∈ earlier, v.label = u.label → u.After v
end Refine.RimeEarned
