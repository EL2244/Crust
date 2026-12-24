-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpHooks`.
import MoulinHelped.Adaptive.Static.Model.Claims
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type}

def retagging (a : OnlineRun G) (x : Step) (s : State G) : X (State G) := match x with
  | .tag k of y sums => s.retag a k of y sums | _ => pure s
abbrev Pad (G : Setup) := OnlineRun G → Outgoing G OutputShares → Vals → State G → X (Vals × State G)
def hooksOf (wide : Bool → X Vals) (tag : Bool) (pad : Pad G) : Hooks G X :=
  ⟨id, wide, if tag then retagging else fun _ _ => pure, pad⟩

def testMasks (u : Vals) : Vals := only (fun e => (e ∈ [2, 5, 6, 7], e ∈ [2, 5, 6, 7])) u
def Task.unguarded (t : Task G) (aim : OutputShares) : OutputShares := match t with | .batch .. => update aim .macKeys 0 | _ => aim
def Task.untagged (t : Task G) (aim : OutputShares) : OutputShares := match t with
  | .keygen _ => update (update aim .macKeys (cat (16, 32) 0 (skip (16, 32) (aim .macKeys)))) .tagTest (testMasks (aim .tagTest))
  | .reshare .. => update aim .keyMask (cat (5912, 2608) (aim .keyMask) (testMasks (skip (5912, 2608) (aim .keyMask))))
  | _ => aim

def State.seen (s : State G) :=
  (s.tags, s.stored.map fun x => (x.1, x.2.1, cut (2944, 1280) x.2.2), s.reports, s.sessions, s.fast.marks.map (·.1),
    s.runs.map fun b => (b.party, b.own.1, b.transcript.task, if b.transcript.task matches .keygen _ then cut (2944, 1280) (keyWithMasks b.own.2) else 0))
def Sees (last : α → State G → X Bool) : Prop := ∀ a (s s' : State G), s'.seen = s.seen → last a s' = last a s
end MoulinHelped.Adaptive
