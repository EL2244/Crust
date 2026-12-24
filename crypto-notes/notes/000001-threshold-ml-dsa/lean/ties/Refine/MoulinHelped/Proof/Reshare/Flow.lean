import Refine.MoulinHelped.Proof.Deal.Spec
import Refine.MoulinHelped.Proof.Engine.Ext
import Refine.MoulinHelped.Proof.Prepare.Program
import Shared.Games.Base.Mean
open MoulinMajority MoulinHelped
/-! # The steps of resharing, round by round -/
noncomputable section
namespace Refine.Helped.Reshare
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} (X : Tables) (t : MoulinHelped.Task G) (i : Party G) (key : KeyInfo) (ρ : ℕ)

/-- What a party keeps at the commit point: the points of the dealt masks, and an old party's part of them. -/
def kept : PrepResult G := ⟨fun _ => none, fun i o => fun
  | .keyMask => t.plan.points t i o true | .part => if i ∈ t.parties then t.plan.outputs t true [i] fun _ => o.curve t i true 0 else 0 | _ => 0⟩
def dealing : Outgoing G (PartyState G) := { body := fun o => { deal := fun b => t.plan.entry t i o b } }
def locking : Outgoing G (PartyState G) := { echo := t.parties ∪ t.receivers, step := .commit }
def afterLock : EarlyRest G := fun _ _ => .done (kept t)
def afterDeal : EarlyRest G := fun _ _ => .send (locking t) (afterLock t)
def afterGreet : EarlyRest G := fun _ _ => .send (dealing t i) (afterDeal t)
theorem first_eq {S} (h : (Task.reshare S key ρ : MoulinHelped.Task G).receivers ≠ ∅) :
    afterFirst (.reshare S key ρ : MoulinHelped.Task G) i = .send (dealing (.reshare S key ρ) i) (afterDeal (.reshare S key ρ)) := by
  have k : ¬ (Task.reshare S key ρ : MoulinHelped.Task G).slots ≠ 0 := by simp [Task.slots]
  unfold afterFirst Plan.party
  simp only [if_neg k, if_neg h]
  rfl

abbrev LateRest (G : Setup) := Broadcast G → (Party G → Vals) → PostCommit G Unit
/-- The first 2f + 1 new parties, which weigh the triples of the test. -/
def first : Finset (Party G) := ((t.receivers.sort (· ≤ ·)).take (2 * G.f ρ + 1)).toFinset
/-- Round 4: an old party's share times its weight under a pad, and a new party's triples under a pad. -/
def sumOf (o : OutputShares) : Vals := if i ∈ t.parties then cut (5912, 2608) (weightIn t.parties i • o .key + o .pad)
  else cat (5912, 2608) 0 (cut (16, 32) (weightIn (first t ρ) i • triples o + o .pad))
def summing : Outgoing G OutputShares := { body := fun o => { sum := sumOf t i ρ o } }
/-- The new share is the masks plus the sums of the old parties. -/
def heldOf (d : Vals) (o : OutputShares) : Vals := cut (5912, 2608) (o .keyMask + d)
def moreOf (r : Check.Kp × Kq) (o : OutputShares) : Vals := fitSum (5960, 2704) r (cat (5912, 2608) (o .keyMask) (o .tagTest))
def moved : KeyInfo := { key with runNo := 0, committee := ρ }
def storing' : Outgoing G OutputShares := { echo := t.receivers }
def afterStore : LateRest G := fun _ _ => .ask (.report (moved key ρ)) fun _ => .done ()
def stores (d : Vals) : PostCommit G Unit := .ask (.store (moved key ρ) (heldOf d)) fun _ => .send (storing' t) (afterStore key ρ)
/-- The tag test on the new share, and its store. -/
def tested (d : Vals) : PostCommit G Unit := tagTest t i key.keyNo 7 (heldOf d) (skip (5912, 2608) d) moreOf >>= fun _ => stores t key ρ d
def afterSum : LateRest G := fun r _ => if i ∈ t.receivers then tested t i key ρ r.sum else .fail
theorem resharing_eq : resharing t i key ρ 0 = .send (summing t i ρ) (afterSum t i key ρ) := by
  refine congrArg (PartySteps.send _) (funext₂ fun d _ => ?_)
  show (require (i ∈ t.receivers) >>= _ : PostCommit G Unit) = _
  unfold afterSum require
  split <;> rfl

/-- The state past the commit point. -/
def passed (H : Here G) : Here G := { H with l := { H.l with runBelow := .inr 0 } }
/-- The state of a party that has erased its keys with the old parties. -/
def forgot (H : Here G) : Here G := { H with keys := fun j => if j ∈ H.l.task.parties then List.replicate 64 0 else H.keys j }
/-- The points kept past the commit point, in the state H, by a party whose share is s. -/
def keepAt (H : Here G) (s : Vals) : OutputShares := let t := H.l.task; let j := H.l.party
  let out := (kept t).out j H.own + Pi.single .pad (padOver j (t.padSet j) H.own.streams .online)
  fun x => match x, decide (j ∈ t.parties) with
    | .key, true => s | .pad, true => cut (5912, 2608) (out .pad - out .part)
    | .keyMask, false => cut (5912, 2608) (out .keyMask) | .tagTest, false => skip (5912, 2608) (out .keyMask) | .pad, false => out .pad | _, _ => 0
/-- What follows the steps up to the commit point. -/
def rest (s : Vals) : Last (PrepResult G) → Run G (Last Unit)
  | .last m => pure (.last m)
  | .done κ => do
    let keep ← pass κ s; let H ← get
    late X.K keep (serve keep) (resharing H.l.task H.l.party key ρ 0)
theorem reshareRun_eq (d : Duty G) : reshareRun X.K d key ρ = startRun X.K d (rest X key ρ d.share) := rfl
theorem rest_done {H : Here G} {S} (ht : H.l.task = .reshare S key ρ) (s : Vals) (l : Line) :
    next X ((rest X key ρ s (.done (kept H.l.task))).run H).run l = next X ((late X.K (keepAt H s) (serve (keepAt H s))
      (.send (summing H.l.task H.l.party ρ) (afterSum H.l.task H.l.party key ρ)) >>= pure).run (passed H)).run l := by
  rw [bind_pure, ← resharing_eq]
  obtain ⟨⟨⟩⟩ := H
  obtain rfl := ht
  rfl
end Refine.Helped.Reshare
