import Refine.MoulinMajority.Proof.Deal.Spec
import Refine.MoulinMajority.Proof.Prepare.Program
import Shared.Games.Base.Mean
open MoulinMajority MoulinMajority.ResharingField
/-! # The steps of resharing, round by round -/
noncomputable section
namespace Refine.Moulin.Reshare
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} (X : Tables) (t : MoulinMajority.Task G) (i : Party G) (key : KeyInfo) (ρ : ℕ)

/-- What a party keeps at the commit point. -/
def kept : PrepResult G := ⟨fun _ => none, fun i o => fun
  | .checkCoin => cut (16, 32) (t.plan.points t i o false) | .blind => skip (16, 32) (t.plan.points t i o false) | .keyMask => t.plan.points t i o true
  | .part => if i ∈ t.parties then t.plan.outputs t true [i] fun _ => o.curve t i true 0 else 0 | _ => 0⟩
def dealing : Outgoing G (PartyState G) := { body := fun o => { deal := fun b => t.plan.entry t i o b } }
def locking : Outgoing G (PartyState G) := { echo := t.parties ∪ t.receivers, step := .commit }
def afterLock : EarlyRest G := fun _ _ => .done (kept t)
def afterDeal : EarlyRest G := fun _ _ => .send (locking t) (afterLock t)
def afterGreet : EarlyRest G := fun _ _ => .send (dealing t i) (afterDeal t)
theorem first_eq {S} (h : (Task.reshare S key ρ : MoulinMajority.Task G).receivers ≠ ∅) :
    afterFirst (.reshare S key ρ : MoulinMajority.Task G) i = .send (dealing (.reshare S key ρ) i) (afterDeal (.reshare S key ρ)) := by
  have k : ¬ (Task.reshare S key ρ : MoulinMajority.Task G).slots ≠ 0 := by simp [Task.slots]
  unfold afterFirst Plan.party
  simp only [if_neg k, if_neg h]
  rfl

/-- The share with its blinds at an old party, and the masks at a new one. -/
def held (o : OutputShares) : Vals := if i ∈ t.parties then cat (2944, 1280) (o .key) (o .blind) else o .keyMask
def summing : Outgoing G OutputShares := { body := fun o => { sum := if i ∈ t.parties then cut (2960, 1312) (weightIn t.parties i • held t i o + o .pad) else 0 } }
def coining : Outgoing G OutputShares := { body := fun o => { entry := fun _ => if i ∈ t.parties then o .checkCoin else 0 }, echo := t.parties, lists := i ∈ t.parties }
def rowing (r : KP × ResharingField.Kq) : Outgoing G OutputShares :=
  { body := fun o => { entry := fun _ => if i ∈ t.parties ∪ t.receivers then ResharingField.fitSum (2944, 1280) r (held t i o) else 0 }
    echo := t.parties ∪ t.receivers, lists := i ∈ t.parties ∪ t.receivers }
def storing' : Outgoing G OutputShares := { echo := t.receivers }
def moved : KeyInfo := { key with runNo := 0, committee := ρ }
abbrev LateRest (G : Setup) := Broadcast G → (Party G → Vals) → PostCommit G Unit
def afterStore : LateRest G := fun _ _ => .ask (.report (moved key ρ)) fun _ => .done ()
def stores (d : Vals) : PostCommit G Unit :=
  .ask (.store (moved key ρ) fun o => cut (2944, 1280) (o .keyMask + d)) fun _ => .send (storing' t) (afterStore key ρ)
/-- The tests of the last listing pass. -/
def Passes (d : Vals) (r : KP × ResharingField.Kq) (l : Party G → Vals) : Prop := ∃ x ∈ fit G.point t.parties t.f l, ∃ y ∈ fit G.point t.receivers (G.f ρ) l,
  ResharingField.wide (x 0 - y 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) r d)
def afterRows (d : Vals) (r : KP × ResharingField.Kq) : LateRest G := fun _ l =>
  if i ∈ t.receivers ∧ Passes t ρ d r l then stores t key ρ d else .fail
def afterCoin (d : Vals) : LateRest G := fun _ l => (fit G.point t.parties t.f l).elim .fail fun c =>
  .send (rowing t i (ResharingField.wide (c 0))) (afterRows t i key ρ d (ResharingField.wide (c 0)))
def afterSum : LateRest G := fun r _ => .send (coining t i) (afterCoin t i key ρ r.sum)
theorem resharing_eq : resharing t i key ρ 0 = .send (summing t i) (afterSum t i key ρ) := by
  refine congrArg (PartySteps.send _) (funext₂ fun d _ => congrArg (PartySteps.send _) (funext₂ fun _ l => ?_))
  show (fitted t.parties t.f l >>= _ : PostCommit G Unit) = _
  unfold fitted afterCoin
  cases fit G.point t.parties t.f l with
  | none => rfl
  | some c =>
    refine congrArg (PartySteps.send _) (funext₂ fun _ l => ?_)
    show (require (i ∈ t.receivers) >>= fun _ => fitted t.parties t.f l >>= fun x => fitted t.receivers (G.f ρ) l >>= fun y =>
      require (ResharingField.wide (x 0 - y 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) (ResharingField.wide (c 0)) d.sum)) >>= fun _ => _ : PostCommit G Unit) = _
    unfold afterRows Passes require fitted
    by_cases a : i ∈ t.receivers
    · rw [if_pos a]
      cases fit G.point t.parties t.f l with
      | none => rw [if_neg (by simp)]; rfl
      | some x => cases fit G.point t.receivers (G.f ρ) l with
        | none => rw [if_neg (by simp)]; rfl
        | some y =>
          show (require (ResharingField.wide (x 0 - y 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) (ResharingField.wide (c 0)) d.sum)) >>= _ : PostCommit G Unit) = _
          unfold require
          by_cases b : ResharingField.wide (x 0 - y 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) (ResharingField.wide (c 0)) d.sum)
          · rw [@if_pos _ (_) b, if_pos (by simp [a, b])]; rfl
          · rw [@if_neg _ (_) b, if_neg (by simp [b])]; rfl
    · rw [if_neg a, if_neg (by simp [a])]; rfl

/-- The points kept past the commit point, in the state H, by a party whose share is s. -/
def keepAt (H : Here G) (s : Vals) : OutputShares := let t := H.l.task; let j := H.l.party
  let out := (kept t).out j H.own + Pi.single .pad (padOver j t.parties H.own.streams .online)
  fun x => if j ∉ t.parties then (if x = .keyMask then out x else 0) else match x with
    | .key => s | .pad => out .pad - out .part | .checkCoin | .blind => out x | _ => 0
/-- The state past the commit point. -/
def passed (H : Here G) : Here G := { H with l := { H.l with runBelow := .inr 0 } }
/-- What follows the steps up to the commit point. -/
def rest (s : Vals) : Last (PrepResult G) → Run G (Last Unit)
  | .last m => pure (.last m)
  | .done κ => do
    let keep ← pass κ s; let H ← get
    late X.K keep (serve keep) (resharing H.l.task H.l.party key ρ 0)
theorem reshareRun_eq (d : Duty G) : reshareRun X.K d key ρ = startRun X.K d (rest X key ρ d.share) := by
  unfold reshareRun; congr 1
theorem rest_done {H : Here G} {S} (ht : H.l.task = .reshare S key ρ) (s : Vals) (l : Line) :
    next X ((rest X key ρ s (.done (kept H.l.task))).run H).run l = next X ((late X.K (keepAt H s) (serve (keepAt H s))
      (.send (summing H.l.task H.l.party) (afterSum H.l.task H.l.party key ρ)) >>= pure).run (passed H)).run l := by
  rw [bind_pure, ← resharing_eq]
  obtain ⟨⟨⟩⟩ := H
  obtain rfl := ht
  rfl
end Refine.Moulin.Reshare
