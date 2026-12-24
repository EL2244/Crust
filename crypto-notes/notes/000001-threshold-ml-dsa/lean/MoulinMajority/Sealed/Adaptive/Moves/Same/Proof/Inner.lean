import MoulinMajority.Sealed.Adaptive.Moves.Same.Proof.Base
/-! # The inner steps of a key run, translated -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
open Moulin.Engine (nth)
variable {G : Setup} {C : Finset (Party G)} {β β' : Type}

abbrev upStored (z : Option (MoulinMajority.KeyInfo × Vals)) : Option (KeyInfo × Vals) := z.map fun y => (y.1.up, y.2)
abbrev upMoved (y : MoulinMajority.Sealed.OnBytes.Moves.Moved (G.static C)) : Moved G := (upOut y.1, upMemory y.2.1, upStored y.2.2)
theorem asking_same {f : β → β'} (own) (p : MoulinMajority.PostCommit (G.static C) β) :
    Carries id (fun _ y => y) (fun y => (upPost f y.1, upStored y.2)) (MoulinMajority.Sealed.OnBytes.Moves.asking own p) (asking (upShares own) (upPost f p)) := by
  induction p with
  | ask x k ih =>
    cases x with
    | store key sh => exact (ih ()).map fun _ => by dsimp only; rw [shares_down_up]; rfl
    | _ => exact (answered_same _).bind fun y => ih y
  | _ => exact .pure rfl
variable (i : Party G) (t : MoulinMajority.Task (G.static C)) (m : MoulinMajority.Sessions.Memory (G.static C))
theorem onward_same (a p) {a' p' m'} (ha : upPhase a = a') (hp : upPost (Option.map (·.up)) p = p') (hm : upMemory m = m') :
    AlikeCode upMoved (MoulinMajority.Sealed.OnBytes.Moves.onward t m a p) (onward t.up m' a' p') := by
  subst ha hp hm
  refine ((asking_same a.own p).via (z := upNeed) (w := downNeed) (h' := fun z => call (Need.ora z)) fun z => ⟨rfl⟩).bind fun y => ?_
  refine (send_same t true a shares_down_up y.1).bind fun _ => .pure ?_
  simp only [upMoved, upMemory, up_phases]; rfl
theorem dealt_same : AlikeCode upBoth (MoulinMajority.Sealed.OnBytes.Moves.dealt i t) (dealt i t.up) := by
  unfold MoulinMajority.Sealed.OnBytes.Moves.dealt dealt
  have s (j out) : AlikeCode (fun (y : MoulinMajority.PairStreams) (u : Use) => y u.down) (call (MoulinMajority.Sessions.Need.stream t j out)) (call (Need.stream t.up j out)) :=
    .ask (MoulinMajority.Sessions.Need.stream t j out) fun y => funext fun u => congrArg y (use_up_down u)
  refine Carries.bind (g := fun v j => upPair (v j)) (.each fun j => (s j true).bind fun _ => (s j false).bind fun _ => by exact .pure rfl) fun keys => ?_
  have := send_same (h := (·.up)) (e := PartyState.down C) (q := id) (R' := fun _ : Empty => Unit) (r := fun _ => id) (f := MoulinMajority.PrepResult.up) t false
    (⟨i, ⟨t, [{}]⟩, ⟨keys, 0, 0⟩, [], none, none⟩ : MoulinMajority.Sessions.Batch (G.static C)) state_down_up
    (match t.plan.party t i with | .send _ k => k {} 0 | p => p)
  rw [up_plan, ← up_party]
  refine Carries.bind (g := fun y => (upOut y.1, upBatch y.2)) (Eq.mp ?_ this) fun _ => .pure rfl
  congr 2
theorem entered_same (v rid w a κ) : AlikeCode upMoved (MoulinMajority.Sealed.OnBytes.Moves.entered i t m v rid w a κ) (entered i t.up (upMemory m) v rid w (upBatch a) κ.up) := by
  have out : κ.up.out i (upBatch a).own + Pi.single .pad (padOver i t.up.parties (upBatch a).own.streams .online) =
      upShares (κ.out i a.own + Pi.single .pad (MoulinMajority.padOver (G := G.static C) i t.parties a.own.streams .online)) := by
    rw [show Output.pad = MoulinMajority.Output.pad.up from rfl, up_single, show Use.online = MoulinMajority.Use.online.up from rfl, up_padOver]
    simp only [upBatch, MoulinMajority.Run.up, MoulinMajority.PrepResult.up, state_down_up, up_parties]; rfl
  unfold MoulinMajority.Sealed.OnBytes.Moves.entered entered
  dsimp only
  rw [out]
  cases t with
  | keygen ρ =>
    refine onward_same _ _ _ _ ?_ (steps_map (up_keygenFinish ..) fun _ => rfl) rfl
    rw [show Output.wideMask = MoulinMajority.Output.wideMask.up from rfl, up_single]; rfl
  | batch => exact .pure rfl
  | reshare S key ρ =>
    refine onward_same _ _ _ _ ?_ (steps_map (up_resharing ..) fun _ => rfl) rfl
    simp only [upPhase, MoulinMajority.Run.up, List.map_nil, Option.map_none]
    congr 1
    funext x
    by_cases u : i ∈ S <;> cases x <;> simp [upShares, Output.down, u]
theorem replied_same (v rid w) (r : MoulinMajority.Broadcast (G.static C)) (handed tags) :
    AlikeCode upMoved (MoulinMajority.Sealed.OnBytes.Moves.replied i t m v rid w r handed tags) (replied i t.up (upMemory m) v rid w r.up handed tags) := by
  unfold MoulinMajority.Sealed.OnBytes.Moves.replied replied
  rw [show (upMemory m).phases 0 = (m.phases 0).map upPhase from rfl, show (upMemory m).batch = m.batch.map upBatch from rfl]
  rcases m.phases 0 with _ | a
  · rcases m.batch with _ | a
    · exact .pure rfl
    refine (hear_same t false a r handed tags).bind fun o => ?_
    rcases o with _ | o | p
    · exact .pure rfl
    · exact .pure rfl
    have n : (upBatch a).transcript.past.length = a.transcript.past.length := List.length_map _
    simp only [Option.map_some, Sum.map_inr, n, up_receives]
    cases p with
    | done κ => exact entered_same i t m v rid w _ κ
    | _ => exact (send_same _ false _ state_down_up _).map fun _ => rfl
  · refine (hear_same t true a r handed tags).bind fun o => ?_
    rcases o with _ | o | p
    exacts [.pure rfl, .pure rfl, onward_same t m _ p rfl rfl rfl]

/-! ## Sets and lists of parties -/
theorem up_everyone : everyone t.up = MoulinMajority.Sealed.OnBytes.Moves.everyone t := by cases t <;> rfl
theorem up_mates : mates i t.up = MoulinMajority.Sealed.OnBytes.Moves.mates i t := by cases t <;> rfl
theorem up_tagging (d) : tagging t.up d = MoulinMajority.Sealed.OnBytes.Moves.tagging t d := by cases t; exacts [rfl, up_taggers _ d, rfl]
theorem up_keyIn : keyIn t.up = (MoulinMajority.Sealed.OnBytes.Moves.keyIn t).map (·.up) := by cases t <;> rfl
theorem up_ordered (s) : placed t.up s = MoulinMajority.Sealed.OnBytes.Moves.placed t s := by cases t <;> rfl
theorem up_bare : bare t.up = (MoulinMajority.Sealed.OnBytes.Moves.bare t).up := by cases t <;> rfl
theorem up_target : target t.up = MoulinMajority.Sealed.OnBytes.Moves.target t := by cases t <;> rfl
theorem up_confirmed : confirmed (upMemory m) = (MoulinMajority.Sealed.OnBytes.Moves.confirmed m).up := by
  have e : ((upMemory m).phases 0).any (·.result.isSome) = (m.phases 0).any (·.result.isSome) := by
    rw [show (upMemory m).phases 0 = (m.phases 0).map upPhase from rfl]
    rcases m.phases 0 with _ | ⟨_, _, _, _, _, _ | _⟩ <;> rfl
  rw [confirmed, MoulinMajority.Sealed.OnBytes.Moves.confirmed, e]; split <;> rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
