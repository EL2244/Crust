import MoulinMajority.Sealed.Adaptive.Same.Proof.Base
import MoulinMajority.Adaptive.Witness.Tie.Game
/-! # The inner steps of a party -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed
open Classical Finset Function Common Common.Threshold Common.Hop Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {C : Finset (Party G)} {V α α' β β' O O' Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

def upNeed : MoulinMajority.Sessions.Need (G.static C) → Need G
  | .ora z => .ora z | .stream t j out => .stream t.up j out | .tag t j late past e => .tag t.up j late (past.map (·.up)) e
  | .check t j late past e y => .check t.up j late (past.map (·.up)) e y
def downNeed : (x : MoulinMajority.Sessions.Need (G.static C)) → (upNeed x).Ans → x.Ans
  | .stream .., y => fun u => y u.up
  | .ora _, y | .tag .., y | .check .., y => y
def upIn : MoulinMajority.Sessions.In (G.static C) → In G | .reply r h tags => .reply r.up h tags | .stop => .stop
def upOut (y : MoulinMajority.Sessions.Out (G.static C)) : Out G := (y.1.up, y.2)
abbrev AlikeCode (f : β → β') (p : MoulinMajority.Sessions.Code (G.static C) β) (p' : Code G β') : Prop := Carries upNeed downNeed f p p'
abbrev upBoth (y : MoulinMajority.Sessions.Out (G.static C) × MoulinMajority.Sessions.Memory (G.static C)) : Out G × Memory G := (upOut y.1, upMemory y.2)
theorem up_kept (l : MoulinMajority.Sessions.Shares (G.static C)) (t i) : share (upKept l) t.up i = MoulinMajority.Sessions.share l t i :=
  up_share (C := C) ⟨[], [], l, [], [], 0⟩ t i

section
variable {h : O → O'} {e : O' → O} {q : Q → Q'} {r : ∀ x, R' (q x) → R x} {f : β → β'} (t : MoulinMajority.Task (G.static C)) (late : Bool)
  (a : MoulinMajority.Run (G.static C) O O Q R β)
theorem hear_same (y handed tags) : AlikeCode (Option.map (Sum.map (·.up) (·.up e q r f))) (MoulinMajority.Sessions.hear t late a y handed tags)
    (hear t.up late (a.up h e q r f) y.up handed tags) := by
  obtain ⟨i, d, o, log, wait, res⟩ := a
  rcases wait with _ | k
  · exact .pure rfl
  rcases log with _ | ⟨⟨s, b⟩, log⟩
  · exact .pure rfl
  refine Carries.bind (g := fun v j => id (v j)) (.each fun j => by exact .ask (MoulinMajority.Sessions.Need.check ..) fun _ => rfl) fun ok => .pure ?_
  simp only [Option.map_some, apply_ite (Sum.map _ _)]
  refine congrArg some (ite_congr rfl (fun _ => rfl) fun _ => ?_)
  have z (o o' : Option (Party G)) (e : o = o') {A B} {u : A} {v} {u' : B} {v'} (F : A → B) (e₁ : F u = u') (e₂ : ∀ j, F (v j) = v' j) :
      F (o'.elim u v) = o.elim u' v' := by subst e e₁; cases o; exacts [rfl, e₂ _]
  exact z _ _ rfl _ rfl fun _ => rfl
theorem send_same (he : ∀ o, e (h o) = o) (p) : AlikeCode (fun y => (upOut y.1, y.2.up h e q r f)) (MoulinMajority.Sessions.send t late a p)
    (send t.up late (a.up h e q r f) (p.up e q r f)) := by
  cases p with
  | send s k =>
    have b : (s.up e).body (a.up h e q r f).own = (s.body a.own).up := congrArg (fun o => (s.body o).up) (he _)
    simp only [MoulinMajority.Sessions.send, MoulinMajority.PartySteps.up, send]
    rw [b]
    exact Carries.fork (g := fun v j => id (v j)) .rfl (.each fun j => by
      exact Carries.ask (q := upNeed) (r := downNeed) (u := id) (MoulinMajority.Sessions.Need.tag t j late a.transcript.past ((s.body a.own).entry j)) fun _ => rfl) (.pure rfl) fun _ => .pure rfl
  | _ => exact .pure rfl
end
theorem carries_refl (p : Prog Q R α) : Carries id (fun _ y => y) id p p := by
  induction p with
  | ret a => exact .pure rfl
  | draw d k ih => exact ⟨congrArg (Prog.draw d) (funext fun b => (ih b).1)⟩
  | ask x k ih => exact ⟨congrArg (Prog.ask x) (funext fun b => (ih b).1)⟩
theorem answered_same (x : MoulinMajority.Ask) : Carries id (fun _ y => y) (upAns x) (MoulinMajority.Sessions.answered x) (answered x.up) := by
  cases x <;> exact carries_refl _
theorem asked_same {f : β → β'} (p : MoulinMajority.PostCommit (G.static C) β) :
    Carries id (fun _ y => y) (upPost f) (MoulinMajority.Sessions.asked p) (Sessions.asked (upPost f p)) := by
  induction p with
  | ask x k ih => exact (answered_same x).bind fun y => by simpa only [ans_down_up] using ih y
  | _ => exact .pure rfl
theorem proceed_same (t : MoulinMajority.Task (G.static C)) (a p) {a' p'} (ha : upPhase a = a') (hp : upPost (Option.map (·.up)) p = p') :
    AlikeCode (fun y => (upOut y.1, upPhase y.2)) (MoulinMajority.Sessions.proceed t a p) (proceed t.up a' p') := by
  subst ha hp
  exact ((asked_same p).via (h' := fun z => call (Need.ora z)) fun z => .ask (MoulinMajority.Sessions.Need.ora z) fun _ => rfl).bind fun y =>
    send_same t true a shares_down_up y
theorem up_phases (m : MoulinMajority.Sessions.Memory (G.static C)) (k o) :
    (fun n => (update m.phases k o n).map upPhase) = update (upMemory m).phases k (o.map upPhase) := by
  funext n; by_cases c : n = k
  · subst c; simp
  · simp [update_of_ne c, upMemory]
variable (i : Party G) (l : MoulinMajority.Sessions.Shares (G.static C)) (c : Coins G) (m : MoulinMajority.Sessions.Memory (G.static C))
theorem idle_same : AlikeCode upBoth (MoulinMajority.Sessions.idle m) (idle (upMemory m)) := .pure rfl
theorem begin_same (t) : AlikeCode upBoth (MoulinMajority.Sessions.begin t i l m) (Sessions.begin t.up i (upKept l) (upMemory m)) := by
  unfold MoulinMajority.Sessions.begin Sessions.begin
  refine .ite ?_ (fun _ => ?_) fun _ => idle_same m
  · rw [up_ok, up_parties, up_kept]
    exact and_congr (by simp [upMemory]) (and_congr .rfl (and_congr (by cases t <;> rfl) .rfl))
  have s (j out) : AlikeCode (fun (y : MoulinMajority.PairStreams) (u : Use) => y u.down) (call (MoulinMajority.Sessions.Need.stream t j out)) (call (Need.stream t.up j out)) :=
    .ask (MoulinMajority.Sessions.Need.stream t j out) fun y => funext fun u => congrArg y (use_up_down u)
  refine Carries.bind (g := fun v j => upPair (v j)) (.each fun j => (s j true).bind fun _ => (s j false).bind fun _ => by exact .pure rfl) fun keys => ?_
  have := send_same (h := (·.up)) (e := PartyState.down C) (q := id) (R' := fun _ : Empty => Unit) (r := fun _ => id) (f := MoulinMajority.PrepResult.up) t false
    (⟨i, ⟨t, [{}]⟩, ⟨keys, 0, 0⟩, [], none, none⟩ : MoulinMajority.Sessions.Batch (G.static C)) state_down_up
    (match t.plan.party t i with | .send _ k => k {} 0 | p => p)
  rw [up_plan, ← up_party]
  refine Carries.bind (g := fun y => (upOut y.1, upBatch y.2)) (Eq.mp ?_ this) fun _ => .pure rfl
  congr 2
theorem commit_same (a κ) : AlikeCode upBoth (MoulinMajority.Sessions.commit i l m a κ) (commit i (upKept l) (upMemory m) (upBatch a) κ.up) := by
  have d : (upBatch a).transcript.afterCommit = a.transcript.afterCommit.up := up_after _
  unfold MoulinMajority.Sessions.commit commit
  simp only [d]
  generalize a.transcript.afterCommit = d
  obtain ⟨t, past⟩ := d
  cases t with
  | batch S key K =>
    refine (proceed_same _ _ _ ?_ (steps_map ((up_openMaskedKey _ _ _ _ _).trans ?_) fun _ => rfl)).bind fun y => .pure ?_
    · simp only [upPhase, MoulinMajority.Run.up, List.map_nil, Option.map_none]
      congr 1
      rw [show Output.key = MoulinMajority.Output.key.up from rfl, ← up_kept, ← up_update]
      congr 1
      rw [show Output.pad = MoulinMajority.Output.pad.up from rfl, up_single, show Use.online = MoulinMajority.Use.online.up from rfl, up_padOver]
      simp only [upBatch, MoulinMajority.Run.up, MoulinMajority.PrepResult.up, state_down_up, up_task, up_parties]; rfl
    · rw [up_reply]; rfl
    · simp only [upBoth, upMemory, up_phases]; rfl
  | _ => exact idle_same m
theorem before_same (a y handed tags) : AlikeCode upBoth (MoulinMajority.Sessions.replyBefore i l c m a y handed tags)
    (replyBefore i (upKept l) c (upMemory m) (upBatch a) y.up handed tags) := by
  unfold MoulinMajority.Sessions.replyBefore replyBefore
  refine (hear_same a.transcript.task false a y handed tags).bind fun o => ?_
  rcases o with _ | o | p
  · exact idle_same m
  · exact .pure rfl
  have n : (upBatch a).transcript.past.length = a.transcript.past.length := List.length_map _
  have t : (upBatch a).transcript.task = a.transcript.task.up := rfl
  simp only [Option.map_some, Sum.map_inr, n, t, up_receives, up_rounders, up_attempts]
  cases p with
  | done κ => exact commit_same i l m _ κ
  | _ => exact (send_same _ false _ state_down_up _).map fun _ => rfl
theorem after_same (t k a y handed tags) : AlikeCode upBoth (MoulinMajority.Sessions.replyAfter t m k a y handed tags)
    (replyAfter t.up (upMemory m) k (upPhase a) y.up handed tags) := by
  unfold MoulinMajority.Sessions.replyAfter replyAfter
  refine (hear_same t true a y handed tags).bind fun o => ?_
  rcases o with _ | o | p
  · exact idle_same m
  · exact .pure (by simp only [upBoth, upMemory, up_phases]; rfl)
  · exact (proceed_same t _ p rfl rfl).bind fun _ => .pure (by simp only [upBoth, upMemory, up_phases]; rfl)
theorem stop_same (a) : AlikeCode upBoth (MoulinMajority.Sessions.stop m a) (stop (upMemory m) (upBatch a)) := by
  refine .pure (Prod.ext (Prod.ext ?_ rfl) rfl)
  simp only [upOut, apply_ite MoulinMajority.Response.up]
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  simp only [upBatch, MoulinMajority.Run.up, Option.isSome_map, up_task, up_attempts, List.head?_map]
  rcases a.log.head? with _ | ⟨⟨_, _, _, _, x⟩, _⟩
  · simp
  · cases x <;> simp [MoulinMajority.Outgoing.up, MoulinMajority.Step.up]
theorem holding_up_inj {a b : Holding (oldTypes C V)} : upHolding a = upHolding b ↔ a = b :=
  ⟨fun h => by obtain ⟨_, _, _, _⟩ := a; obtain ⟨_, _, _, _⟩ := b; cases h; rfl, congrArg _⟩
variable {level : List MoulinMajority.KeyInfo → ℕ → ℕ} {level' : List KeyInfo → ℕ → ℕ} (hl : ∀ l, level' (l.map (·.up)) = level l)
include hl
theorem up_holding (l : List MoulinMajority.KeyInfo) (key : MoulinMajority.KeyInfo) :
    holding G V level' (l.map (·.up)) key.up = upHolding (MoulinMajority.Sessions.holding (G.static C) V level l key) := by
  simp only [holding, MoulinMajority.Sessions.holding, upHolding, upCommittee, hl, List.mem_map, exists_exists_and_eq_and]; rfl
theorem sign_same (t k a) (r : Request (oldTypes C V)) (ts) : AlikeCode upBoth (MoulinMajority.Sessions.sign t level i l m k a r ts)
    (sign t.up level' i (upKept l) (upMemory m) k (upPhase a) (upRequest r) ts) := by
  obtain ⟨j, ⟨u, past⟩, own, log, wait, res⟩ := a
  cases u with
  | batch S key K =>
    rcases res with _ | _ | pool
    iterate 2 exact idle_same m
    refine Carries.ite ?_ (fun _ => ?_) fun _ => idle_same m
    · have : (upKept l).map (·.2.1) = (l.map (·.2.1)).map (·.up) := by simp only [upKept, List.map_map]; rfl
      rw [this, up_holding hl]
      exact and_congr (by simp [upMemory]) (and_congr holding_up_inj.symm .rfl)
    refine (proceed_same _ _ _ rfl (steps_map (up_signing ..) fun _ => rfl)).bind fun y => .pure ?_
    simp only [upBoth, upMemory]
    refine congrArg (fun u => (_, Memory.mk _ u)) ?_
    funext n; by_cases c : n = k
    · subst c; simp
    · simp only [update_of_ne c]; exact congrFun (up_phases m 0 _) n
  | _ => exact idle_same m
theorem step_same (k) (x : Command (oldTypes C V) ⊕ MoulinMajority.Sessions.In (G.static C)) :
    AlikeCode upBoth (MoulinMajority.Sessions.step level i l c m k x) (step level' i (upKept l) c (upMemory m) k (x.map upCommand upIn)) := by
  have open' (k) (a : MoulinMajority.Sessions.Batch (G.static C)) (r : Request (oldTypes C V)) (ts) : AlikeCode upBoth
      ((m.phases 0).elim (MoulinMajority.Sessions.idle m) fun b => MoulinMajority.Sessions.sign a.transcript.task level i l m k b r ts)
      (((m.phases 0).map upPhase).elim (idle (upMemory m)) fun b => sign (upBatch a).transcript.task level' i (upKept l) (upMemory m) k b (upRequest r) ts) := by
    cases m.phases 0 with
    | some b => exact sign_same i l m hl _ k b r ts
    | none => exact idle_same m
  obtain ⟨b, ph⟩ := m
  rcases x with (_ | _ | ⟨_, _, _, t | ts⟩ | _ | (t | _)) | (⟨y, handed, tags⟩ | _) <;> rcases k with _ | k <;> rcases b with _ | a
  all_goals first
    | exact idle_same _ | exact begin_same i l _ _ | exact stop_same _ _ | exact open' _ _ ⟨_, _, _, .attempts _⟩ _
    | refine Carries.ite .rfl (fun _ => idle_same _) fun _ => ?_
  all_goals
    rw [show (upMemory ⟨some a, ph⟩).phases = fun k => (ph k).map upPhase from rfl]
    dsimp only
    generalize ph _ = o
    cases o
    exacts [.ite .rfl (fun _ => before_same ..) fun _ => idle_same _, after_same ..]
end MoulinMajority.Adaptive.Sealed
