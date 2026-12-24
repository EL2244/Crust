import MoulinMajority.Adaptive.OnBytes.Witness.Run.Defs
import MoulinMajority.Witness.OnBytes.RunBytesCore
/-! # The steps on bytes with no fall answer as the static steps on bytes -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Run
open Classical Finset Function Shared.Games Common Moulin.Proof
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {C : Finset (Party G)} {β β' H H' O O' Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

abbrev η₀ (v : Vals) : MoulinMajority.Hooks (G.static C) X := { MoulinMajority.realHooks with wideMask := fun _ => pure v }
abbrev η₁ (v : Vals) : Hooks G X := { realHooks with wideMask := fun _ => pure v }
theorem settle_wide (v : Vals) (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ s, State.settle (η₁ v) c p s = State.settle realHooks c p s := by
  induction p with
  | done b => exact fun _ => rfl
  | fail => exact fun _ => rfl
  | send m k ih => intro s; rfl
  | ask x k ih => intro s; simp only [State.settle, ih]
theorem enter_wide [Bad] (v : Vals) (e : MoulinMajority.Entry (G.static C)) (s) : Like upSaid (MoulinMajority.State.enter (η₀ v) e s) (State.enter (η₁ v) e.up s.up) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  have fin (own : MoulinMajority.OutputShares) (p) {own' p'} (h : upShares own = own') (h' : upPost (Option.map (·.up)) p = p') : Like upSaid
      (MoulinMajority.State.settle (η₀ v) s.runs.length p { s with runs := s.runs ++ [⟨j, ⟨t, past⟩, (no, own), [], none, none⟩] })
      (State.settle (η₁ v) s.up.runs.length p' { s.up with runs := s.up.runs ++ [⟨j, MoulinMajority.Transcript.up ⟨t, past⟩, (no, own'), [], none, none⟩] }) := by
    subst h
    rw [settle_wide, MoulinMajority.ByteMove.Run.OnBytes.settle_wide]
    exact up_settle' (List.length_map _).symm h' (by simp only [MoulinMajority.State.up, List.map_append]; rfl)
  cases t with
  | keygen ρ =>
    refine fin _ _ ?_ (steps_map ((up_keygenFinish _ _ _ _ _).trans ?_) fun _ => rfl)
    · exact congrArg (upShares out + ·) (up_single .wideMask v).symm
    · rw [show MoulinMajority.Entry.up _ = ⟨_, _, _, _, _, _⟩ from rfl, up_reply]; rfl
  | batch S key K =>
    refine fin _ _ ?_ (steps_map ((up_openMaskedKey _ _ _ _ _).trans ?_) fun _ => rfl)
    · rw [← up_update, ← up_share]; rfl
    · rw [show MoulinMajority.Entry.up _ = ⟨_, _, _, _, _, _⟩ from rfl, up_reply]; rfl
  | reshare S key ρ =>
    refine fin _ _ ?_ (steps_map (up_resharing _ _ _ _ _) fun _ => rfl)
    rw [← up_share]; funext x
    cases x <;> simp [upShares, Output.down, MoulinMajority.Entry.up]
variable [Bad] (hC : G.corrupt = C)
include hC
variable (v : Vals) (w : MoulinMajority.World (G.static C)) (a : MoulinMajority.PrepRun (G.static C))
theorem commit_wide (κ) : LikeOn upTold (w.commit (MoulinMajority.mode (η₀ v) fun _ _ _ => pure 0) a κ)
    (w.up.commit (mode (η₁ v) fun _ _ _ => pure 0) (upPrep a) κ.up) := by
  simp only [World.commit, MoulinMajority.World.commit, show (upPrep a).transcript = a.transcript.up from rfl, up_sid]
  cases a.transcript.sid with
  | none => exact .pure rfl
  | some I =>
    simp only [Option.map_some, Option.elim_some, up_committed, Option.isSome_map]
    refine LikeOn.fork (g := (·.up)) .rfl (.pure rfl) (LikeOn.map (g := fun v j => upShares (v j)) (fun _ => .ret _) fun v => ?_) fun w => ?_
    · simp only [MoulinMajority.World.up, List.map_append]; rfl
    refine LikeOn.map (g := (·.up)) (fun s => ?_) fun _ => rfl
    refine (congrArg (fun e => Like _ _ (State.enter (η₁ v) e s.up)) ?_).mp (enter_wide v _ s)
    have no : (w.up.committed.map (·.1)).idxOf (upSid I) = (w.committed.map (·.1)).idxOf I := by
      rw [← idxOf_up sid_up_inj I]; simp only [MoulinMajority.World.up, List.map_map]; rfl
    simp only [MoulinMajority.Entry.up, no, up_after, up_own w a hC, up_committed, up_task, up_parties, MoulinMajority.PrepResult.up, state_down_up]
    congr 1
    · simp only [MoulinMajority.World.up, ← List.map_take, List.countP_map]
      congr 1; funext ⟨⟨t, _⟩, _⟩; cases t <;> rfl
    · rw [show Output.pad = MoulinMajority.Output.pad.up from rfl, up_single, show Use.online = MoulinMajority.Use.online.up from rfl, up_padOver, state_down_up]
      cases w.committed.lookup I <;> rfl
theorem pre_wide (c) : ∀ p, LikeOn upTold (w.settle (MoulinMajority.mode (η₀ v) fun _ _ _ => pure 0) c a p)
    (w.up.settle (mode (η₁ v) fun _ _ _ => pure 0) c (upPrep a) (upPre (·.up) p))
  | .fail => .pure (by simp only [upTold, MoulinMajority.World.up, List.map_set]; rfl)
  | .ask x _ => x.elim
  | .done κ => by
    have := commit_wide hC v { w with runs := w.runs.set c { a with result := some κ } } { a with result := some κ } κ
    simp only [MoulinMajority.World.up, List.map_set] at this; exact this
  | .send m k => up_settlePre w a hC c (.send m k)
omit v w a
theorem up_heard {h : H → H'} {e : O' → O} {q : Q → Q'} {r : ∀ x, R' (q x) → R x} {f : β → β'} (a : MoulinMajority.Run (G.static C) H O Q R β) (y p) :
    (a.up h e q r f).heard y.up p.up = (a.heard y p).map (Sum.map (·.up) (·.up e q r f)) := by
  rw [MoulinMajority.Run.heard, ← up_take a hC _ (fun _ => .rfl), Run.heard, List.map_flatMap]; rfl
theorem like_early (c r p d v) (z : MoulinMajority.GameState (G.static C)) : Like (fun y => (y.1.up, upGame y.2))
    ((MoulinMajority.StepCall.reply c r p d v).answer z) (replyEarly c r.up p.up d v z.1.up z.2.up) := by
  obtain ⟨w, s⟩ := z
  simp only [MoulinMajority.StepCall.answer, replyEarly, up_prepRuns, List.getElem?_map]
  cases w.runs[c]? with
  | none => exact .pure rfl
  | some a =>
    simp only [Option.map_some]
    rw [upPrep, up_heard hC, ← upPrep]
    rcases a.heard r p with _ | x | k
    · exact .pure (by simp only [upGame, MoulinMajority.World.up, List.map_set]; rfl)
    · exact .pure (by simp only [upGame, MoulinMajority.World.up, List.map_set]; rfl)
    simp only [Option.map_some, Sum.map_inr]
    refine Like.map (g := fun y => (upTold y.1, y.2.up)) ?_ fun _ => rfl
    refine (congrArg (fun b => Like _ _ ((World.settle w.up (mode (η₁ v) fun _ _ _ => pure 0) c b (upPre (·.up) k)).run s.up)) ?_).mp (pre_wide hC v w _ c k s)
    simp only [upPrep, MoulinMajority.Run.up, MoulinMajority.Private.up, up_receives, List.length_map, Option.map_none, MoulinMajority.Transcript.up, List.map_cons]
    split_ifs <;> rfl
theorem like_late (c r p) (z : MoulinMajority.GameState (G.static C)) : Like (fun y => (y.1.up, upGame y.2))
    ((MoulinMajority.StepCall.next c r p).answer z) ((fun y => (y.1, z.1.up, y.2)) <$> replyLate c r.up p.up z.2.up) := by
  obtain ⟨w, s⟩ := z
  simp only [MoulinMajority.StepCall.answer, replyLate, up_runs, List.getElem?_map]
  cases s.runs[c]? with
  | none => exact .pure rfl
  | some a =>
    simp only [Option.map_some]
    rw [upOnline, up_heard hC, ← upOnline]
    rcases a.heard r p with _ | x | k
    · exact .pure rfl
    · exact .pure (by simp only [upGame, MoulinMajority.State.up, List.map_set]; rfl)
    refine Like.map (g := upSaid) (k' := fun y => (y.1, w.up, y.2)) (up_settle' rfl rfl ?_) fun _ => rfl
    simp only [MoulinMajority.State.up, List.map_set]; rfl
theorem like_start (j : Party G) (t : MoulinMajority.Task (G.static C)) (w : MoulinMajority.World (G.static C)) (s : MoulinMajority.State (G.static C)) (g : MoulinMajority.Oracles) {b z}
    (d : MoulinMajority.Approvals.Does g (.start j t) (w, s) (.sent b) z) :
    ((Response.sent b.up, z.1.up), z.2.up) ∈ (fixed g ((begin μ₁ j t.up w.up).run s.up)).support := by
  by_cases c : t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ (G.static C).corrupt ∧ w.runs.length < G.maxRuns ∧ (s.share t j).isSome ∧
      (t.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
  · have l : LikeOn upTold (MoulinMajority.World.settle { w with runs := w.runs ++ [⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩] } μ₀ w.runs.length
        ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩ (t.plan.party t j))
        (World.settle { w.up with runs := w.up.runs ++ [⟨j, ⟨t.up, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩] } μ₁ w.up.runs.length
        ⟨j, ⟨t.up, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩ (t.up.plan.party t.up j)) :=
      up_settlePre' _ _ hC (by simp only [MoulinMajority.World.up, List.map_append]; rfl) (List.length_map _).symm rfl ((up_party ..).trans (by rw [up_plan]))
    have e : (begin μ₁ j t.up w.up).run s.up = World.settle { w.up with runs := w.up.runs ++ [⟨j, ⟨t.up, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩] } μ₁
        w.up.runs.length ⟨j, ⟨t.up, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩ (t.up.plan.party t.up j) s.up := by
      show (if _ then _ else _ : StateT (State G) X _) s.up = _
      rw [if_pos ⟨by simpa only [up_ok] using c.1, by simpa only [up_parties, up_receivers, hC] using c.2.1, by simpa using c.2.2.1,
        by simpa only [up_share] using c.2.2.2.1⟩]
    have e' : MoulinMajority.host μ₀ (.start j t) (w, s) = (fun r => (r.1.1, r.1.2, r.2)) <$> MoulinMajority.World.settle
        { w with runs := w.runs ++ [⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩] } μ₀ w.runs.length
        ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩ (t.plan.party t j) s := by
      show _ <$> (if _ then _ else _ : StateT (MoulinMajority.State (G.static C)) X _) s = _
      rw [if_pos c]
    rw [e, (l s).fixed g]
    unfold MoulinMajority.Approvals.Does at d
    rw [e', Hop.fixed_map] at d
    obtain ⟨⟨⟨y, w'⟩, s'⟩, m, e⟩ := (PMF.mem_support_map_iff _ _ _).1 d
    cases e
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, m, rfl⟩
  · have e' : MoulinMajority.host μ₀ (.start j t) (w, s) = pure (.quiet, w, s) := by
      show _ <$> (if _ then _ else _ : StateT (MoulinMajority.State (G.static C)) X _) s = _
      rw [if_neg c]; rfl
    unfold MoulinMajority.Approvals.Does at d
    rw [e'] at d
    cases (PMF.mem_support_pure_iff _ _).1 d
end MoulinMajority.Adaptive.OnBytes.Witness.Run
