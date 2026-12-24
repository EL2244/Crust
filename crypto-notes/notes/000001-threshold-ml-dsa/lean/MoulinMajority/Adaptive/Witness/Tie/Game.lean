import Common.Tools.Mean
import MoulinMajority.Adaptive.Witness.Tie.After
import MoulinMajority.Adaptive.Witness.Tie.Packed
/-! # The copy answers each move as the static game does -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Common Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {C : Finset (Party G)} {α α' β β' : Type}

theorem lookup_up {κ κ' : Type} [BEq κ] [LawfulBEq κ] [BEq κ'] [LawfulBEq κ'] {f : κ → κ'} (hf : ∀ {a b}, f a = f b ↔ a = b) (g : β → β') (a : κ) :
    ∀ l : List (κ × β), (l.map fun y => (f y.1, g y.2)).lookup (f a) = (l.lookup a).map g
  | [] => rfl
  | (b, v) :: l => by
    by_cases h : a = b
    · subst h; simp
    · have h' : (f a == f b) = false := by simpa [hf] using h
      have h'' : (a == b) = false := by simpa using h
      simp only [List.map_cons, List.lookup_cons, h', h'', lookup_up hf g a l]
theorem idxOf_up {κ κ' : Type} [BEq κ] [LawfulBEq κ] [BEq κ'] [LawfulBEq κ'] {f : κ → κ'} (hf : ∀ {a b}, f a = f b ↔ a = b) (a : κ) :
    ∀ l : List κ, (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | b :: l => by
    have : (f b == f a) = (b == a) := by rw [Bool.eq_iff_iff]; simp [hf]
    simp only [List.map_cons, List.idxOf_cons, this, idxOf_up hf a l]
theorem like_unif [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) : Like e (sample (unif α)) (sample (unif β)) :=
  unif_map_equiv e ▸ .draw e _ fun b => .ret b
variable (w : MoulinMajority.World (G.static C)) (a : MoulinMajority.PrepRun (G.static C))
theorem up_tables (I) : w.up.tables.lookup (upSid I) = (w.tables.lookup I).map upTable := lookup_up sid_up_inj _ I _
theorem up_committed (I) : w.up.committed.lookup (upSid I) = (w.committed.lookup I).map fun v j => upShares (v j) :=
  lookup_up sid_up_inj (fun (v : Party G → MoulinMajority.OutputShares) j => upShares (v j)) I _
theorem up_peerRun (d : MoulinMajority.Transcript (G.static C)) (j) : w.up.peerRun d.up j = (w.peerRun d j).map upPrep := by
  have inj : Injective (upSid (C := C)) := fun _ _ => sid_up_inj.1
  simp only [World.peerRun, MoulinMajority.World.peerRun, up_prepRuns, List.find?_map, comp_def, upPrep, MoulinMajority.Run.up, up_sid, Option.isSome_map,
    (Option.map_injective inj).eq_iff]
theorem up_differ (j) : w.up.KeysDiffer (upPrep a) j ↔ w.KeysDiffer a j := by
  simp only [World.KeysDiffer, MoulinMajority.World.KeysDiffer, show (upPrep a).transcript = a.transcript.up from rfl, up_peerRun]
  simp [upPrep, MoulinMajority.Run.up, MoulinMajority.Private.up]
/-- Code on the state after the commit point. -/
def LikeOn (f : β → β') (p : StateT (MoulinMajority.State (G.static C)) X β) (p' : StateT (State G) X β') : Prop :=
  ∀ s, Like (fun y => (f y.1, y.2.up)) (p s) (p' s.up)
namespace LikeOn
variable {f : β → β'} {g : α → α'}
theorem pure {a b} (h : f a = b) : LikeOn (C := C) f (Pure.pure a) (Pure.pure b) := fun _ => .pure (by rw [h])
theorem bind {p p'} {k : α → StateT _ X β} {k' : α' → StateT _ X β'} (hp : LikeOn (C := C) g p p') (hk : ∀ a, LikeOn f (k a) (k' (g a))) :
    LikeOn f (p >>= k) (p' >>= k') := fun s => (hp s).bind fun y => hk y.1 y.2
theorem map {p p'} {k : α → β} {k' : α' → β'} (hp : LikeOn (C := C) g p p') (hk : ∀ a, f (k a) = k' (g a)) : LikeOn f (k <$> p) (k' <$> p') :=
  fun s => (hp s).bind fun y => .pure (by rw [hk])
theorem ite {c c' : Prop} [Decidable c] [Decidable c'] {p p' q q'} (h : c ↔ c') (hp : LikeOn (C := C) f p p') (hq : LikeOn f q q') :
    LikeOn f (if c then p else q) (if c' then p' else q') := by
  by_cases e : c
  · rwa [if_pos e, if_pos (h.1 e)]
  · rwa [if_neg e, if_neg fun x => e (h.2 x)]
theorem fork {c c' : Prop} [Decidable c] [Decidable c'] {p p' q q'} {k : α → StateT _ X β} {k' : α' → StateT _ X β'} (h : c ↔ c')
    (hp : LikeOn (C := C) g p p') (hq : LikeOn g q q') (hk : ∀ a, LikeOn f (k a) (k' (g a))) :
    LikeOn f (if c then p >>= k else q >>= k) (if c' then p' >>= k' else q' >>= k') := ite h (hp.bind hk) (hq.bind hk)
end LikeOn
/-- The surroundings of the steps in the static game and in the copy. -/
abbrev μ₀ : MoulinMajority.Mode (G.static C) (StateT (MoulinMajority.State (G.static C)) X) := MoulinMajority.mode MoulinMajority.realHooks fun _ _ _ => pure 0
abbrev upTold (y : MoulinMajority.Response (G.static C) × MoulinMajority.World (G.static C)) : Response G × World G := (y.1.up, y.2.up)
variable [Bad] (hC : G.corrupt = C)
abbrev μ₁ : Mode G (StateT (State G) X) := mode realHooks fun _ _ _ => pure 0
theorem up_table (w') : LikeOn upTable (μ₀.table w) ((μ₁ (G := G)).table w') := fun s => by
  show Like _ (_ <$> sample _) (_ <$> sample _)
  exact Like.map (g := upTable) (@like_unif _ _ (_) (_) (_) (_) ⟨upTable, downTable C, table_down_up, table_up_down⟩) fun _ => rfl
theorem up_first (κ w' a' κ') : LikeOn (fun v j => upShares (v j)) (μ₀.firstCommit w a κ) ((μ₁ (G := G)).firstCommit w' a' κ') :=
  fun _ => .ret _
theorem up_dither (w') : LikeOn id (μ₀.dither w a) ((μ₁ (G := G)).dither w' (upPrep a)) := fun s => by
  show Like _ (_ <$> sample _) (_ <$> sample (each 64 fun _ => dither a.transcript.task.up.roundingRow))
  rw [up_roundingRow]
  exact (Like.refl _).map fun _ => rfl
include hC
theorem up_own : w.up.own (upPrep a) = (w.own a).up := by
  simp only [World.own, MoulinMajority.World.own, show (upPrep a).transcript = a.transcript.up from rfl, up_sid, Option.bind_map, comp_def, up_tables, hC,
    MoulinMajority.PartyState.up]
  congr 1; funext j
  simp only [upPrep, MoulinMajority.Run.up, MoulinMajority.Private.up]
  cases a.own.1.named j
  · simp only [Option.map_none, Option.getD_none]
    split_ifs
    · rfl
    rcases a.transcript.sid with _ | I
    · rfl
    simp only [Option.bind_some]
    cases w.tables.lookup I <;> rfl
  · rfl
theorem up_commit (κ) : LikeOn upTold (w.commit μ₀ a κ) (w.up.commit μ₁ (upPrep a) κ.up) := by
  simp only [World.commit, MoulinMajority.World.commit, show (upPrep a).transcript = a.transcript.up from rfl, up_sid]
  cases a.transcript.sid with
  | none => exact .pure rfl
  | some I =>
    simp only [Option.map_some, Option.elim_some, up_committed, Option.isSome_map]
    refine LikeOn.fork (g := (·.up)) .rfl (.pure rfl) (LikeOn.map (up_first w a κ _ _ _) fun v => ?_) fun w => ?_
    · simp only [MoulinMajority.World.up, List.map_append]; rfl
    refine LikeOn.map (g := (·.up)) (fun s => ?_) fun _ => rfl
    refine (congrArg (fun e => Like _ _ (State.enter realHooks e s.up)) ?_).mp (up_enter hC _ s)
    have no : (w.up.committed.map (·.1)).idxOf (upSid I) = (w.committed.map (·.1)).idxOf I := by
      rw [← idxOf_up sid_up_inj I]; simp only [MoulinMajority.World.up, List.map_map]; rfl
    simp only [MoulinMajority.Entry.up, no, up_after, up_own w a hC, up_committed, up_task, up_parties, MoulinMajority.PrepResult.up, state_down_up]
    congr 1
    · simp only [MoulinMajority.World.up, ← List.map_take, List.countP_map]
      congr 1; funext ⟨⟨t, _⟩, _⟩; cases t <;> rfl
    · rw [show Output.pad = MoulinMajority.Output.pad.up from rfl, up_single, show Use.online = MoulinMajority.Use.online.up from rfl, up_padOver, state_down_up]
      cases w.committed.lookup I <;> rfl
theorem up_settlePre (c) : ∀ p, LikeOn upTold (w.settle μ₀ c a p) (w.up.settle μ₁ c (upPrep a) (upPre (·.up) p))
  | .fail => .pure (by simp only [upTold, MoulinMajority.World.up, List.map_set]; rfl)
  | .ask x _ => x.elim
  | .done κ => by
    have := up_commit { w with runs := w.runs.set c { a with result := some κ } } { a with result := some κ } hC κ
    simp only [MoulinMajority.World.up, List.map_set] at this; exact this
  | .send m k => .pure (by
      have o := up_own { w with runs := w.runs.set c a } a hC
      simp only [MoulinMajority.World.up, List.map_set] at o
      simp only [MoulinMajority.World.up, o]
      rw [show (m.up (PartyState.down C)).body _ = (m.body (PartyState.down C _)).up from rfl, state_down_up, upPrep, up_send]
      simp only [upTold, MoulinMajority.World.up, List.map_set]; rfl)
theorem up_settlePre' {w' c c' a' p p'} (hw : w.up = w') (hc : c = c') (ha : upPrep a = a') (hp : upPre (·.up) p = p') :
    LikeOn upTold (w.settle μ₀ c a p) (World.settle w' μ₁ c' a' p') := hw ▸ hc ▸ ha ▸ hp ▸ up_settlePre w a hC c p
theorem up_answer : ∀ x, LikeOn (fun y => (upReply x y.1, y.2.up)) (MoulinMajority.answer MoulinMajority.Task.plan μ₀ x w) (answer Task.plan μ₁ x.up w.up)
  | .online x => LikeOn.map (g := upReply (.online x)) (fun s => up_online hC s x) fun _ => rfl
  | .look => .pure (by simp only [upReply, up_prepRuns, up_prepTags, List.length_map]; rfl)
  | .start j t => by
    simp only [MoulinMajority.answer, MoulinMajority.Move.up, answer]
    refine LikeOn.bind (g := id) (fun s => .pure (by rw [up_share]; rfl)) fun b => LikeOn.ite ?_ ?_ (.pure rfl)
    · simp only [up_ok, up_parties, up_receivers, hC, up_prepRuns, List.length_map, up_leader hC, List.countP_map, comp_def, upPrep, MoulinMajority.Run.up,
        up_task, up_cap, id]
    · exact up_settlePre' _ _ hC (by simp only [MoulinMajority.World.up, List.map_append]; rfl) (List.length_map _).symm rfl
        ((up_party ..).trans (by rw [up_plan]))
  | .abort c => by
    simp only [MoulinMajority.answer, MoulinMajority.Move.up, answer, up_prepRuns, List.getElem?_map]
    cases w.runs[c]? with
    | none => exact .pure rfl
    | some a =>
      refine .pure (Prod.ext ?_ (by simp only [MoulinMajority.World.up, List.map_set]; rfl))
      simp only [upReply, apply_ite MoulinMajority.Response.up, up_own w a hC]
      refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      simp only [upPrep, MoulinMajority.Run.up, Option.isSome_map, up_task, up_attempts, up_past, ne_eq, List.map_eq_nil_iff, List.head?_map]
      rcases a.log.head? with _ | ⟨⟨_, _, _, _, x⟩, _⟩
      · simp
      · cases x <;> simp [MoulinMajority.Outgoing.up, MoulinMajority.Step.up]
  | .reply c r p => by
    simp only [MoulinMajority.answer, MoulinMajority.Move.up, answer, up_prepRuns, List.getElem?_map]
    cases w.runs[c]? with
    | none => exact .pure rfl
    | some a =>
      have n : (upPrep a).transcript.past.length = a.transcript.past.length := List.length_map _
      simp only [Option.map_some, up_prepTags, n, up_differ, List.length_map]
      rw [upPrep, up_take a hC w.tags (x := fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) fun _ => .rfl, ← upPrep]
      cases a.take w.tags _ r p with
      | none => exact .pure rfl
      | some y =>
        simp only [Option.map_some]
        by_cases h : a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)
        · rw [if_pos h, if_pos (show a.transcript.past.length = 0 ∧
            ¬ (r.up.nonces (upPrep a).party = .inl c ∧ ∀ j i, r.up.nonces j = .inl i → i < w.runs.length) from h)]
          exact .pure (by simp only [MoulinMajority.World.up, List.map_set]; rfl)
        rw [if_neg h, if_neg (show ¬ (a.transcript.past.length = 0 ∧
          ¬ (r.up.nonces (upPrep a).party = .inl c ∧ ∀ j i, r.up.nonces j = .inl i → i < w.runs.length)) from h)]
        rcases y with x | k
        · exact .pure (by simp only [MoulinMajority.World.up, List.map_set]; rfl)
        simp only [Sum.map_inr]
        rw [show Transcript.sid ⟨(upPrep a).transcript.task, r.up :: (upPrep a).transcript.past⟩ = _ from
          up_sid ⟨a.transcript.task, r :: a.transcript.past⟩]
        cases e : MoulinMajority.Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ with
        | none => simp [MoulinMajority.Transcript.sid] at e
        | some I =>
          simp only [Option.map_some, up_tables, Option.isSome_map]
          refine LikeOn.fork (g := (·.up)) .rfl (.pure rfl) (LikeOn.map (up_table w _) fun T => rfl) fun w => ?_
          refine LikeOn.fork (g := id) ?_ (up_dither w _ _) (.pure rfl) fun v => up_settlePre' _ _ hC rfl rfl ?_ rfl
          · simp only [upPrep, MoulinMajority.Run.up, up_task, up_rounders, up_attempts]
          · simp only [upPrep, MoulinMajority.Run.up, MoulinMajority.Private.up, up_task, up_receivers, up_receives, hC, id, Option.map_none]
            congr 3
            split_ifs
            · funext j; rw [apply_ite (Option.map upPair)]; cases a.transcript.task <;> rfl
            · rfl
theorem like_host (x : MoulinMajority.Move (G.static C)) (z : MoulinMajority.GameState (G.static C)) :
    Like (fun r => (upReply x r.1, upGame r.2)) (MoulinMajority.host μ₀ x z) (host μ₁ x.up (upGame z)) := (up_answer z.1 hC x z.2).map fun _ => rfl
theorem up_wins (onMu : Bool) (s : MoulinMajority.State (G.static C)) : ∀ o : MoulinMajority.Win, adversaryWins onMu o.up s.up = MoulinMajority.adversaryWins onMu o s
  | .forged no m σ => by
    have e (d : MoulinMajority.Transcript (G.static C)) : s.up.Signed d.up ↔ s.Signed d := by
      simp only [State.Signed, MoulinMajority.State.Signed, up_task, up_parties, hC, up_tags, List.mem_map, exists_exists_and_eq_and, upTag, transcript_up_inj]
    simp only [adversaryWins, MoulinMajority.adversaryWins, MoulinMajority.Win.up, up_stored, List.getElem?_map, up_sessions, List.forall_mem_map, e]
    cases s.stored[no]? <;> rfl
  | .key no k => by
    simp only [adversaryWins, MoulinMajority.adversaryWins, MoulinMajority.Win.up, up_stored, List.getElem?_map]
    cases s.stored[no]? <;> rfl
  | .shareModP no x | .shareModQ no x => by
    simp only [adversaryWins, MoulinMajority.adversaryWins, MoulinMajority.Win.up, up_stored, List.getElem?_map]
    cases s.stored[no]? <;> simp only [Option.map_none, Option.map_some, Option.mem_def, reduceCtorEq, false_and, exists_false, Option.some.injEq,
      exists_eq_left'] <;> rfl
end MoulinMajority.Adaptive
namespace MoulinMajority.Adaptive
open Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {C : Finset (Party G)}
theorem tie_host (g : (z : Ora) → z.Ans) (x : MoulinMajority.Move (G.static C)) (z : MoulinMajority.GameState (G.static C)) : letI := Bad.of C
    fixed g (host (mode realHooks fun _ _ _ => pure 0) x.up (upGame z)) =
      (fixed g (MoulinMajority.host (MoulinMajority.mode MoulinMajority.realHooks fun _ _ _ => pure 0) x z)).map fun r => (upReply x r.1, upGame r.2) :=
  (@like_host G C (Bad.of C) (corrupt_copy C) x z).fixed g
theorem tie_wins (onMu : Bool) (o : MoulinMajority.Win) (s : MoulinMajority.State (G.static C)) : letI := Bad.of C
    adversaryWins onMu o.up s.up = MoulinMajority.adversaryWins onMu o s := @up_wins G C (Bad.of C) (corrupt_copy C) onMu s o
theorem tie_ok : @Setup.Ok (Bad.of C) G ↔ (G.static C).Ok := by
  unfold Setup.Ok; rw [corrupt_copy]; rfl
end MoulinMajority.Adaptive
