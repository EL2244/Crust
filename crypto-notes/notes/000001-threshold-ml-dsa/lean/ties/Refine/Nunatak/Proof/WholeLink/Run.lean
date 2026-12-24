import Refine.Nunatak.Proof.WholeLink.Calls
/-! # The moves and the whole run -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Plan Request Sid B32 PairKey hiddenKey RState RandState Seed RAsk Bad Hook engine)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Sim LinkAsk Holder holder away leaves_bind leaves_true leaves_map leaves_mono)
open nunatak (Abort)
open Refine.Nunatak.Code (Rel Match under relayStep)
namespace Play
variable {Y : Play} {α β : Type} {n d k : ℕ} {B : Books} {u : Engines} {D : Drawn} {l : Bytes → Bytes} {S : Holder} {key : Key}
def Met (Y : Play) (n d : ℕ) (a : ((α × Books) × Engines) × Holder) (b : ((α × Books) × Engines) × Drawn) : Prop :=
  ∃ l, a.1 = ((b.1.1.1, relink b.1.1.2 l), b.1.2) ∧ Y.Good 0 n d b.1.1.2 b.1.2 b.2 l a.2
abbrev Paced (Y : Play) (n d : ℕ) (p : world.Prog (((α × Books) × Engines) × Holder)) (q : world.Prog (((α × Books) × Engines) × Drawn)) :=
  Pace (Y.Met n d) (Dead n d) (fun b => Off b.1.2) p q
theorem pace_play {x : Act α} {G} (h : Y.Duo 0 0 k (fun _ => True) x G) (p len) {f : Option (Except (Option Abort) α) × Books → β × Books}
    (hf : ∀ r l, f (r.1, relink r.2 l) = ((f r).1, relink r.2 l) ∧ (f r).2 = r.2) (i : Y.Good 0 n d B u D l S) :
    Y.Paced n (d + k) (Y.right (lifted (f <$> play Y.c key p len (relink B l) x)) u S) (Y.left (f <$> play Y.c key p len B x) u D) := by
  unfold play
  split
  · rw [Functor.map_map, Functor.map_map, lifted, via_map, right_map, left_map, ← bind_pure_comp, ← bind_pure_comp]
    refine (h n d B u D l S i trivial).bind (fun a b ⟨l', e, o⟩ => .ret ⟨l', ?_, ?_⟩) (fun _ x => x) fun _ x => x
    · rw [e]; exact congrArg (·, b.1.2) ((hf (some b.1.1.1, b.1.1.2) l').1.trans (by rw [(hf _ l').2]))
    · dsimp only; rw [(hf (some b.1.1.1, b.1.1.2) l').2]
      revert o; cases b.1.1.1
      exacts [id, (·.1)]
  · exact .ret ⟨l, congrArg (·, u) ((hf (none, B) l).1.trans (by rw [(hf _ l).2])), by
      dsimp only; rw [(hf (none, B) l).2]; exact i.more le_rfl (by omega)⟩
theorem pace_spare {q q' : Above (α × Books)} (h : Y.Paced n d (Y.right (lifted q') u S) (Y.left q u D)) :
    Y.Paced n d (Y.right (lifted (q' >>= spare (relink B l))) u S) (Y.left (q >>= spare B) u D) := by
  rw [lifted, via_bind, right_bind, left_bind]
  refine h.bind (fun a b ⟨l', e, o⟩ => ?_) (fun a o => Y.dead_right _ o.1 o.2.1 o.2.2) fun b o => Y.off_left _ o _
  rw [e]
  unfold spare
  by_cases w : b.1.1.2.runs = B.runs
  · rw [if_pos w, if_pos (show (relink b.1.1.2 l').runs = (relink B l).runs from w)]
    exact .draw _ fun _ => .ret ⟨l', rfl, o⟩
  · rw [if_neg w, if_neg (show ¬ (relink b.1.1.2 l').runs = (relink B l).runs from w)]
    exact .ret ⟨l', rfl, o⟩
theorem pace_call (x : Asking) (v : Level x) (s : shows Y.c x u = none) (i : Y.Good 0 n d B u D l S) :
    Y.Paced n d (Y.right (lifted ((·, relink B l) <$> call (R := Answering) x)) u S) (Y.left ((·, B) <$> call (R := Answering) x) u D) := by
  rw [lifted, via_map, right_map, left_map, Y.left_call s, ← lifted, Y.right_call s, Functor.map_map, Functor.map_map,
    ← bind_pure_comp, ← bind_pure_comp]
  exact Pace.both (same x v u) fun a g => .ret ⟨l, rfl, i.grow g.1 (g.2 ▸ i.runs)⟩
/-- The model's parties as the engine passes signing's asks on. -/
def guard (Y : Play) : Host
  | .inl y, _ => y.elim
  | .inr x, st => match x with
    | .batch .. | .nonce .. | .prepare .. => pure (none, st)
    | x => model Y.c Y.K (.inr x) st
theorem parties_sign (x u) : Y.parties (.inr (.pass (.sign x) rfl)) u =
    (fun r => (r.1, withProto u r.2)) <$> Y.guard (.inr x) u.1.2.proto := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  cases x <;> first
    | rfl
    | simp only [parties, Board.host, Board.atop, Nunatak.Engine.Wire.host, engine, Nunatak.Engine.Wire.hook, via_closed,
        Functor.map_map, guard]; rfl
theorem left_signing (q : Below α) (u D) : Y.left (signing q) u D =
    (fun r => ((r.1, withProto u r.2), D)) <$> q.serve Y.guard u.1.2.proto := by
  induction q generalizing u with
  | ret => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b u)
  | ask x k ih =>
    rcases x with y | x
    · exact y.elim
    show Y.left (call (.inr (.pass (.sign x) rfl)) >>= fun a => signing (k a)) u D = _ <$> (Y.guard (.inr x) _ >>= _)
    rw [left_bind, Y.left_call rfl, parties_sign, Functor.map_map, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih _ _)
theorem right_asking (q : Prog Code.Asks Code.Replies α) {u : Engines} (o : ¬ Off u) (S) : Y.right (q.via asking) u S =
    (fun r => ((r.1.1, withProto u r.1.2), r.2)) <$> under Y.mac Y.guard q u.1.2.proto S := by
  induction q generalizing u S with
  | ret => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b o S)
  | ask x k ih =>
    rw [show Prog.ask x k = call x >>= k from rfl, via_bind, right_bind, Code.under_bind, _root_.map_bind]
    rcases x with (y | x) | y
    · exact y.elim
    · have a : Y.right ((call (R := Code.Replies) (.inl (.inr x))).via asking) u S = _ :=
        Y.right_call (x := .inr (.pass (.sign x) rfl)) rfl S
      have b : under Y.mac Y.guard (call (R := Code.Replies) (.inl (.inr x))) u.1.2.proto S = (·, S) <$> Y.guard (.inr x) u.1.2.proto := by
        unfold Code.under; rw [serve_call]; exact Code.serve_closed ..
      rw [a, b, parties_sign, Functor.map_map, bind_map_left, bind_map_left]
      exact congrArg _ (funext fun r => ih _ (u := withProto u r.2) o S)
    · have a : Y.right ((call (R := Code.Replies) (.inr y)).via asking) u S = (fun r => ((r.1, u), r.2)) <$> holder Y.mac y S := by
        unfold right
        rw [via_call, asking, serve_call, keeping, if_neg (show ¬ (Bad u.1.1 ∨ u.2) from o), serve_map, serve_call]
      have b : under Y.mac Y.guard (call (R := Code.Replies) (.inr y)) u.1.2.proto S =
          (fun r => ((r.1, u.1.2.proto), r.2)) <$> holder Y.mac y S := by
        unfold Code.under; rw [serve_call, Code.passing, serve_map, serve_call]
      rw [a, b, bind_map_left, bind_map_left]
      exact congrArg _ (funext fun r => ih _ o _)
theorem pace_move (m : Move) (i : Y.Good 0 n d B u D l S) : Y.Paced (n + m.items) (d + m.batch.toNat)
    (Y.right (linked Y.c Y.mac key m (relink B l)) u S) (Y.left (relay Y.c Y.mac key m B) u D) := by
  have up {γ : Type} {x : Act γ} (h : Y.Duo 0 0 0 (fun _ => True) x fun _ _ => True) : Y.Duo 0 0 1 (fun _ => True) x fun _ _ => True :=
    h.mono (fun _ => id) (fun _ _ => id) (by omega)
  cases m with
  | begin p plan => exact pace_spare (pace_play (up (.begin plan)) p _ (fun _ _ => ⟨rfl, rfl⟩) i)
  | ask p x => exact pace_play (up (.ask _ _)) p _ (fun _ _ => ⟨rfl, rfl⟩) i
  | deal p roles x => exact pace_play (up (.deal _ _ _)) p _ (fun _ _ => ⟨rfl, rfl⟩) i
  | dealt p x => exact pace_play (up (.dealt _)) p _ (fun _ _ => ⟨rfl, rfl⟩) i
  | join p roles x => exact pace_spare (pace_play (up (.join _ _)) p _ (fun _ _ => ⟨rfl, rfl⟩) i)
  | exchange p x => exact pace_play (duo_exchange _) p _ (fun _ _ => ⟨rfl, rfl⟩) i
  | oracle z => exact pace_call (.inl (.inr z)) trivial rfl i
  | hash y => exact pace_call (.inr (.hash y)) trivial rfl i
  | step m =>
    by_cases o : Off u
    · exact i.stop o (by omega) (by omega) _ _
    simp only [linked, relay]
    cases long m with
    | some r => exact .ret ⟨l, rfl, i.more (by omega) (by omega)⟩
    | none =>
      simp only [Option.elim]
      rw [right_bind, left_bind, left_signing, right_asking _ o, bind_map_left, bind_map_left]
      refine Pace.after (R := fun b a => Match Y.c B.notes.names (n + (Code.Move.step m).items) a b) (Code.sim_step m i.rel)
        fun b a ⟨l', e, r⟩ => .ret ⟨l', by rw [e]; rfl, ?_, fun p s h => ?_, i.runs, i.one, ?_, ?_, ?_⟩
      · have e : masked Y.c { a.1.2 with link := l' } = l' := funext fun s => by
          unfold masked
          split
          · rename_i w
            obtain ⟨y, hy, w⟩ := w
            rw [show ({ a.1.2 with link := l' } : Notes).names = B.notes.names from r.names] at hy
            exact ((r.plans.2 s y hy).1.1 (Code.honest_pairs (i.origin s y hy).1 w)).symm
          · rfl
        show Rel Y.c a.1.2.names _ a.1.2 (masked Y.c { a.1.2 with link := l' }) b.2
        rw [e, r.names]; exact r
      · refine i.stages p s ?_
        dsimp only at h; split at h
        exacts [h, by cases h]
      · exact r.names ▸ i.origin
      · exact r.names ▸ i.fresh
      · exact r.names ▸ i.count.trans (Nat.le_add_right ..)
/-- The whole run, with the counts that are left. -/
theorem pace_all (A : Prog Move Move.Reply β) (i : Y.Good 0 n d B u D l S) : Sim (fun a b => b.1.1.2.notes.forged = true → a.2.won = true)
      (fun b => Off b.1.2) (Y.right (A.serve (linked Y.c Y.mac key) (relink B l)) u S) (Y.left (A.serve (relay Y.c Y.mac key) B) u D) ∧
    ∀ e T, A.Calls Move.batch e → Delivers A T → Leaves (fun a => a.2.keys.length ≤ d + e ∧ a.2.tests ≤ n + T)
      (Y.right (A.serve (linked Y.c Y.mac key) (relink B l)) u S) := by
  induction A generalizing n d B u D l S with
  | ret a => exact ⟨.ret i.rel.won, fun _ _ _ _ =>
      ⟨i.rel.fresh.2.trans (i.count.trans (Nat.le_add_right ..)), i.rel.tests.trans (Nat.le_add_right ..)⟩⟩
  | draw p k ih => exact ⟨.draw p fun x => (ih x i).1, fun e T a b x => (ih x i).2 e T (a x) (b x)⟩
  | ask m k ih =>
    rw [show (Prog.ask m k).serve (linked Y.c Y.mac key) (relink B l) = linked Y.c Y.mac key m (relink B l) >>= _ from rfl,
      show (Prog.ask m k).serve (relay Y.c Y.mac key) B = relay Y.c Y.mac key m B >>= _ from rfl, right_bind, left_bind]
    refine ⟨(pace_move m i).sim.bind (fun a b ⟨l', e, o⟩ => by rw [e]; exact (ih _ o).1) fun b o => Y.off_left _ o _,
      fun e T v w => leaves_bind (pace_move m i).first fun a o => ?_⟩
    have := v.1; have := w.1
    rcases o with o | ⟨b, l', x, o⟩
    · exact leaves_mono (Y.dead_right _ o.1 o.2.1 o.2.2) fun _ y => ⟨y.2.1.trans (by omega), y.2.2.trans (by omega)⟩
    · rw [x]
      exact leaves_mono ((ih _ o).2 _ _ (v.2 _) (w.2 _)) fun _ y => ⟨y.1.trans (by omega), y.2.trans (by omega)⟩
theorem good_first : Y.Good 0 0 0 noBooks ((.init gfField etaMac, .init), False) (fun _ => none) noBooks.notes.link ⟨[], [], 0, false⟩ := by
  have e : masked Y.c { noBooks.notes with link := noBooks.notes.link } = fun _ => [] := by
    funext s; simp [masked, noBooks, Code.noNotes]
  refine ⟨?_, nofun, rfl, .inr nofun, by simp [noBooks, Code.noNotes], fun _ _ => rfl, le_rfl⟩
  rw [e]
  exact ⟨rfl, fun _ => by simp [noBooks, Code.noNotes, away], by simp, by simp [noBooks, Code.noNotes], by simp [noBooks, Code.noNotes],
    ⟨rfl, by simp [noBooks, Code.noNotes]⟩, ⟨fun _ _ => rfl, le_rfl⟩, le_rfl, by simp, by simp [noBooks, Code.noNotes],
    by simp [noBooks, Code.noNotes]⟩
end Play

end Refine.Nunatak.Whole
