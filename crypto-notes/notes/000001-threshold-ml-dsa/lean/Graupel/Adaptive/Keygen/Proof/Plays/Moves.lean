import Graupel.Adaptive.Keygen.Proof.Plays.Base
import Graupel.Adaptive.Keys.Proof.HiddenNames
import Graupel.Keygen.Whole.Proof.IdealRun.Plant
/-! # The layer that plays all parties but h: streams, moves of signing and falls -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Plays
open Classical Finset Function Common Common.Threshold
open Common.Hop (leaves_bind leaves_true)
open Graupel.Keygen.Whole (Held Names honest)
open Graupel.Keygen.Whole.Mirror (map_same)
open Graupel.Keygen.Whole.Bridge (put_self put_other answer_step)
open Graupel.Release (Entry)
open _root_.Graupel.Adaptive.Keygen.One (mem_fallen fallen_corrupt signing_corrupt signing_oracle leaves_onQuery)
variable {T N : ℕ} {h : Party} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count}

variable (loads c) in
/-- The answers of Game, with their types written out. -/
def real (x : Call T N F) (a : Real T N D F) : Code (Call.Ans T N D F x × Real T N D F) := (host T N loads D F c).answer x a
theorem keeps_of {x : Call T N F} (e : ∀ a k b t, Tied T N h D F a k b → Coupled (Alike (α := Call.Ans T N D F x) T N h D F) 1 0
    (lawWith (ro dist) (real loads c x a) t) (lawWith (ro dist) ((playing T N h F loads D x k).serve (alone T N h F c) b) t)) :
    Keeps T N h loads D F c x := e
theorem keeps_stream (z) : Keeps T N h loads D F c (.stream z) := keeps_of <| by
  rintro a k ⟨K, z', g', l'⟩ t tied
  have e : (playing T N h F loads D (.stream z) k).serve (alone T N h F c) (K, z', g', l') =
      (fun r => ((r, k), K, z', g', l')) <$> (call (Sum.inr z) : Code _) := by rw [playing, serve_map, serve_ask]; rfl
  rw [e, lawWith_map]
  exact (lawWith_map ..).symm ▸ map_same _ fun _ _ => .inr ⟨rfl, rfl, tied⟩

/-! ## A step of signing -/
section
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α}
theorem leaves_serve (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (hp : Leaves P p) (s : σ) : Leaves (fun r => P r.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact leaves_bind (leaves_true _) fun r _ => ih r.1 (hp r.1) r.2
theorem leaves_via (k : (x : Q) → Prog Q' R' (R x)) (hp : Leaves P p) : Leaves P (p.via k) := by
  induction p with
  | ret a => exact hp
  | draw l f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact leaves_bind (leaves_true _) fun r _ => ih r (hp r)
end
/-- A step leaves the stored secrets alone. -/
theorem step_secrets (i run x w) (s : State E × List (State E)) (z) : Leaves (fun o => ∀ y ∈ o, (y.1.2 : State E × List (State E)).1.secrets = s.1.secrets)
    (Keygen.Whole.Bridge.alone (model F T N) i run x w s z) := by
  unfold Keygen.Whole.Bridge.alone
  split_ifs
  swap
  · exact nofun
  refine leaves_bind (leaves_true _) fun u _ => leaves_bind (leaves_serve (P := fun y => y.2.1.secrets = s.1.secrets) _ ?_ z)
    fun y e => fun _ m => Option.some.inj m ▸ e
  refine leaves_via _ ?_
  cases input s.1.secrets x with
  | none => exact rfl
  | some x => exact leaves_bind (leaves_via _ (After.Hidden.Names.secrets s.1 run x)) fun _ e => e
theorem fallen_put (i run x) (g : Config (scheme F T N)) (o) : fallen T N F (Keygen.Whole.Bridge.put i run x g o) = fallen T N F g := by
  cases o
  · rfl
  · ext j; simp only [mem_fallen, Keygen.Whole.Bridge.put, Option.elim_some, Log.Corrupt, Log.add, List.mem_cons, reduceCtorEq, false_or]
/-- The record reads the state of the party that moves. -/
theorem entries_congr (test κ) {g g' : Config (scheme F T N)} {i : Party} (e : g'.state i = g.state i) (run x r) :
    After.entries F T N test κ g' (.step i run x) r = After.entries F T N test κ g (.step i run x) r := by
  rcases x with x | x
  · rfl
  rcases r with _ | ⟨o, _⟩
  · cases x <;> rfl
  cases x <;> cases o <;> first | rfl | simp only [After.entries, e]
theorem signing_step (i run x) (g : Config (scheme F T N)) (l) : signing T N F (.step i run x) (g, l) = (fun o =>
    (o.map (·.1.1), Keygen.Whole.Bridge.put i run x g o, After.entries F T N Tamper.Release.Answered ⟨g.log.pub, 0, 0, 0, 0, 0⟩ g (.step i run x)
      (o.map (·.1.1)) ++ l)) <$> onQuery (Keygen.Whole.Bridge.alone (model F T N) i run x g.log (g.state i) ()) := by
  unfold signing onQuery
  rw [answer_step, via_map, Functor.map_map]
  rfl
theorem signing_fallen {i run x} {g : Config (scheme F T N)} (e : i ∈ fallen T N F g) (l) :
    signing T N F (.step i run x) (g, l) = pure (none, g, l) := by
  rw [signing_step]
  unfold Keygen.Whole.Bridge.alone
  rw [if_neg fun a => a.1 (mem_fallen.1 e)]
  rcases x with x | x
  · rfl
  · cases x <;> rfl
theorem Games.fallen {s g K g'} (e : Games T N F s g K g') : fallen T N F g' = fallen T N F g := by unfold Keygen.fallen; rw [e.log]
theorem keeps_move (x) : Keeps T N h loads D F c (.move x) := keeps_of <| by
  rintro ⟨ω, s, g, l⟩ k ⟨K, z, g', l'⟩ t tied
  obtain ⟨y, K', a, run, -⟩ := tied.cover
  obtain rfl : l' = l := tied.record
  have o : Open T N F k.run x ↔ Open T N F s x := by rw [run]; cases x <;> rfl
  have e : real loads c (.move x) (ω, s, g, l') = if Open T N F s x then
      (fun r => (r.1, ω, s, r.2)) <$> signing T N F x (g, l') else pure (refusal T N F x, ω, s, g, l') := rfl
  rw [e, playing, serve_ite, o]
  split_ifs with op
  swap
  · exact Coupled.pure (.inr ⟨rfl, rfl, tied⟩)
  rw [serve_map, serve_move]
  rcases x with q | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · rw [if_pos (show z.Open T N h F (.oracle q) from trivial), signing_oracle, signing_oracle, Functor.map_map, Functor.map_map, Functor.map_map, lawWith_map, lawWith_map]
    exact map_same _ fun _ _ => .inr ⟨rfl, rfl, tied⟩
  · obtain ⟨lt, st⟩ := tied.order.stored i op
    rw [if_pos (show z.Open T N h F (.step i r x) from tied.sync.changed.trans st)]
    by_cases f : i ∈ fallen T N F g
    · rw [signing_fallen f, signing_fallen (tied.games.fallen ▸ f)]
      exact Coupled.pure (.inr ⟨rfl, rfl, tied⟩)
    obtain ⟨v, pub, all⟩ := tied.games.after st
    have same : g'.state i = g.state i := (all i (mem_honest.2 ⟨lt, f⟩)).2.2.trans (if_pos op)
    have log : g'.log = g.log := tied.games.log
    rw [signing_step, signing_step, same, log, Functor.map_map, Functor.map_map, Functor.map_map, lawWith_map, lawWith_map]
    refine map_same _ fun u hu => .inr ⟨rfl, rfl, ?_⟩
    have sec := lawWith_leaves (leaves_onQuery (step_secrets i r x g.log (g.state i) ())) t u hu
    have fell := fallen_put i r x g u.1
    refine ⟨fell ▸ tied.safe, tied.fallen.trans fell.symm, tied.coins, congrArg (· ++ l') (entries_congr _ _ same ..), tied.order,
      tied.cover, tied.sync, ?_, fun j hj => ?_, fun n => by simp [show s.handle = none from n] at st, fun _ => ⟨v, ?_, fun j hj => ?_⟩⟩
    · rcases u.1 with _ | u
      exacts [log, congrArg (Log.add · _) log]
    · exact (put_other _ _ _ _ _ (by rintro rfl; exact hj op)).trans (tied.games.idle j hj)
    · rcases u.1 with _ | u <;> exact pub
    · obtain ⟨a1, a2, a3⟩ := all j (fell ▸ hj)
      by_cases m : j = i
      · subst m
        refine ⟨a1, ?_, Eq.trans ?_ (if_pos op).symm⟩ <;> dsimp only <;> rcases hu' : u.1 with _ | w
        · exact a2
        · exact (congrArg (fun p : State E × List (State E) => p.1.secrets) (put_self j r x g' w)).trans ((sec w hu').trans
            ((congrArg (fun p : State E × List (State E) => p.1.secrets) same).symm.trans a2))
        · exact same
        · exact (put_self j r x g' w).trans (put_self j r x g w).symm
      · have e1 := put_other i r x g' u.1 m; have e2 := put_other i r x g u.1 m
        exact ⟨a1, (congrArg (fun p : State E × List (State E) => p.1.secrets) e1).trans a2,
          e1.trans (a3.trans (congrArg (ite _ · _) e2.symm))⟩
  · exact op.elim
  · exact x.elim

/-! ## A fall -/
theorem keeps_fall (fit : Fit T N h) (i) : Keeps T N h loads D F c (.fall i) := keeps_of <| by
  rintro ⟨ω, s, g, l⟩ k ⟨K, z, g', l'⟩ t tied
  obtain ⟨y, K', a, run, -⟩ := tied.cover
  obtain rfl : l' = l := tied.record
  have e : real loads c (.fall i) (ω, s, g, l') = if N ≤ i.val then pure (none, ω, s, g, l') else
      (fun r => (r.1.map (s.inside T ω i, ·), ω, s, r.2)) <$> signing T N F (.corrupt i) (g, l') := rfl
  rw [e, playing, serve_ite]
  split_ifs with lt
  · exact Coupled.pure (.inr ⟨rfl, rfl, tied⟩)
  rw [serve_seq, serve_move, signing_corrupt, signing_corrupt, tied.games.fallen]
  by_cases m : i = h
  · rw [if_neg (show ¬ z.Open T N h F (.corrupt i) from not_not.2 m)]
    split_ifs
    · exact Coupled.pure (.inl ((fallen_corrupt g i).symm ▸ mem_insert.2 (.inl m.symm)))
    · exact Coupled.pure (.inr ⟨rfl, rfl, tied⟩)
  rw [if_pos (show z.Open T N h F (.corrupt i) from m)]
  split_ifs with may
  swap
  · exact Coupled.pure (.inr ⟨rfl, rfl, tied⟩)
  have hi : i ∈ honest N (fallen T N F g) := mem_honest.2 ⟨not_le.1 lt, may.2⟩
  rw [map_pure, map_pure, pure_bind, Option.elim_some, serve_map, serve_point, fallen_corrupt, if_pos (mem_insert_self ..), map_pure]
  refine Coupled.pure (.inr ⟨congrArg some (Prod.ext ?_ ?_), rfl, ?_⟩)
  · have keys : (fun j => if s.handle.isSome then s.keys (min i j, max i j) else 0) = (g'.state i : State E × List (State E)).1.secrets.keys := by
      rcases st : s.handle with _ | d
      · rw [(tied.games.before st).2]; rfl
      · obtain ⟨v, -, all⟩ := tied.games.after (by rw [show s.handle = _ from st]; rfl)
        rw [(all i hi).2.1]; rfl
    simp only [Desk.shows, Run.inside, run, masked_held, masked_given, update_of_ne m, tied.coins i m, Option.getD_some, keys,
      Solo.point, show z.lift = 0 from tied.sync.lift, show z.given = s.given h from tied.sync.given, Pi.zero_apply, add_zero,
      Inside.mk.injEq, true_and, and_true]
    funext j
    by_cases n : j = h
    · rw [n, update_self, if_pos fit.2.2]
    · rw [update_of_ne n, update_of_ne n]
  · show g.state i = if k.run.round i = 32 then g'.state i else blank T N i
    rw [run, masked_round]
    by_cases r : s.round i = 32
    · obtain ⟨v, -, all⟩ := tied.games.after (tied.order.stored i r).2
      exact ((all i hi).2.2.trans (if_pos r)).symm.trans (if_pos r).symm
    · exact (tied.games.idle i r).trans (if_neg r).symm
  · have fell := fallen_corrupt g i
    refine ⟨fell ▸ fun n => (mem_insert.1 n).elim (fun n => m n.symm) tied.safe, (congrArg (insert i) tied.fallen).trans fell.symm,
      tied.coins, rfl, tied.order, tied.cover, tied.sync, congrArg (Log.add · _) tied.games.log, tied.games.idle, tied.games.before,
      fun st => ?_⟩
    obtain ⟨v, pub, all⟩ := tied.games.after st
    refine ⟨v, pub, fun j hj => all j ?_⟩
    rw [fell, mem_honest, mem_insert, not_or] at hj
    exact mem_honest.2 ⟨hj.1, hj.2.2⟩
/-- **Each call keeps the relation until h falls.** -/
theorem keeps (others : Others) (own : Own) (fit : Fit T N h) : ∀ x, Keeps T N h loads D F c x
  | .move x => keeps_move x
  | .stream z => keeps_stream z
  | .reply i r O u => if e : i = h then e ▸ own T N i loads D E F c r O u (e ▸ fit) else others T N h loads D E F c i r O u fit e
  | .fall i => keeps_fall fit i
end Graupel.Adaptive.Keygen.Plays
