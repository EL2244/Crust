import Graupel.Moves.Proof.DealtFall
import Graupel.Moves.Proof.DealtViews
/-! # The hosts of both boxes of resharing on fixed tables -/
noncomputable section
namespace Graupel.Reshare.Moves.Deal
open Classical Finset Function Common Common.Hop
open Sums.Box (host exact)
variable {L : Line} (P : Digest × Party × Party → Point) (U : Dealer L → Blinds) (T : Table) (r : Record L) (s : Stock L)

theorem gate_cases (c : Call L) : (r.runs c.rid = none ∧ gate r c = none) ∨
    ∃ y, r.runs c.rid = some y ∧ (¬ Rule r y c ∧ gate r c = none ∨ Rule r y c ∧ gate r c = some y) := by
  unfold gate
  cases r.runs c.rid with
  | none => exact .inl ⟨rfl, rfl⟩
  | some y => by_cases h : Rule r y c <;> simp [h]
theorem stream_noDraw (n j i known) : NoDraw (s.stream (call (R := Cell.Ans)) n j i known) := by
  cases known
  exacts [noDraw_map _ (noDraw_call _), trivial]
theorem eval_stream (n j i known) : eval (tables P U) (s.stream call n j i known) = s.flow P n j i known := by
  cases known
  exacts [eval_map .., rfl]
theorem streams_noDraw (p : Party → Prop) [DecidablePred p] (f : Party → Prog (Cell L) Cell.Ans Point) (h : ∀ i, NoDraw (f i)) :
    NoDraw (each 128 fun i => if p i then f i else pure 0) := noDraw_each fun i => by split; exacts [h i, trivial]
theorem fixed_draws {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF β) (n : ℕ) :
    fixed g (each n fun _ => sample p) = each n fun _ => p := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, fixed_bind, ih, fixed_pure]; exact congrArg (PMF.bind · _) (PMF.bind_pure p)

/-- Each request but the first list of a run under a flood draws nothing. -/
theorem serve_fixed (fl : Option (Weights → Prog (Cell L) Cell.Ans Values)) (o : Option (RQ × Pools)) (e : fl.isSome = o.isSome)
    (c : Call L) (late : ∀ n i w, c = .list n i w → o.isSome → gate r c ≠ none → s.lists n ≠ none) :
    fixed (tables P U) (serve T call fl c (r, s)) = .pure ((dealing P U T o r s c).1, after r c, (dealing P U T o r s c).2) := by
  cases c with
  | join n q => rfl
  | deal n j fresh known =>
    obtain ⟨hy, hg⟩ | ⟨y, hy, ⟨h, hg⟩ | ⟨h, hg⟩⟩ := gate_cases r (.deal n j fresh known) <;>
      simp only [Call.rid] at hy <;> simp only [serve, dealing, after, hy, hg]
    · rfl
    · rw [Rule] at h; rw [if_neg h]; rfl
    · rw [Rule] at h; rw [if_pos h, fixed_eval]
      · cases fl <;> cases o <;> simp [eval_stream, apply_ite (Hop.eval (tables P U)), tables] at e ⊢
      · have := streams_noDraw (fun i => i.val < L.n y.q.new) _ fun i => stream_noDraw s n j i (known i)
        split
        exacts [noDraw_bind trivial fun _ => noDraw_bind this fun _ => trivial,
          noDraw_bind (noDraw_map _ (noDraw_call _)) fun _ => noDraw_bind this fun _ => trivial]
  | add n i v known =>
    obtain ⟨hy, hg⟩ | ⟨y, hy, ⟨h, hg⟩ | ⟨h, hg⟩⟩ := gate_cases r (.add n i v known) <;>
      simp only [Call.rid] at hy <;> simp only [serve, dealing, after, hy, hg]
    · rfl
    · rw [Rule] at h; rw [if_neg h]; rfl
    · rw [Rule] at h; rw [if_pos h]
      refine (fixed_eval _ (noDraw_map _ (streams_noDraw _ _ fun _ => stream_noDraw ..))).trans ?_
      simp only [eval_map, eval_each, Option.elim_some]
      congr 6
      refine sum_congr rfl fun j hj => ?_
      simp only [if_pos hj, eval_stream]
  | list n i w =>
    obtain ⟨hy, hg⟩ | ⟨y, hy, ⟨h, hg⟩ | ⟨h, hg⟩⟩ := gate_cases r (.list n i w) <;>
      simp only [Call.rid] at hy <;> simp only [serve, dealing, after, hy, hg]
    · rfl
    · rw [Rule] at h; rw [if_neg h]; rfl
    · rw [Rule] at h; rw [if_pos h]
      cases fl with
      | none => cases o; exacts [rfl, nomatch e]
      | some f =>
        cases o with
        | none => exact nomatch e
        | some o =>
          cases hl : s.lists n with
          | none => exact absurd hl (late n i w rfl rfl (by simp [hg]))
          | some l => rfl
  | keep n i name =>
    obtain ⟨hy, hg⟩ | ⟨y, hy, ⟨h, hg⟩ | ⟨h, hg⟩⟩ := gate_cases r (.keep n i name) <;>
      simp only [Call.rid] at hy <;> simp only [serve, dealing, after, hy, hg]
    · rfl
    · rw [Rule] at h; rw [if_neg h]; rfl
    · rw [Rule] at h; rw [if_pos h]; rfl
  | point n j i =>
    simp only [serve, dealing, after]
    split
    · rw [fixed_eval _ (noDraw_map _ (stream_noDraw ..)), eval_map, eval_stream]
    · rfl
  | blinds m n fresh =>
    simp only [serve, dealing, after]
    split
    · cases s.written (m, n, fresh) <;> rfl
    · rfl
/-- The first list of a run draws one pool. -/
theorem serve_first (x : RQ) {n i w y} (hg : gate r (.list n i w) = some y) (hl : s.lists n = none) :
    fixed (tables P U) (serve T call (some fun w => sample (exact x T w)) (.list n i w) (r, s)) = (unif (Fin 128 → Blinds)).map fun a =>
      ((dealing P U T (some (x, fun _ => a)) r s (.list n i w)).1, after r (.list n i w),
        (dealing P U T (some (x, fun _ => a)) r s (.list n i w)).2) := by
  obtain ⟨hy, h⟩ := gate_some.1 hg
  simp only [Call.rid] at hy
  have few : #(honest r y.q) - 1 < 128 := by have := card_le_univ (honest r y.q); rw [Fintype.card_fin] at this; omega
  have key := Views.first_places few fun (u : Fin (#(honest r y.q) - 1) → Blinds) v =>
    let l k := listOf T w (s.sum n k) + Tamper.away (r.fallen y.q.new) k • (∑ k, worth (u k) + (worth v + listOf T w (x, 0)) - listOf T w 0)
    (some (l i), after r (.list n i w), { s with lists := update s.lists n (some l), pool := update s.pool n (List.ofFn u) })
  simp only [dealing, hg, hl, Option.elim_some]
  refine Eq.trans ?_ key
  simp only [serve, hy, hl]
  rw [Rule] at h; rw [if_pos h, fixed_bind, fixed_draws]
  refine congrArg _ (funext fun u => ?_)
  simp only [after, hg]
  exact PMF.bind_map ..
variable (x : RQ)
theorem host_fixed (flood : Option (Table → Weights → PMF Values)) (o : Option (RQ × Pools)) (e : flood.isSome = o.isSome)
    (y : Sums.Box.Call L) (t : Option Table × Record L × Stock L)
    (late : ∀ n i w, y = .deal (.list n i w) → t.1.isSome → o.isSome → gate t.2.1 (.list n i w) ≠ none → t.2.2.lists n ≠ none) :
    fixed (tables P U) (host x flood y t) = .pure (step P U x o y t) := by
  obtain ⟨T, r, s⟩ := t
  cases y with
  | deal c =>
    cases T with
    | none => rfl
    | some T =>
      simp only [host, step, act, next]
      rw [fixed_map, serve_fixed P U T r s _ o (by rw [Option.isSome_map, e]) c fun n i w hc ho hg => late n i w (hc ▸ rfl) rfl ho (hc ▸ hg),
        PMF.pure_map]
  | fall m =>
    simp only [host, step, act, next]
    split
    · cases flood <;> cases o <;> cases T
      case some.some.some => rw [fixed_map, fixed_eval _ (fall_noDraw ..), PMF.pure_map]
      all_goals first | rfl | cases e
    · rfl
  | change T' v => cases T <;> rfl
  | gap c S => cases T <;> rfl
theorem real_step (y : Sums.Box.Call L) (t) : fixed (tables P U) (host x none y t) = .pure (step P U x none y t) :=
  host_fixed P U x none none rfl y t fun _ _ _ _ _ h => nomatch h
theorem ideal_step (y : Sums.Box.Call L) (t : Option Table × Record L × Stock L) :
    (∀ V, fixed (tables P U) (host 0 (some (exact x)) y t) = .pure (step P U 0 (some (x, V)) y t)) ∨
    ∃ (n : Digest) (f : (Fin 128 → Blinds) → y.Reply × Option Table × Record L × Stock L), ¬ t.2.2.lists n ≠ none ∧
      fixed (tables P U) (host 0 (some (exact x)) y t) = (unif (Fin 128 → Blinds)).map f ∧
      (∀ V, step P U 0 (some (x, V)) y t = f (V n)) ∧ ∀ a, (f a).2.2.2.lists n ≠ none := by
  by_cases late : ∀ n i w, y = .deal (.list n i w) → t.1.isSome → gate t.2.1 (.list n i w) ≠ none → t.2.2.lists n ≠ none
  · exact .inl fun V => host_fixed P U 0 _ _ rfl y t fun n i w a b _ => late n i w a b
  push Not at late
  obtain ⟨n, i, w, rfl, hT, hg, hl⟩ := late
  obtain ⟨T, r, s⟩ := t
  obtain ⟨T, rfl⟩ := Option.isSome_iff_exists.1 hT
  obtain ⟨y, hg⟩ := Option.ne_none_iff_exists'.1 hg
  refine .inr ⟨n, fun a => step P U 0 (some (x, fun _ => a)) (.deal (.list n i w)) (some T, r, s), not_not.2 hl, ?_, fun V => ?_, fun a => ?_⟩
  · simp only [host, step, act, next, Option.map_some]
    rw [fixed_map, serve_first P U T r s x hg hl, PMF.map_comp]; rfl
  · simp only [step, act, dealing, show gate r _ = _ from hg, show s.lists n = _ from hl, Option.elim_some]
  · simp [step, act, dealing, show gate r _ = _ from hg, show s.lists n = _ from hl]
theorem lists_stay (o) (y : Sums.Box.Call L) (t : Option Table × Record L × Stock L) (n : Digest) (h : t.2.2.lists n ≠ none) :
    (step P U x o y t).2.2.2.lists n ≠ none := by
  obtain ⟨T, r, s⟩ := t
  cases y with
  | deal c =>
    cases T with
    | none => exact h
    | some T =>
      cases c with
      | list k i w =>
        simp only [step, act, dealing]
        cases gate r (.list k i w) with
        | none => exact h
        | some y =>
          dsimp only [Option.elim_some]
          split
          · exact h
          · simp only [update_apply]; split; exacts [nofun, h]
          · exact h
      | add k i v known => simp only [step, act, dealing]; cases gate r (.add k i v known) <;> exact h
      | keep k i name => simp only [step, act, dealing]; cases gate r (.keep k i name) <;> exact h
      | _ => exact h
  | fall m =>
    simp only [step, act]
    split
    · dsimp only; split
      · rw [fall_lists]; exact h
      · exact h
    · exact h
  | change T' v => cases T <;> exact h
  | gap c S => cases T <;> exact h
end Graupel.Reshare.Moves.Deal
