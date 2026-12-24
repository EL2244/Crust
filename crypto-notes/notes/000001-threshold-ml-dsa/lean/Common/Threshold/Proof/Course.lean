import Common.Threshold.Course
import Common.Threshold.Proof.Delivers
import Common.Threshold.Proof.Fixed
import Common.Tools.Law
/-! # Courses: programs keep to them, they have a chance above 0, and the coordinator can end one with its last step -/
noncomputable section
namespace Common.Threshold
open Classical Function Witness
variable {τ : Types} {O X α : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {g : (x : O) → RO x} {C : Finset τ.Id}

theorem Model.Course.serve (p : Prog (Move S) Move.Reply α) {c r} (h : M.Course g C c) (m : r ∈ (fixed g (p.serve M.answer c)).support) :
    M.Course g C r.2 := by
  induction p generalizing c with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih =>
    obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih b h m
  | ask x k ih =>
    change r ∈ (fixed g (M.answer x c >>= fun y => (k y.1).serve M.answer y.2)).support at m
    rw [fixed_bind] at m
    obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih y.1 (h.step my) m
theorem Model.Course.moves {c} (h : M.Course g C c) : ∃ (p : Prog (Move S) Move.Reply Unit), ∃ y ∈ (fixed g S.setup).support,
    ((), c) ∈ (fixed g (p.serve M.answer ⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, y.2.2⟩)).support := by
  induction h with
  | first m => exact ⟨pure (), _, m, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | @step x c y c' _ m ih =>
    obtain ⟨p, s, ms, mp⟩ := ih
    refine ⟨p >>= fun _ => (fun _ => ()) <$> call x, s, ms, ?_⟩
    rw [serve_seq, fixed_bind, PMF.mem_support_bind_iff]
    refine ⟨_, mp, ?_⟩
    rw [serve_map, serve_call, fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩
theorem courseHasChance : CourseHasChance := fun τ O α RO S M g C c win a h w => by
  obtain ⟨p, y, my, mp⟩ := h.moves
  refine ⟨fun _ => (fun _ => a) <$> p, ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)⟩
  rw [Env.law_fixed, ← PMF.mem_support_iff, Model.game, Model.play, fixed_bind, PMF.mem_support_bind_iff]
  refine ⟨(a, c), ?_, by rw [show fixed g _ = _ from w]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
  rw [fixed_bind, PMF.mem_support_bind_iff]
  refine ⟨y, my, ?_⟩
  show (a, c) ∈ (fixed g (((fun _ => a) <$> p).serve M.answer _)).support
  rw [serve_map, fixed_map]
  exact (PMF.mem_support_map_iff ..).2 ⟨_, mp, rfl⟩

namespace Coordinated
variable {F : S.Forming X}
theorem course_lift {c} (h : M.Course g C c) : ∃ c', (M.coordinated F).Course g C c' ∧ (split c').2 = c ∧ Early c' := by
  induction h with
  | @first y m =>
    refine ⟨⟨⟨y.1, C.toList.map .corrupt⟩, fun i => (y.2.1 i, y.1, []), y.2.2⟩, .first (S := F.scheme) (y := (y.1, fun i => (y.2.1 i, y.1, []), y.2.2)) ?_, ?_,
      fun _ _ _ _ _ m => by simp at m, fun _ => rfl⟩
    · show _ ∈ (fixed g (_ <$> S.setup)).support
      rw [fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩
    · simp only [split, Log.strip, List.filterMap_map, comp_def, List.filterMap_eq_map']
  | @step x c y c₁ _ m ih =>
    obtain ⟨c', h', rfl, e⟩ := ih
    have := serve_split (M := M) ((call x : Prog (Move S) Move.Reply _).via F.lift) c'
    rw [lift_back, serve_call, via_call] at this
    rw [this, fixed_map] at m
    obtain ⟨r, mr, er⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨r.2, h'.serve _ mr, (Prod.mk.inj er).2, leaves_support g _ (lift_early x c' e) _ mr⟩
theorem course_strip {c} (h : (M.coordinated F).Course g C c) : M.Course g C (split c).2 := by
  induction h with
  | @first y m =>
    change y ∈ (fixed g (_ <$> S.setup)).support at m
    rw [fixed_map] at m
    obtain ⟨y₀, m₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    simpa only [split, Log.strip, List.filterMap_map, comp_def, List.filterMap_eq_map'] using Model.Course.first (M := M) (C := C) m₀
  | @step x c y c' _ m ih =>
    have := (PMF.mem_support_map_iff (fun r => (r.1, split r.2)) _ _).2 ⟨_, m, rfl⟩
    rw [← fixed_map, ← answer_split, fixed_map] at this
    obtain ⟨r, m, e⟩ := (PMF.mem_support_map_iff ..).1 this
    exact (congrArg (·.2.2) e : r.2 = _) ▸ ih.serve _ m
/-- A course on which public values give a valid signature for a live session goes on to a state in which the coordinator has noted it. -/
theorem course_delivers (idle : ∀ i n r c s, S.step i n (.inl (.coordinate r)) c s = pure ((F.quiet, []), s)) {c} (h : M.Course g C c)
    {p : Session τ} {r x σ} (form : fixed g (F.finish c.log.pub r x) = .pure (.signature σ))
    (ok : fixed g (S.verify c.log.pub r.share.key r.msg σ) = .pure True) (new : ∀ y o l, .step p.i p.run y o l ∉ c.log.events)
    (may : M.allows c.log p.i p.run (.inl (.coordinate r)))
    (live : M.Live (c.log.add (.step p.i p.run (.inl (.coordinate r)) F.quiet [])) true p r) :
    ∃ c', (M.coordinated F).Course g C c' ∧ c'.shared = c.shared ∧ c'.log.EndsIn p x σ ∧ fixed g ((M.coordinated F).delivered (p, r) c') = .pure True := by
  obtain ⟨c, h₀, rfl, e⟩ := course_lift (F := F) h
  have hon : ¬ c.log.Corrupt p.i := fun v => live.1 (List.mem_cons_of_mem _ (corrupt_iff.2 v))
  have none {y o l} : Event.step p.i p.run y o l ∉ c.log.events := fun m => by
    obtain ⟨z, u⟩ := e.1 _ _ _ _ _ m; exact new z o l (mem_strip.2 (.inr ⟨_, _, _, _, _, _, rfl, u, m⟩))
  have notes : c.log.notes p.i p.run = [] := List.flatMap_eq_nil_iff.2 fun e m => by
    rcases e with ⟨j, n, y, o, l⟩ | _
    · exact if_neg fun ⟨a, b⟩ => by subst a b; exact none m
    · rfl
  obtain ⟨k, mk⟩ := S.coins.support_nonempty
  let w := c.log.add (.step p.i p.run (.inl (.coordinate r)) F.quiet [])
  let st := update c.state p.i ((c.state p.i).1, (c.state p.i).2.1, (p.run, r) :: (c.state p.i).2.2)
  have h₁ : (M.coordinated F).Course g C ⟨w, st, c.shared⟩ := h₀.step (x := Move.step (S := F.scheme) p.i p.run (.inl (.coordinate r))) (y := some (F.quiet, [])) (by
    rw [answer_start idle hon may fun t ⟨_, _, m⟩ => none m]
    exact (PMF.mem_support_bind_iff ..).2 ⟨k, mk, (PMF.mem_support_pure_iff ..).2 rfl⟩)
  let w' := w.add (.step p.i p.run (.inr (.inr x)) F.quiet [.signature σ])
  have h₂ : (M.coordinated F).Course g C ⟨w', st, c.shared⟩ := h₁.step (x := Move.step (S := F.scheme) p.i p.run (.inr (.inr x))) (y := some (F.quiet, [.signature σ])) (by
    rw [answer_last fun v => hon (by rcases List.mem_cons.1 v with e | e; exacts [(nomatch e), e])]
    refine (PMF.mem_support_bind_iff ..).2 ⟨k, mk, ?_⟩
    simp only [st, update_self, Scheme.Forming.notes, List.lookup_cons_self, Option.elim, e.2 p.i, fixed_map]
    rw [show fixed g (F.finish c.log.pub r x) = _ from form, PMF.pure_map, PMF.pure_map]
    exact (PMF.mem_support_pure_iff ..).2 rfl)
  have tidy : Tidy w' := fun _ _ _ _ _ _ m u => by
    rcases List.mem_cons.1 m with v | m
    · cases v; exact fun _ m => List.mem_singleton.1 m ▸ trivial
    rcases List.mem_cons.1 m with v | m
    · cases v; cases u
    · exact e.tidy _ _ _ _ _ _ m u
  have n : w'.notes p.i p.run = [.signature σ] := by unfold Log.notes at notes ⊢; simp [w', w, Log.add, notes]
  have s : w'.strip = c.log.strip.add (.step p.i p.run (.inl (.coordinate r)) F.quiet []) := by rw [strip_add_right rfl, strip_add_left rfl]
  refine ⟨_, h₂, rfl, ⟨rfl, n⟩, ?_⟩
  have d : (M.coordinated F).delivered (p, r) ⟨w', st, c.shared⟩ = S.verify c.log.pub r.share.key r.msg σ >>= fun v =>
      pure ((M.coordinated F).Live w' true p r ∧ ∃ y ∈ [v], y) := by
    simp only [Model.delivered, Log.signed, n, List.mapM_cons, List.mapM_nil, LawfulMonad.bind_assoc, pure_bind]; rfl
  rw [d, fixed_bind, show fixed g (S.verify c.log.pub r.share.key r.msg σ) = _ from ok, PMF.pure_bind]
  exact congrArg PMF.pure (eq_true ⟨by rw [live_iff tidy, s]; exact live, _, List.mem_singleton.2 rfl, trivial⟩)
end Coordinated
end Common.Threshold
