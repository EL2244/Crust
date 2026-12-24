import Graupel.Resets.Proof.MirrorSoundMove
/-! # Graupel under copies: the game on random functions stays sound, and a good signer has one order of steps -/
noncomputable section
namespace Graupel.Resets.Mirror
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
variable {E : Evaluator} {w w' : World E}

/-! ## Worlds that go on -/
theorem Extends.of_subset (h : w.procs ⊆ w'.procs) : Extends w w' := fun p m => ⟨p, h m, rfl, List.suffix_rfl⟩
theorem extends_set {p q} (e : w.procs[p]? = some q) (r x y) : Extends w { w with procs := w.procs.set p (q.after r x y) } := by
  intro q' m
  obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem m
  by_cases c : p = k
  · subst c
    obtain rfl : q = w.procs[p] := Option.some.inj (e.symm.trans (List.getElem?_eq_getElem lt))
    exact ⟨_, List.mem_set lt _, Scene.start_after .., Scene.suffix_after ..⟩
  · exact ⟨_, List.mem_of_getElem? ((List.getElem?_set_ne c).trans (List.getElem?_eq_getElem lt)), rfl, List.suffix_rfl⟩
namespace Extends
variable (h : Extends w w')
include h
theorem keeps {x L} : w.Keeps x L → w'.Keeps x L := fun ⟨p, m, a, e, u, b⟩ =>
  let ⟨p', m', a', s⟩ := h p m; ⟨p', m', a'.trans a, e, s.subset u, b⟩
theorem joined {C t L} : w.Joined C t L → w'.Joined C t L := fun ⟨a, b⟩ => ⟨a, fun j m => (b j m).imp fun _ => h.keeps⟩
/-- Two earlier histories are beginnings of two later ones. -/
theorem chain {x} (c : w'.Chain x) : w.Chain x := fun p m q n a b => by
  obtain ⟨p', m', a', s⟩ := h p m
  obtain ⟨q', n', b', s'⟩ := h q n
  have u : p.history <:+ p'.history := s.map _
  have v : q.history <:+ q'.history := s'.map _
  rcases c p' m' q' n' (a'.trans a) (b'.trans b) with e | e
  exacts [List.suffix_or_suffix_of_suffix (u.trans e) v, List.suffix_or_suffix_of_suffix u (v.trans e)]
theorem blocks : w.blocks ≤ w'.blocks := by
  refine (sum_le_sum fun x _ => Nat.mul_le_mul_left _ (max_le_max le_rfl
    (Set.ncard_le_ncard (t := {L | w'.Keeps x L}) (fun _ => h.keeps) (Set.toFinite _)))).trans (sum_le_sum_of_subset fun x m => ?_)
  obtain ⟨p, n, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m)
  obtain ⟨p', m', a, -⟩ := h p n
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨p', m', a⟩)
theorem attempts : w.attempts ⊆ w'.attempts := fun _ ⟨p, m, e, u, b⟩ =>
  let ⟨p', m', _, s⟩ := h p m; ⟨p', m', e, s.subset u, b⟩
end Extends

namespace Scene
variable {G : Scene E} {s s' : Real E}
/-- Two starts of one party on one task with the same commitment have the same string. -/
theorem same_string {n : Notes E} (c : G.Clean n) {g z z' t} (a : G.Noted n ⟨g, z, t⟩) (b : G.Noted n ⟨g, z', t⟩)
    (e : G.commit ⟨g, z, t⟩ = G.commit ⟨g, z', t⟩) : z = z' :=
  congrArg (·.2.1) (c.2.2 _ a.2.1 _ b.2.1 (c.2.1 _ a.2.2 _ b.2.2 rfl rfl e))
theorem Sound.kept (h : G.Sound s) {x L} : s.world.Keeps x L → G.Noted s.notes x ∧ L x.party = some (G.commit x) :=
  fun ⟨p, m, a, k⟩ => a ▸ ⟨(h.honest p m).2.2, h.own p m L k⟩
theorem Clean.mono {n n' : Notes E} (h : G.Clean n') (l : n.Le n') : G.Clean n :=
  ⟨fun a u b v => h.1 a (l.1 u) b (l.1 v), fun a u b v => h.2.1 a (l.2 u) b (l.2 v), fun a u b v => h.2.2 a (l.3 u) b (l.3 v)⟩
theorem Alive.back (h : G.Alive s') (a : G.Sound s) (b : G.Sound s') (x : Extends s.world s'.world) (l : s.notes.Le s'.notes) :
    G.Alive s := by
  refine ⟨h.1.mono l, fun t L j => ?_, x.blocks.trans h.2.2.1, (Set.ncard_le_ncard x.attempts (Set.toFinite _)).trans h.2.2.2⟩
  obtain ⟨g, m, z', k', c⟩ := h.2.1 t L (x.joined j)
  obtain ⟨z, k⟩ := j.2 g m
  obtain rfl : z = z' := same_string h.1 ((a.kept k).1.mono l) (b.kept k').1 (Option.some.inj ((a.kept k).2.symm.trans (b.kept k').2))
  exact ⟨g, m, z, k, x.chain c⟩
/-- The order of steps and the test of step B2 follow from the other parts. -/
theorem sound_of (table : s.world.table = G.P.T) (dealt : s.world.dealt = G.dealt) (h : ∀ p ∈ s.world.procs,
    (p.start.party ∉ G.C ∧ p.state.secrets = G.sec p.start.party ∧ G.Noted s.notes p.start) ∧ p = G.replay p.start p.history) :
    G.Sound s :=
  have tidy (p) (m : p ∈ s.world.procs) : Tidy p.start.party (G.commit p.start) p.state p.past := by
    simpa only [← (h p m).2] using G.replay_tidy (h p m).1.1 p.history
  ⟨table, dealt, fun p m => (h p m).1, fun p m => (h p m).2, fun p m => (tidy p m).orderly,
    fun p m L ⟨e, u, a, b⟩ => (tidy p m).own e u L a b⟩
theorem Sound.move (h : G.Sound s) (x) : let s' := (G.left x s).2
    G.Sound s' ∧ Extends s.world s'.world ∧ s.notes.Le s'.notes ∧ s.msgs ⊆ s'.msgs := by
  have old {n : Notes E} (l : s.notes.Le n) (p) (m : p ∈ s.world.procs) :
      (p.start.party ∉ G.C ∧ p.state.secrets = G.sec p.start.party ∧ G.Noted n p.start) ∧ p = G.replay p.start p.history :=
    ⟨⟨(h.honest p m).1, (h.honest p m).2.1, (h.honest p m).2.2.mono l⟩, h.replay p m⟩
  have still : G.Sound s ∧ Extends s.world s.world ∧ s.notes.Le s.notes ∧ s.msgs ⊆ s.msgs := ⟨h, .of_subset (.refl _), .refl _, .refl _⟩
  rcases x with z | x | p | ⟨p, r, x⟩
  · exact still
  · rw [G.left_start h.dealt]
    by_cases c : x.party ∈ G.C
    · rw [if_pos c]; exact still
    rw [if_neg c]
    by_cases t : G.Admits x
    swap; · rw [G.begin_no t]; simp only [eval_pure, if_true]; exact still
    have n : (eval (G.code x.party) (begin (G.dealt x.party) x)).1 ≠ .refused := by rw [(G.begin_yes c t).1]; nofun
    simp only [if_neg n]
    refine ⟨sound_of h.table h.dealt fun p m => ?_, .of_subset (List.subset_append_left ..), Notes.le_run .., .refl _⟩
    rcases List.mem_append.1 m with m | m
    · exact old (Notes.le_run ..) p m
    obtain rfl := List.mem_singleton.1 m
    exact ⟨⟨c, by rw [(G.begin_yes c t).1]; rfl, G.begin_noted c t _⟩, rfl⟩
  · rw [G.left_copy]
    cases e : s.world.procs[p]? with
    | none => exact still
    | some q =>
      exact ⟨sound_of h.table h.dealt fun p m => old (.refl _) p ((List.mem_append.1 m).elim id fun m =>
        List.mem_singleton.1 m ▸ List.mem_of_getElem? e), .of_subset (List.subset_append_left ..), .refl _, .refl _⟩
  · by_cases t : ∃ q ∈ s.world.procs[p]?, Takes (q.past.map (·.run)) r x
    swap
    · rw [G.left_idle fun q e t' => t ⟨q, e, t'⟩]
      exact ⟨sound_of h.table h.dealt (old (.refl _)), still.2.1, .refl _, List.subset_append_right ..⟩
    obtain ⟨q, e, t⟩ := t
    have m := List.mem_of_getElem? e
    rw [G.left_feed e (h.honest q m).2.1 t]
    refine ⟨sound_of h.table h.dealt fun p' m' => ?_, extends_set e _ _ _, Notes.le_run .., List.subset_append_right ..⟩
    rcases List.mem_or_eq_of_mem_set m' with m' | rfl
    · exact old (Notes.le_run ..) p' m'
    refine ⟨?_, G.replay_after (h.replay q m) t⟩
    rw [start_after]
    refine ⟨(h.honest q m).1, Eq.trans ?_ (h.honest q m).2.1, (h.honest q m).2.2.mono (Notes.le_run ..)⟩
    unfold Process.after; split_ifs
    exacts [rfl, (went _ _ _ (takes_ne t)).secrets]
end Scene

theorem stays : Stays := fun _ _ _ x h => let ⟨a, b, c, d⟩ := h.move x; ⟨a, b, c.1, c.2, d, fun l => l.back h a b c⟩
theorem one_order : OneOrder := fun _ G s t L h a j => by
  obtain ⟨g, m, z₀, k, c⟩ := a.2.1 t L j
  have one (p) (m : p ∈ s.world.procs) (z) (e : p.start = ⟨g, z, t⟩) (u : L g = some (G.commit p.start)) : p.start = ⟨g, z₀, t⟩ := by
    rw [e] at u ⊢
    rw [Scene.same_string a.1 (e ▸ (h.honest p m).2.2) (h.kept k).1 (Option.some.inj (u.symm.trans (h.kept k).2))]
  have past (p) (m : p ∈ s.world.procs) (p') (m' : p' ∈ s.world.procs) (e : p.start = p'.start) (u : p.history <:+ p'.history) :
      p.past ⊆ p'.past := by
    have := G.replay_past p.start u
    rw [← h.replay p m, e, ← h.replay p' m'] at this
    exact this.subset
  refine ⟨g, m, fun p n p' n' z z' e e' u u' => ?_⟩
  have v := one p n z e u
  have v' := one p' n' z' e' u'
  rcases c p n p' n' v v' with o | o
  · exact (h.orderly p' n').mono (List.append_subset.2 ⟨past p n p' n' (v.trans v'.symm) o, .refl _⟩)
  · exact (h.orderly p n).mono (List.append_subset.2 ⟨.refl _, past p' n' p n (v'.trans v.symm) o⟩)
end Graupel.Resets.Mirror
