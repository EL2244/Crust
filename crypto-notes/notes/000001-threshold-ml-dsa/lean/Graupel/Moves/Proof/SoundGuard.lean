import Graupel.Moves.Proof.SoundMarks
/-! # What holds of the players while the trace is alive and the ledger is clean -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {C : Scene E L kem} {w w' w'' : World E L kem} {s : Seat L} {r : ℕ}

variable {Γ Γ' : Mirror.Ghost L} {g g' : Players C.F}
/-- A step in which a stream is read, so that the run has its mark. -/
theorem Signed.read (a : Signed C g w) (p : Played C g w) (f : Fine C w) (m : Le w w') (pub : g'.log.pub = g.log.pub)
    (sub : g.log.events ⊆ g'.log.events) {rid : Digest} {b : Bool} (inner : w'.v.inner = (w.v.join rid b).inner)
    (runs : g'.marks.runs = update g.marks.runs rid (some ((g.marks.runs rid).getD b))) (holds : g'.marks.holds = g.marks.holds)
    (held : ∀ i, (g'.core i).held.isSome = (g.core i).held.isSome)
    (yes : b = true → ∃ me s r y, At w' rid me s r y ∧ me.val < 128 ∧ g'.marks.holds s ∧
      (∃ t x e, .step s r (.inr (.inr (.tags t))) (.inr (.points x e)) [] ∈ g'.log.events) ∧ Covered g'.log y.o.q.new)
    (no : b = false → ∃ me s r y, At w' rid me s r y ∧ ((me.val < 128 ∧ ¬ g'.marks.holds s) ∨
      ∀ k, y.o.q.Old k → y.o.q.seat k ∉ w'.v.fallen → ∃ s' r' y', At w' rid k s' r' y' ∧ y'.dealt))
    (added : ∀ i r, ∀ d ∈ Mirror.later ((g'.core i).runs r), d = rid ∨ ∃ r', d ∈ Mirror.later ((g.core i).runs r')) : Signed C g' w' := by
  have keep (d v) (h : g.marks.runs d = some v) : g'.marks.runs d = some v := by
    by_cases n : d = rid
    · simp [runs, ← n, h]
    · simp [runs, n, h]
  have new {d v} (h : g.marks.runs d = none) (k : g'.marks.runs d = some v) : d = rid ∧ b = v := by
    by_cases n : d = rid
    · subst n; simpa [runs, h] using k
    · simp [runs, n, h] at k
  refine a.grow p f m pub sub (by rw [inner, runs, ← a.inner]; rfl) keep (fun _ _ => by rw [holds])
    (fun i h => holds ▸ a.bare i (by simpa [h] using held i)) (fun i h k => by simp [held i, h] at k)
    (fun d h k => (new h k).1 ▸ yes (new h k).2) (fun d h k => (new h k).1 ▸ no (new h k).2) fun i r d h => ?_
  rcases added i r d h with rfl | ⟨r', h⟩
  · simp [runs]
  · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (a.added i r' d h); simp [keep d v e]
theorem Signed.moved (a : Signed C g w) (p : Played C g w) (p' : Played C g' w') (f' : Fine C w') (l' : Trailed C Γ' g' w') {x y}
    (h : Moved C g w x y g' w') : Signed C g' w' := by
  have f := f'.anti h.grows.1; have m := h.grows.2 f'
  have idle (h : Idle C g w g' w') : Signed C g' w' := a.same p f m h.events.1 h.events.2.1 h.2.2.2.2.2.2 h.2.2.1 (fun _ => h.2.1 ▸ rfl)
    fun i r d k => ⟨r, h.2.1 ▸ k⟩
  cases x with
  | oracle | corrupt | ideal => exact idle h
  | step s r x =>
    rcases y with _ | ⟨o, n⟩
    · exact idle h
    obtain ⟨-, log, core, marks, st, did⟩ := h
    obtain ⟨rest, did⟩ := did f'
    dsimp only at log marks did
    have pub : g'.log.pub = g.log.pub := log ▸ rfl
    have sub : g.log.events ⊆ g'.log.events := log ▸ List.subset_cons_self ..
    have new : .step s r x o (notes C.table.pk o) ∈ g'.log.events := log ▸ List.mem_cons_self
    have held (h : Holding w w' s (g.core s) (g'.core s)) (i) : (g'.core i).held.isSome = (g.core i).held.isSome := by
      by_cases n : i = s
      · exact n ▸ h.2
      · rw [core i n]
    have added {P : Digest → Prop} (h : ∀ d ∈ Mirror.later ((g'.core s).runs r), P d ∨ d ∈ Mirror.later ((g.core s).runs r)) (i r') :
        ∀ d ∈ Mirror.later ((g'.core i).runs r'), P d ∨ ∃ r'', d ∈ Mirror.later ((g.core i).runs r'') := fun d k => by
      by_cases n : i = s
      · subst n
        by_cases n : r' = r
        · exact (h d (n ▸ k)).imp id fun k => ⟨r, k⟩
        · exact .inr ⟨r', rest r' n ▸ k⟩
      · exact .inr ⟨r', core i n ▸ k⟩
    have same (h : Holding w w' s (g.core s) (g'.core s)) (i : w'.v.inner = w.v.inner) (e : g'.marks = g.marks)
        (k : ∀ d ∈ Mirror.later ((g'.core s).runs r), d ∈ Mirror.later ((g.core s).runs r)) : Signed C g' w' :=
      a.same p f m pub sub i e (held h) fun i r' d u => (added (P := fun _ => False) (fun d u => .inr (k d u)) i r' d u).resolve_left id
    have stage := (p.sits f s).stage r
    have seat := (p.seat s).1
    cases did with
    | signed h i _ k | refused h i _ k => exact same h i marks (k ▸ fun _ u => u)
    | dropped h i _ k | greeted h i _ _ k | joined h i _ k => exact same h i marks (k ▸ nofun)
    | weighed h i j k | listed h i j k => exact same h i marks (j ▸ k ▸ fun _ u => u)
    | @dealt o rid t x d e h j old k i _ all =>
      simp only [Marks.after, j, Marks.of, seat, old, and_true, Bool.decide_eq_true] at marks
      rw [j] at stage
      obtain ⟨y, u, rfl, -⟩ := stage
      obtain ⟨y', u', le⟩ := u.mono m
      refine a.read p f m pub sub i (marks ▸ rfl) (marks ▸ rfl) (held h) (fun b => ⟨_, s, r, y', u', old, marks ▸ b, ⟨_, _, _, new⟩, ?_⟩)
        (fun b => ⟨_, s, r, y', u', .inl ⟨old, by simp [marks, b]⟩⟩) (added (k ▸ nofun))
      exact l'.covered p' f' u' old (holds_mono sub (a.holder s b).1) new fun k c n e => all k (.inl (le.o ▸ c)) n (st.still ▸ le.o ▸ e)
    | @added o rid x t q e h j young k i _ all =>
      simp only [Marks.after, j, Marks.of, seat, young.not_gt, and_false, decide_false] at marks
      rw [j] at stage
      obtain ⟨y, u, rfl, -⟩ := stage
      obtain ⟨y', u', le⟩ := u.mono m
      exact a.read p f m pub sub i (marks ▸ rfl) (marks ▸ rfl) (held h) nofun
        (fun _ => ⟨_, s, r, y', u', .inr fun k c e => all k (le.o ▸ c) (st.still ▸ le.o ▸ e)⟩) (added (k ▸ fun d e => .inl (Option.some.inj e).symm))
    | @stored o rid view share v l t handle N bare full origin inner j k _ =>
      obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (a.added s r rid (j ▸ rfl))
      simp only [Marks.after, j, Marks.of, seat, e, Option.getD_some] at marks
      rw [j] at stage
      obtain ⟨⟨y, u, rfl, -⟩, young, -⟩ := stage
      have runs : g'.marks.runs = g.marks.runs := marks ▸ rfl
      have other (i) (n : i ≠ s) : g'.marks.holds i = g.marks.holds i := by simp [marks, n]
      refine a.grow p f m pub sub (runs ▸ inner.trans a.inner) (fun _ _ h => runs ▸ h) (fun i h => other i (by rintro rfl; simp [bare] at h))
        (fun i h => ?_) (fun i h c => ?_) (fun d h k => by simp [runs, h] at k) (fun d h k => by simp [runs, h] at k) fun i r' d h => ?_
      · have n : i ≠ s := by rintro rfl; simp [h] at full
        exact other i n ▸ a.bare i (core i n ▸ h)
      · obtain rfl : i = s := by_contra fun n => by simp [core i n, h] at c
        have mark : w'.v.inner rid = some b := inner ▸ a.inner ▸ e
        rw [show g'.marks.holds i = b by simp [marks], origin]
        cases b
        · exact ⟨rid, rfl, mark⟩
        obtain ⟨me, s', r', z, v, -, c, ⟨_, _, _, dealt⟩, covered⟩ := a.yes rid e
        obtain ⟨y', u', le⟩ := u.mono m
        obtain ⟨z', v', le'⟩ := v.mono m
        have same := u'.request (p'.inv.base f') f' v'
        obtain ⟨n, _, _, c₁, c₂, c₃⟩ := l'.joined _ _ _ u'.1 _ u'.2.1
        obtain ⟨n', _, _, d₁, d₂, d₃⟩ := l'.joined _ _ _ v'.1 _ v'.2.1
        obtain rfl : n = n' := by simpa [same.2] using f'.1.1 _ c₂ _ d₂ (c₃.symm.trans d₃)
        refine ⟨by rintro _ ⟨⟩; exact mark, .moved (holds_mono sub (a.holder _ c).1) (l'.asked _ _ _ v'.1) d₁ (sub dealt)
          (same.1 ▸ l'.asked _ _ _ u'.1) c₁ ⟨_, _, _, new, List.mem_cons_self⟩, ?_⟩
        rw [((p.inv.base f).runs _ _ _ u.1).seat, seat_new young, (u.request (p.inv.base f) f v).1]
        exact covered_mono sub pub covered
      · obtain ⟨r'', h⟩ := (added (P := fun _ => False) (k ▸ nofun) i r' d h).resolve_left id
        exact runs ▸ a.added i r'' d h
theorem stands_fits {x : Stage L} (h : Stands w s r x) : Mirror.Fits ((w.g s r).map trail) x := by
  cases x with
  | idle => trivial
  | greeted o tid n => obtain ⟨⟨y, u, rfl, rfl, rfl, a, b, -⟩, -⟩ := h; simp [Mirror.Fits, Option.mem_def.1 u, trail, a, b]
  | joined o rid => obtain ⟨y, ⟨u, a, -⟩, rfl, b, -⟩ := h; simp [Mirror.Fits, u, trail, a, b]
  | added o rid | weighed o rid view | listed o rid view =>
    obtain ⟨⟨y, ⟨u, a, -⟩, rfl, b, -⟩, c, -⟩ := h; simp [Mirror.Fits, u, trail, a, b, c]
theorem sane {v l e} (p : Played C g ⟨g.trace, v, l, e⟩) (f : Fine C ⟨g.trace, v, l, e⟩) (a : Trailed C Γ g ⟨g.trace, v, l, e⟩)
    (k : Signed C g ⟨g.trace, v, l, e⟩) : Mirror.Sane Γ ⟨g, v, l⟩ := by
  have b := p.inv.base f
  have back {i r y} (u : y ∈ Γ i r) : ∃ z, e i r = some z ∧ trail z = y := Option.map_eq_some_iff.1 ((a.ghost i r).symm.trans u)
  have forth {i r z} (u : e i r = some z) : trail z ∈ Γ i r := (a.ghost i r).trans (congrArg _ u)
  refine ⟨p.table ▸ p.seat, fun i st u => ?_, fun i u => ⟨k.bare i u, ((p.sits f i).bare u).1⟩, k.holds, k.holder, p.fallen, k.inner,
    fun e => (p.inv.log e).symm, a.once, a.noted, fun i r => a.ghost i r ▸ stands_fits ((p.sits f i).stage r), fun i r y u => ?_,
    fun i r i' r' d y u y' u' c c' => ?_, fun i r y u d c m => ?_, fun i r o d c old n h m => ?_, k.added, fun d m => ?_,
    fun i r y u c j n => ?_, fun h rid lo hi sender view m => ?_, fun i r y u old => ?_⟩
  · obtain ⟨⟨name, x, c, t⟩, -⟩ := (p.sits f i).held st u
    refine ⟨name, x, p.table ▸ c, ?_⟩
    dsimp only at t ⊢
    rw [p.handle, p.table]
    generalize Option.map _ _ = o at t
    cases o with
    | none => exact ⟨t.1, b.top, t.2⟩
    | some rid =>
      obtain ⟨pub, T, N, _, q, u, c₁, ⟨_, lists, ⟨x, c₂, rfl⟩, c₃, rfl⟩, ⟨tid, c₄, c₅, c₆⟩, c₇, c₈⟩ := t
      exact ⟨tid, q, u, x, lists, pub, T, N, c₄, c₇, c₅, c₆, c₂, c₃, c₁, c₈⟩
  · obtain ⟨z, c, rfl⟩ := back u
    have y := b.runs _ _ _ c
    exact ⟨y.seat, y.part, y.admits, p.held f c, y.names, p.table ▸ a.asked _ _ _ c⟩
  · obtain ⟨z, d₁, rfl⟩ := back u
    obtain ⟨z', d₂, rfl⟩ := back u'
    exact ⟨(At.request b f ⟨d₁, c, rfl⟩ ⟨d₂, c', rfl⟩).1, fun n => let x := At.unique b f ⟨d₁, c, n⟩ ⟨d₂, c', rfl⟩; ⟨x.1, x.2.1⟩⟩
  · obtain ⟨z, d₁, rfl⟩ := back u
    obtain ⟨me, s, r', y, v, old, h, -, covered⟩ := k.yes d m
    have same := (At.request b f ⟨d₁, c, rfl⟩ v).1
    refine ⟨?_, same ▸ covered, fun o => k.alike p f v ⟨d₁, c, rfl⟩ old o h⟩
    have := (k.holder s h).2
    rwa [(b.runs _ _ _ v.1).seat, seat_old (v.2.2 ▸ old), ← same] at this
  · have := (p.sits f i).stage r
    rw [c] at this
    obtain ⟨y, u, rfl, -, fresh, -⟩ := this
    obtain ⟨me, s, r', z, v, ⟨o, x⟩ | all⟩ := k.no d m
    · exact x (k.alike p f u v old o h)
    · have y₀ := b.runs _ _ _ u.1
      have same := (u.request b f v).1
      obtain ⟨s', r'', y', u', dealt⟩ := all y.o.me (same ▸ y₀.part.resolve_right fun n => old.not_ge n.1)
        (same ▸ y₀.seat ▸ fun c => n ((p.fallen i).1 c))
      simp [← (u.unique b f u').2.2, fresh] at dealt
  · obtain ⟨_ | _, m⟩ := Option.isSome_iff_exists.1 m
    · obtain ⟨_, s, r, y, u, -⟩ := k.no d m; exact ⟨s, r, _, forth u.1, u.2.1⟩
    · obtain ⟨_, s, r, y, u, -⟩ := k.yes d m; exact ⟨s, r, _, forth u.1, u.2.1⟩
  · obtain ⟨z, d₁, rfl⟩ := back u
    refine ⟨fun h m => ?_, (p.sits f i).tied r z d₁ c j n⟩
    obtain ⟨z', d₂, _, _, _, rfl, -⟩ := b.link i r j h m
    cases d₁.symm.trans d₂
    simp only [named, trail, apply_ite Label.ends]; rfl
  · obtain ⟨_, -, -, -, i, r, y, u, -, -, c, -⟩ := b.marks _ m
    exact ⟨i, r, _, forth u.1, u.2.2, u.2.1, c rfl⟩
  · obtain ⟨z, c, rfl⟩ := back u
    obtain ⟨h, k, a₁, a₂⟩ := (b.runs _ _ _ c).own
    rw [coinOf, if_pos (show z.o.me.val < 128 from old)] at a₁
    simp only [Vault.label, if_true, Option.some.injEq] at a₁
    subst a₁
    exact (b.marks _ ((p.inv.log _).1 a₂)).1.2 ▸ a₂
theorem ends_eval {Z α : Type} {V : Z → Type} (T : (z : Z) → V z) (p : Prog Z V α) : Ends T p (Hop.eval T p) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ⟨_, ih _⟩
  | ask z k ih => exact ih _
theorem Must.lawWith {Q α σ : Type} {R : Q → Type} {H : Host R σ} {h : (x : Q) → σ → R x × σ} (w : ∀ x s, H x s (h x s).1 (h x s).2)
    {p : Prog Q R α} {P : α → σ → Prop} {s : σ} (m : Must H p P s) : ∀ r ∈ (lawWith (fun x s => .pure (h x s)) p s).support, P r.1 r.2 := by
  induction p generalizing s with
  | ret a => intro r e; cases (PMF.mem_support_pure_iff ..).1 e; exact m
  | draw q k ih => intro r e; obtain ⟨b, -, e⟩ := (PMF.mem_support_bind_iff ..).1 e; exact ih b (m b) r e
  | ask x k ih =>
    intro r e; obtain ⟨y, u, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    cases (PMF.mem_support_pure_iff ..).1 u; exact ih _ (m _ _ (w x s)) r e
theorem guarded : Mirror.Guarded := by
  intro E L kem F T O hL
  refine ⟨fun Γ s => ∃ h t e, Played ⟨F, T, h, t⟩ s.g ⟨s.g.trace, s.v, s.l, e⟩ ∧ (Fine ⟨F, T, h, t⟩ ⟨s.g.trace, s.v, s.l, e⟩ →
    Trailed ⟨F, T, h, t⟩ Γ s.g ⟨s.g.trace, s.v, s.l, e⟩ ∧ Signed ⟨F, T, h, t⟩ s.g ⟨s.g.trace, s.v, s.l, e⟩), fun s a => ?_, ?_, ?_⟩
  · obtain ⟨x, core⟩ := a.core
    have quiet {i r x o n} (u : .step i r x o n ∈ s.g.log.events) : False := nomatch a.log _ u
    have blank : Blank s.v s.l := ⟨a.ring.2, a.pairs, ⟨a.names.1, a.names.2.1, a.names.2.2.1⟩,
      fun e => ⟨a.events.1 e, fun m => (a.ledger _ m).elim (fun ⟨_, u, e⟩ => by cases e; exact u) nofun⟩,
      fun e m => (a.ledger e m).imp (fun ⟨y, u, e⟩ => let ⟨k, x, c⟩ := a.asked y u; ⟨k, x, c ▸ e⟩) fun ⟨i, _, e⟩ => ⟨i, e⟩⟩
    refine ⟨_, _, _, blank.played (C := ⟨F, T, s.g.handle, s.g.log.pub.1⟩) (a.trace ▸ List.mem_cons_self) rfl rfl core a.fallen, fun _ =>
      ⟨⟨fun _ _ => rfl, fun _ _ _ _ ⟨_, _, u⟩ => (quiet u).elim, fun _ _ _ _ _ _ u => (quiet u).elim, nofun, nofun⟩, ?_, ?_, ?_,
        a.marks ▸ a.names.2.2.2, a.marks ▸ nofun, a.marks ▸ nofun, core ▸ nofun⟩⟩
    · simp +contextual [core, a.marks, Marks.start, AfterKeygen.machines, cores]
    · simp +contextual [core, a.marks, Marks.start, AfterKeygen.machines, cores, a.names.2.2.1, Vault.Inner]
    · rintro ⟨c, j⟩ h
      obtain rfl : c = 0 := by simpa [a.marks, Marks.start] using h
      exact ⟨.dealt j, .inl rfl⟩
  · rintro Γ s ⟨h, t, e, p, a⟩ calm
    have f : Fine ⟨F, T, h, t⟩ ⟨s.g.trace, s.v, s.l, e⟩ := ⟨p.handle ▸ calm.1, calm.2⟩
    exact sane p f (a f).1 (a f).2
  · rintro Γ s x ⟨h, t, e, p, a⟩ _ m
    obtain ⟨r, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨e', p', moved⟩ := (plays hL _ p x).lawWith (h := Mirror.beneath F T O) (by
      rintro (y | y) z
      · exact (ends_map ..).2 ⟨_, ends_eval .., rfl⟩
      · rfl) r m'
    have next (f : Fine _ _) := (a (f.anti moved.grows.1)).1.moved p f moved
    exact ⟨⟨h, t, e', p', fun f => ⟨next f, (a (f.anti moved.grows.1)).2.moved p p' f (next f) moved⟩⟩, fun calm =>
      have f : Fine ⟨F, T, h, t⟩ ⟨r.1.2.trace, r.2.1, r.2.2, e'⟩ := ⟨p'.handle ▸ calm.1, calm.2⟩
      (a (f.anti moved.grows.1)).1.grows (next f) (moved.grows.2 f)⟩
end Graupel.Reshare.Moves.Sound
