import RobustTools.Proof.BatchToTurnsCommit
/-! Each call keeps the invariant. -/
noncomputable section
namespace RobustTools.Proof.Batch.Turns
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching}
  {m : E.Mem} {s : Hy E} {h : E.Sim} {R : G.Real} {a : Aux G} {T T₀ : Tape G} {tb : Tb₁ E} {i : G.H} {n : ℕ} {u : Course G}

theorem Moves.phase {p : Phase} (past : Past u.phase → Past p) (locked : Locked u.phase → Locked p) (dead : u.phase = .dead → p = .dead) :
    Moves u { u with phase := p } := ⟨rfl, rfl, fun z => ⟨rfl, past z⟩, locked, dead⟩

theorem open_good (f : Fine E X M) (k : Turn X M m s.sim R a T) (g : Grows T.tab T₀.tab) (odd : ¬ s.odd) (e : m.runs i n = some u)
    (p : u.phase = .live ∨ u.phase = .closing ∨ u.phase = .failed) {sums r}
    (hr : r ∈ (lawWith (below X M) ((hyb X M up₁ drawn).shows m.runs sums i n u s) (((R, T₀), a), tb)).support) :
    Good X M { m.put i n { u with phase := .dead } with tally := { m.tally with freed := update m.tally.freed (u.view.rid, true) True } }
      r.1.2 r.2.1 := by
  by_cases ok : r.1.2.flag
  · exact .inl ok
  obtain ⟨-, x, hx, -, e₂, e₃, sane, e₄⟩ := mem_done hr
  obtain ⟨y, hy, hx⟩ := mem_lawWith_seq.1 hx
  obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hx
  have nl : ¬ Locked u.phase := by rintro (z | z) <;> rcases p with p | p | p <;> cases p.symm.trans z
  have nr : u.phase ≠ .ready := fun z => nl (.inr z)
  have jd : Joined u.phase := by rcases p with p | p | p <;> rw [p] <;> exact ⟨nofun, nofun⟩
  have all := k.book.allIn f k.link e nl (k.book.joined _ _ _ e jd)
  have main : ¬ y.1.2 ∧ y.2.1.1 = (R, T₀) ∧ Link E X M m.runs y.1.1 R y.2.1.2 T ∧ y.1.1.world u.view.rid ≠ none ∧
      y.1.1.verdict = s.sim.verdict ∧ y.1.1.shown = s.sim.shown ∧ ∀ rid, rid ≠ u.view.rid → y.1.1.world rid = s.sim.world rid := by
    obtain ⟨⟨o, st, tb'⟩, ho, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨o₁, o₂⟩ := mem_track ho
    rw [if_pos all] at o₁
    dsimp only at o₁ o₂ hy
    subst o₁ o₂
    by_cases w : s.sim.world u.view.rid = none
    · obtain ⟨r₁, t, r₂, -⟩ := mem_spoils w (fun z => (k.link.spoiled _).1 z w) all k.link.known (k.link.isSome e nr) hy
      rw [r₁, r₂]
      refine ⟨id, rfl, k.link.spoil f e w (fun l n' u' b q => k.book.unready f k.link e nl b q) (fun l hl => ?_) t, by simp [spoilt], rfl, rfl,
        fun rid q => update_of_ne q _ _⟩
      obtain ⟨n', u', b, q, -⟩ := k.book.course k.link e (k.book.joined _ _ _ e jd l hl)
      exact ⟨n', u', b, q⟩
    · rw [Option.elim_some, spoilsH, if_pos w] at hy
      obtain rfl := mem_lawWith_pure.1 hy
      exact ⟨id, rfl, k.link, w, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇⟩ := main
  have st : b.2 = y.2 := (mem_lawWith_sample.1 hb).2
  have mv : Moves u { u with phase := .dead } := .phase (fun _ => ⟨⟨nofun, nofun⟩, nofun⟩) (fun z => absurd z nl) fun _ => rfl
  have dead : Dead (m.put i n { u with phase := .dead }).runs u.view.rid := ⟨i, n, _, Plain.put_self .., rfl, rfl⟩
  have fl := k.book.filed e
  have w := k.why.mem f k.link.sane (onward e mv) (m' := m.put i n { u with phase := .dead }) fun _ _ => id
  dsimp only [shownH] at e₂ e₃ sane e₄
  rw [st] at e₂ e₃ sane
  rw [y₂] at e₃ sane
  refine .inr ⟨fun q => ?_, T₀, ?_, by rw [e₂, y₂]; exact .refl _⟩
  · rcases e₄.1 q with q | q | q | q
    exacts [odd q, y₁ q, q (y₃.behind e nr), q (k.link.lone f e)]
  rw [e₂, e₃, y₂]
  have lk := ((y₃.good y.2.1.2.good y.1.1.verdict (update y.1.1.shown u.view.rid (some b.1))).seen (sane ok) g)
  refine ⟨lk.phase e rfl rfl ((lk.tied _ _ _ e).phase nr ⟨nofun, nofun, nofun⟩ (fun _ => jd) (fun _ => y₄) (by rintro (z | z | z) <;> cases z)),
    (k.book.put (onward e mv) ⟨(by rintro (z | z | z) <;> cases z), fun _ => fl.joined jd, (by rintro (z | z) <;> cases z), nofun, fl.noted⟩).free dead,
    fun rid g q => y₅ ▸ w.tight rid g q, fun rid v ok q => ?_, fun rid q => ?_, fun rid q => ?_⟩
  · obtain ⟨x, P, ne, all, z⟩ := w.verdict rid v ok (y₅ ▸ q)
    refine ⟨x, P, ne, all, fun y => z ?_⟩
    rwa [← y₇ rid fun d => y₄ (d ▸ y)]
  · by_cases d : rid = u.view.rid
    · subst d; exact ⟨.inl dead, .inl (by simp [seen])⟩
    · obtain ⟨x, z⟩ := w.world rid (y₇ rid d ▸ q)
      exact ⟨y₅ ▸ x, by simpa only [seen, update_of_ne d, y₅, y₆] using z⟩
  · by_cases d : rid = u.view.rid
    · subst d; exact ⟨y₄, dead⟩
    · obtain ⟨x, z⟩ := w.shown rid (by simpa only [seen, update_of_ne d, y₆] using q)
      exact ⟨y₇ rid d ▸ x, z⟩

/-- When all notes have opened under strict locks, the batch is not spoiled and its verdict is a pass. -/
theorem ready_turn (f : Fine E X M) (k : Turn X M m h R a T) (e : m.runs i n = some u) (p : u.phase = .locked)
    (test : ∀ l ∈ u.req.prog.preparers, ∀ y, m.locks.noted (u.view.rid, true) l = some (y, u.notes l) → m.locks.locked (u.view.rid, true) l) :
    (∀ l ∈ honest u.req.prog, m.locks.locked (u.view.rid, true) l) ∧ h.world u.view.rid = none ∧ h.verdict u.view.rid = some (u.view, True) := by
  obtain ⟨seats, tight⟩ := k.book.locked _ _ _ e (.inl p)
  have len := (k.link.tied _ _ _ e).shut (.inr (.inl p))
  have one : 1 ≤ u.view.len := len ▸ one_le_last (k.link.shape f e).1
  have locked (l) (hl : l ∈ honest u.req.prog) : m.locks.locked (u.view.rid, true) l := by
    obtain ⟨n', u', b, q, -, z⟩ := k.book.course k.link e (seats l hl)
    have v := k.link.view b e (z _ rfl).1
    obtain ⟨y, y₁, y₂⟩ := Option.map_eq_some_iff.1 (k.book.noted _ _ _ b (v ▸ one))
    exact test l (mem_sdiff.1 hl).1 y.1 (by rw [← q, y₁, ← k.link.notes b e v (v ▸ one), ← y₂])
  have alive : ¬ Dead m.runs u.view.rid := fun ⟨l, n', u', b, q, d⟩ => by
    obtain ⟨n'', u'', b', z, y⟩ := k.book.lock _ _ (locked l (k.link.req b e q ▸ (k.link.tied _ _ _ b).mem))
    obtain ⟨-, rfl⟩ := k.link.one f b' b ((Prod.mk.inj z).1.trans q.symm)
    rcases y with y | y <;> cases d.symm.trans y
  obtain ⟨v, x, -⟩ := (k.why.tight _ _ (tight.resolve_right fun z => alive (k.book.freed _ z).2)).resolve_right alive
  obtain ⟨rfl, -⟩ := k.why.past f k.link e x
  refine ⟨locked, by_contra fun w => ?_, x⟩
  obtain ⟨v, ok, y, z⟩ := (k.why.world _ w).1.resolve_left alive
  rw [x] at y
  cases y
  exact z trivial

theorem mem_latch {x : E.locks.Act} {P : x.Ans × E.locks.State → Prop} (hp : Common.Leaves P (Locking.steps True x m.locks)) {st : RS G × Tb₁ E} {r}
    (hr : r ∈ (lawWith (below X M) (latches hash₁ True m x) st).support) : r.2.1 = st.1 ∧ ∃ v, r.1.2 = { m with locks := v } ∧ P (r.1.1, v) := by
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  exact ⟨(mem_aside _ _ (fun x => mem_hash₁ _) hy :), _, rfl, ToIdeal.leaves_via hp _ _ _ y hy⟩

theorem leaves_map {Q α β : Type} {V : Q → Type} {P : β → Prop} (φ : α → β) (p : Prog Q V α) (hp : ∀ b, P (φ b)) : Common.Leaves P (φ <$> p) := by
  induction p with
  | ret b => exact hp b
  | draw d k ih => exact ih
  | ask x k ih => exact ih

theorem leaves_test (t : E.commits.State) (κ l) : Common.Leaves (fun r => (r.2 = t ∨ ∃ x, t.seat κ i = some x ∧ r.2 = t.put κ i { x with listed := True }) ∧
    (r.1 = some True → ∃ x, t.seat κ i = some x ∧ t.May κ x)) (t.test κ True i l) := by
  unfold Committing.State.test
  split
  · rename_i e
    split
    · split_ifs
      · exact leaves_map _ _ fun _ => ⟨.inr ⟨_, e, rfl⟩, fun z => ⟨_, e, (of_eq_true (Option.some.inj z)).2 trivial⟩⟩
      · exact ⟨.inl rfl, nofun⟩
    · exact ⟨.inl rfl, nofun⟩
  · exact ⟨.inl rfl, nofun⟩

/-- A pass means that all honest preparers have a seat. -/
theorem Book.passed (b : Book X m) (k : Link E X M m.runs h R a T) (e : m.runs i n = some u) {g x} (q : m.tally.seat (u.view.rid, g) i = some x)
    (may : m.tally.May (u.view.rid, g) x) : (∀ l ∈ honest u.req.prog, m.tally.seat (u.view.rid, g) l ≠ none) ∧
      (m.tally.tight (u.view.rid, g) ∨ m.tally.freed (u.view.rid, g.isSome)) := by
  obtain ⟨full, n', u', e', r, fr, -⟩ := b.seat _ _ _ q
  rw [k.req e' e r] at fr
  refine ⟨fun l hl => ?_, (may.2.imp (fun z => by rwa [fr] at z) (·.1)).symm⟩
  by_cases d : l = i
  · rw [d, q]; nofun
  · exact full may.1 l (by simpa [fr, frameOf, frame, d] using hl)

end RobustTools.Proof.Batch.Turns
