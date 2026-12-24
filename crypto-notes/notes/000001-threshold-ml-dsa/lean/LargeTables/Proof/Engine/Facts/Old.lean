import LargeTables.Proof.Engine.Facts.Clean

/-! What holds of one entry of the log, and stays. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting Peeks
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {s s' t z : Pub G} {τ τ' : Log G}

variable (G) in
abbrev Entry := (q : Peek G) × q.Ans
def OldWho (z : Pub G) (e : Entry G) : Prop := ∀ j p S, e.1.who = some (j, p, S) → S.runs j = some p ∧ S.Before z p.L.rid ∧ (z.Good → S.good)
def OldTest (z : Pub G) (e : Entry G) : Prop := ∀ j p S r, e.1 = .test j p S r →
  ∃ n q a, z.run p.L.rid j = some n ∧ z.runs j n = some (q, a) ∧ (a ≠ .live ∨ p.L.taken < q.L.taken)
def OldFirst (z : Pub G) (e : Entry G) : Prop := ∀ Pr S y m, e = ⟨.first Pr S y, m⟩ → ∃ j p, S.runs j = some p ∧ p.L.prog = Pr ∧
  p.L.taken = p.L.levels + 4 ∧ S.Before z p.L.rid ∧ z.first p.L.rid = some p.L.now ∧ z.made p.L.now = m
/-- One step between two states with no clash. -/
structure Move (C : Finset G.H) (X : G.Profile) (s s' : Pub G) : Prop where
  base : Base C X s
  base' : Base C X s'
  clean : Clean s
  clean' : Clean s'
  later : Later s s'
  goes : Goes s s'
  made : ∀ rid g, s.first rid = some g → s.made g = none → s'.made g = none

theorem Base.past (h : Base C X s) {rid j p} (e : s.past rid j = some p) : ∃ n a, s.runs j n = some (p, a) ∧ RunBase C X s j n p a :=
  let ⟨n, a, _, y⟩ := past_iff.1 e; ⟨n, a, y, h.runs _ _ _ _ y⟩
theorem Clean.first_inj (h : Clean s) (b : Base C X s) {rid rid' g} (u : s.first rid = some g) (v : s.first rid' = some g) : rid = rid' := by
  obtain ⟨j, n, p, a₁, rfl, a₃⟩ := h.first _ _ u; obtain ⟨j', n', p', b₁, rfl, b₃⟩ := h.first _ _ v
  have r := b.runs _ _ _ _ a₁; have r' := b.runs _ _ _ _ b₁
  exact (views h.apart r r' _ _ r.shaped.trail.ge r'.shaped.trail.ge (by rw [← r.shaped.now, ← r'.shaped.now, a₃, b₃])).2.1
theorem Step.move {c r} (k : Step C C' X s τ c r s' τ') (b : Base C X s) (h : Clean s) (w : ¬ s'.clash) : Move C X s s' := by
  have h' := k.clean b h w; obtain ⟨b', go⟩ := k.base b; have g := k.grows
  refine ⟨b, b', h, h', g, go, fun rid d u v => ?_⟩
  cases k with
  | start i x priv y rid m p s₁ _ _ _ a _ e => subst e; exact v
  | stopped i n e p b s₁ _ _ _ k => rw [k.frame]; exact v
  | sent i n e p b L s₁ m s₂ _ _ _ k _ e => subst e; rw [k.frame]; exact v
  | later i n e p b L s₁ s₂ r _ _ _ k _ e => subst e; rw [k.frame]; exact v
  | first i n e p b L s₁ s₂ m r _ _ _ k _ e f =>
    subst e; rw [k.frame] at h' b' g f ⊢
    change update s.made L.now ((s.made L.now).or m) d = none
    rw [update_of_ne, v]
    rintro rfl
    obtain rfl := h'.first_inj b' (g.first _ _ u) (rid' := L.rid) (show update s.first L.rid (some L.now) L.rid = _ from update_self ..)
    cases (show s.first L.rid = none from f).symm.trans u
  | _ => exact v
theorem Move.before (m : Move C X s s') {S : Snap G} {rid} (h : S.Before s rid) : S.Before s' rid := fun l p e => by
  obtain ⟨p', a, b, c, d⟩ := h l p e
  obtain ⟨p'', u, v⟩ := m.goes.past m.base m.clean' a
  obtain ⟨n, _, -, r⟩ := m.base.past a
  have := Past.Le.trans ⟨b, c⟩ v
  exact ⟨p'', u, this.1, this.2, d.trans (m.later.snap_known r.known v.prog)⟩
theorem Move.who (m : Move C X s s') {e} (h : OldWho s e) : OldWho s' e := fun j p S w =>
  let ⟨a, b, c⟩ := h j p S w; ⟨a, m.before b, fun g => c (m.later.good g)⟩
theorem Move.test (m : Move C X s s') {e} (h : OldTest s e) : OldTest s' e := fun j p S r w => by
  obtain ⟨n, q, a, u, v, c⟩ := h j p S r w
  obtain ⟨q', a', v', le, st, -⟩ := m.goes.runs _ _ _ _ v
  have : q.L.rid = p.L.rid := m.base.past_rid (past_iff.2 ⟨n, a, u, v⟩)
  refine ⟨n, q', a', by rw [← this, le.rid]; exact m.clean'.named _ _ _ _ v', v', c.imp (fun x => (st x).2 ▸ x) fun x => x.trans_le le.1⟩
theorem Move.first (m : Move C X s s') {e} (h : OldFirst s e) : OldFirst s' e := fun Pr S y o w => by
  obtain ⟨j, p, a₁, a₂, a₃, a₄, a₅, a₆⟩ := h Pr S y o w
  refine ⟨j, p, a₁, a₂, a₃, m.before a₄, m.later.first _ _ a₅, ?_⟩
  cases o with
  | none => exact m.made _ _ a₅ a₆
  | some o => exact m.later.made _ _ a₆
/-- A snapshot of the runs as they stand. -/
theorem snap_now (b : Base C X z) (h : Clean z) (e₁ : t.past = z.past) (e₂ : t.known = z.known) {j n p a} (hp : z.runs j n = some (p, a)) :
    (t.snap p).runs j = some p ∧ (t.snap p).Before z p.L.rid := by
  refine ⟨by simp only [Pub.snap, e₁]; exact h.past hp, fun l q e => ?_⟩
  simp only [Pub.snap, e₁] at e
  obtain ⟨m, c, u, r⟩ := b.past e
  refine ⟨q, e, le_rfl, r.shaped.self, ?_⟩
  simp only [Pub.snap, e₂, same_prog h.apart r (b.runs _ _ _ _ hp) (b.past_rid e)]
theorem Snap.Before.rid {S : Snap G} {rid} (h : S.Before z rid) (b : Base C X z) {l q} (e : S.runs l = some q) : q.L.rid = rid := by
  obtain ⟨q', u, -, v, -⟩ := h l q e; rw [v]; exact b.past_rid (p := q') u

/-- An earlier entry and a later one. -/
structure Rel (e e' : Entry G) : Prop where
  once : ∀ j p S p' S', p.L.rid = p'.L.rid → p.L.taken = p'.L.taken →
    ¬ ((e.1 = .send j p S ∧ e'.1 = .send j p' S') ∨ (∃ r r', e.1 = .test j p S r ∧ e'.1 = .test j p' S' r'))
  first : ∀ Pr S y Pr' S' y' j p l p', e.1 = .first Pr S y → e'.1 = .first Pr' S' y' → S.runs j = some p → S'.runs l = some p' → p.L.rid ≠ p'.L.rid
  grow : ∀ j p S j' p' S', e.1.who = some (j, p, S) → e'.1.who = some (j', p', S') → p.L.rid = p'.L.rid → ∀ l, ∀ q ∈ S.runs l, ∃ q' ∈ S'.runs l, q.L.taken ≤ q'.L.taken
theorem grow_now {e e' : Entry G} (h : OldWho z e) (e₁ : t.past = z.past) {i p₁} (w : e'.1.who = some (i, p₁, t.snap p₁)) :
    ∀ j p S j' p' S', e.1.who = some (j, p, S) → e'.1.who = some (j', p', S') → p.L.rid = p'.L.rid → ∀ l, ∀ q ∈ S.runs l, ∃ q' ∈ S'.runs l, q.L.taken ≤ q'.L.taken := by
  intro j p S j' p' S' u v r l q hq
  cases w.symm.trans v
  obtain ⟨q', a, b, -⟩ := (h j p S u).2.1 l q hq
  exact ⟨q', by simp only [Pub.snap, e₁, ← r]; exact a, b⟩
theorem rel_send {e : Entry G} (h : OldWho z e) (e₁ : t.past = z.past) {i p m} (ne : ∀ q S, e.1 = .send i q S → q.L.rid = p.L.rid → q.L.taken ≠ p.L.taken) :
    Rel e ⟨.send i p (t.snap p), m⟩ :=
  ⟨fun j q S p' S' a b => (by rintro (⟨u, v⟩ | ⟨_, _, -, v⟩) <;> cases v; exact ne q S u a b), fun _ _ _ _ _ _ _ _ _ _ _ v => (by cases v), grow_now h e₁ rfl⟩
theorem rel_test {e : Entry G} (h : OldWho s e) (h' : OldTest s e) (c : Clean s) {i n p r b} (hp : s.runs i n = some (p, .live)) :
    Rel e ⟨.test i p (s.snap p) r, b⟩ := by
  refine ⟨fun j q S p' S' a b => ?_, fun _ _ _ _ _ _ _ _ _ _ _ v => (by cases v), grow_now h rfl rfl⟩
  rintro (⟨u, v⟩ | ⟨_, _, u, v⟩) <;> cases v
  obtain ⟨n', q', a', x, y, w⟩ := h' _ _ _ _ u
  rw [a, c.named _ _ _ _ hp] at x; cases x; cases hp.symm.trans y
  exact w.elim (· rfl) fun w => by omega
theorem rel_result {e : Entry G} (h : OldWho z e) (e₁ : t.past = z.past) {i p o r} : Rel e ⟨.result i p (t.snap p) o, r⟩ :=
  ⟨fun j q S p' S' a b => (by rintro (⟨u, v⟩ | ⟨_, _, -, v⟩) <;> cases v), fun _ _ _ _ _ _ _ _ _ _ _ v => (by cases v), grow_now h e₁ rfl⟩
theorem rel_first {e : Entry G} {Pr S y m} (h : ∀ Pr₀ S₀ y₀ j p l p', e.1 = .first Pr₀ S₀ y₀ → S₀.runs j = some p → S.runs l = some p' → p.L.rid ≠ p'.L.rid) :
    Rel e ⟨.first Pr S y, m⟩ :=
  ⟨fun j q S p' S' a b => (by rintro (⟨u, v⟩ | ⟨_, _, -, v⟩) <;> cases v), fun _ _ _ _ _ _ _ _ _ _ u v => (by cases v; exact h _ _ _ _ _ _ _ u),
    fun _ _ _ _ _ _ _ v => (by cases v)⟩
theorem pairwise_snoc {e' : Entry G} (h : τ.Pairwise Rel) (k : ∀ e ∈ τ, Rel e e') : (τ ++ [e']).Pairwise Rel :=
  List.pairwise_append.2 ⟨h, List.pairwise_singleton _ _, fun e he _ x => List.mem_singleton.1 x ▸ k e he⟩

end LargeTables.Engine
