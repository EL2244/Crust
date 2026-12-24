import LargeTables.Proof.Engine.Luck.Mean
import LargeTables.Proof.Engine.Facts.Clean

/-! Runs that have taken their last slice stay as they are. -/
noncomputable section
namespace LargeTables.Engine.Luck
open Finset Function Classical Common Setting
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {η : ℝ} {s s' : Pub G} {d : Draw G}

/-- What a later state of a run keeps. -/
structure Kept (p p' : Past G) : Prop where
  fixed : p'.L.prog = p.L.prog ∧ p'.L.rid = p.L.rid ∧ p'.L.priv = p.L.priv ∧ p'.L.given = p.L.given
  taken : p.L.taken ≤ p'.L.taken
  late : p.L.prog.depth ≤ p.L.taken → p'.L.slices = p.L.slices ∧ p'.L.note = p.L.note
  fake : p'.fake = p.fake
theorem Kept.refl (p : Past G) : Kept p p := ⟨⟨rfl, rfl, rfl, rfl⟩, le_rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩
theorem Took.kept {i n p p'} (h : Took i n p p' d) : Kept p p' :=
  ⟨⟨h.fixed.1, h.fixed.2.1, h.fixed.2.2.1, h.fixed.2.2.2.1⟩, by have := h.fixed.2.2.2.2; omega, h.late, h.fake⟩
theorem Low.clash (h : Low X s s' d) (c : s.clash) : s'.clash := by
  cases d; exacts [h.2.2.2 c, h.2.2.2.2 (.inl c), h.2.2.2 (.inl c), h.2.2.2 c]
theorem High.early (h : High C s s' d) (c : s.early) : s'.early := by
  cases h with
  | same _ _ e => exact e.2 c
  | start _ _ _ _ _ _ _ e => exact e.2 c
  | took _ _ _ _ _ _ _ _ _ _ e => exact e.2 (.inl c)
theorem good_prog (g : Given G C C' X η) (b : Base C X s) {j n p a} (h : s.runs j n = some (p, a)) : p.L.prog.Good ∧ p.L.prog.load ≤ η := by
  obtain ⟨x, y, hx, e, -⟩ := (b.runs _ _ _ _ h).named
  exact e ▸ ⟨(g.profile x y hx).1, (g.profile x y hx).2.2⟩

/-- A run of the state before goes on. -/
theorem High.forward (h : High C s s' d) (b : Base C X s) {j n p a} (e : s.runs j n = some (p, a)) : ∃ p' a', s'.runs j n = some (p', a') ∧ Kept p p' := by
  cases h with
  | same _ r =>
    have := r j n; rw [e] at this
    obtain ⟨⟨p', a'⟩, u, v⟩ := Option.map_eq_some_iff.1 this
    obtain rfl : p' = p := v
    exact ⟨p', a', u, .refl _⟩
  | start i q h₁ _ _ _ r =>
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 h₁
    rcases put_cases s.runs i (s.salts.count i) (some (q, .live)) j n with ⟨rfl, rfl, -⟩ | ⟨-, u⟩
    · cases e.symm.trans (b.free hg)
    · exact ⟨p, a, by rw [r, u, e], .refl _⟩
  | took i m q q' a' hq t _ _ r =>
    rcases put_cases s.runs i m (some (q', a')) j n with ⟨rfl, rfl, u⟩ | ⟨-, u⟩
    · cases e.symm.trans hq; exact ⟨q', a', by rw [r, u], t.kept⟩
    · exact ⟨p, a, by rw [r, u, e], .refl _⟩
/-- A run of the state after is new, has taken a reply, or is as it was. -/
theorem High.back (h : High C s s' d) {j n p' a'} (e : s'.runs j n = some (p', a')) :
    p'.L.taken = 0 ∨ (∃ a, s.runs j n = some (p', a)) ∨ ∃ p, s.runs j n = some (p, .live) ∧ Took j n p p' d ∧
      (s'.early ↔ s.early ∨ (p'.L.taken = p.L.prog.depth ∧ s'.Early C p.L.rid)) := by
  cases h with
  | same _ r =>
    have := (r j n).symm; rw [e] at this
    obtain ⟨⟨p, a⟩, u, v⟩ := Option.map_eq_some_iff.1 this
    obtain rfl : p = p' := v
    exact .inr (.inl ⟨a, u⟩)
  | start i q _ h₂ _ _ r =>
    rcases put_cases s.runs i (s.salts.count i) (some (q, .live)) j n with ⟨-, -, u⟩ | ⟨-, u⟩
    · rw [r, u] at e; cases e; exact .inl h₂
    · exact .inr (.inl ⟨a', by rw [← u, ← r, e]⟩)
  | took i m q q' a hq t _ _ r k =>
    rcases put_cases s.runs i m (some (q', a)) j n with ⟨rfl, rfl, u⟩ | ⟨-, u⟩
    · rw [r, u] at e; cases e; exact .inr (.inr ⟨q, hq, t, k⟩)
    · exact .inr (.inl ⟨a', by rw [← u, ← r, e]⟩)
theorem High.past (h : High C s s' d) (b : Base C X s) (c : Clean s') {rid j p} (e : s.past rid j = some p) : ∃ p', s'.past rid j = some p' ∧ Kept p p' := by
  have r := b.past_rid e
  obtain ⟨n, a, -, y⟩ := past_iff.1 e
  obtain ⟨p', a', v, k⟩ := h.forward b y
  exact ⟨p', by rw [← r, ← k.fixed.2.1]; exact c.past v, k⟩

variable (C) in
/-- All honest parties have taken their last slice on the name. -/
def Frozen (s : Pub G) (rid : G.Dg) : Prop := ∀ l ∉ C, ∃ p, s.past rid l = some p ∧ p.L.prog.depth ≤ p.L.taken
theorem High.frozen (h : High C s s' d) (b : Base C X s) (c : Clean s') {rid} (f : Frozen C s rid) : Frozen C s' rid := fun l hl =>
  let ⟨_, e, t⟩ := f l hl; let ⟨p', e', k⟩ := h.past b c e; ⟨p', e', k.fixed.1 ▸ t.trans k.taken⟩
/-- A run that has taken its last slice had it before, or took it in this step. -/
theorem High.late (g : Given G C C' X η) (h : High C s s' d) (b' : Base C X s') (c : Clean s) {rid j p'} (e : s'.past rid j = some p')
    (t : p'.L.prog.depth ≤ p'.L.taken) : (∃ p, s.past rid j = some p ∧ p.L.prog.depth ≤ p.L.taken) ∨
      ∃ n p, s.runs j n = some (p, .live) ∧ p.L.rid = rid ∧ d = .note j n p'.L.note ∧ (s'.Early C rid → s'.early) := by
  have r := b'.past_rid e
  obtain ⟨n, a, -, y⟩ := past_iff.1 e
  have two := (good_prog g b' y).1.depth
  rcases h.back y with z | ⟨a, u⟩ | ⟨p, u, k, v⟩
  · omega
  · exact .inl ⟨p', r ▸ c.past u, t⟩
  · have f := k.fixed
    have r' : p.L.rid = rid := f.2.1.symm.trans r
    by_cases w : p.L.prog.depth ≤ p.L.taken
    · exact .inl ⟨p, r' ▸ c.past u, w⟩
    · have w' : p'.L.taken = p.L.prog.depth := by have := f.2.2.2.2; rw [f.1] at t; omega
      exact .inr ⟨n, p, u, r', k.note w', fun x => v.2 (.inr ⟨w', r' ▸ x⟩)⟩
/-- The flag rises at a note only. -/
theorem High.early_iff (h : High C s s' d) (e : s'.early) : s.early ∨ ∃ i n p p' a, s.runs i n = some (p, .live) ∧ s'.runs i n = some (p', a) ∧
    Took i n p p' d ∧ p'.L.taken = p.L.prog.depth ∧ s'.Early C p.L.rid := by
  cases h with
  | same _ _ k => exact .inl (k.1 e)
  | start _ _ _ _ _ _ _ k => exact .inl (k.1 e)
  | took i n p p' a u t _ _ r k => exact (k.1 e).imp_right fun v => ⟨i, n, p, p', a, u, by rw [r, put_self], t, v⟩
/-- A note is drawn in a step of this run. -/
theorem High.noted (h : High C s s' d) {i n a} (e : d = .note i n a) : ∃ p p' b, s.runs i n = some (p, .live) ∧ s'.runs i n = some (p', b) ∧
    Took i n p p' d ∧ p'.L.taken = p.L.prog.depth := by
  cases h with
  | same _ _ _ k => exact absurd e (k _ _ _)
  | start _ _ _ _ _ _ _ _ k => exact absurd e (k _ _ _)
  | took i' n' p p' b u t _ _ r =>
    have w := t.noted _ _ _ e
    cases e.symm.trans (t.note w)
    exact ⟨p, p', b, u, by rw [r, put_self], t, w⟩

end LargeTables.Engine.Luck
