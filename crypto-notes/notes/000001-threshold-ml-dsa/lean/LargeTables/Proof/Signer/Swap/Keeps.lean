import LargeTables.Proof.Signer.Swap.Walk

/-! # The response first: what the early game keeps -/
noncomputable section
namespace LargeTables.Signer.Swap
open MoulinTables MoulinTables.Swap
open Common Common.KeyOnly Function Classical
open MoulinCores (Chal bits smoothFactor Good redraw redraw_redraw redraw_comm one_le_smoothFactor)
open scoped ENNReal
variable {F : Form} {p : Profile} {N : Counts} {ball : Seed → Out} {k : Public} {u : Early F p} {μ : PMF (Name → Vec 5 Fq)}

/-- What the early game keeps, with the distribution `μ` of the simulator's responses. -/
structure Rel (ball : Seed → Out) (k : Public) (u : Early F p) (μ : PMF (Name → Vec 5 Fq)) : Prop where
  passed : ∀ n e j, u.seen.lists n = some e → e.passed = some j → ∃ x : Position, e.list.positions[j]? = some x ∧ outcome u.plans x.kit ≠ none
  planned : ∀ κ π, u.plans κ = some π → u.seen.commits π.1 ≠ none ∧ ∃ e i, u.seen.At π.1 κ e i ∧ e.picks[i]? = some (some π.2.1) ∧
    ∀ j < i, ∀ y : Position, e.list.positions[j]? = some y → outcome u.plans y.kit = none
  once : ∀ κ κ' π π', u.plans κ = some π → u.plans κ' = some π' → π.1 = π'.1 → κ = κ'
  fresh : ∀ a c, chal ball u a = some c → (∀ κ π, u.plans κ = some π → π.1 ≠ a) → redraw a (mix k u.seen a c) μ = μ
  waits : ∀ κ π z, u.plans κ = some π → π.2.2.2 = some z → (∀ e i, u.seen.At π.1 κ e i → e.passed = none) →
    redraw π.1 (cell k u.seen π.1 π.2.1 z) μ = μ
def pr (ball : Seed → Out) (u : Early F p) (m : Name → Vec 5 Fq) : Blind F p := mk ball u m u.seen.shifts (forget u.plans)
def weight (N : Counts) (u : Early F p) : ℝ≥0∞ := .ofReal smoothFactor ^ (N.tries - u.seen.tries)

theorem At.unique {s : Seen F p} {a a' κ e e' i i'} (h : s.At a κ e i) (h' : s.At a' κ e' i') : e = e' ∧ i = i' ∧ a = a' := by
  obtain ⟨h1, h2, x, h3, h4, -⟩ := h
  obtain ⟨h1', h2', x', h3', h4', -⟩ := h'
  obtain ⟨c, rfl⟩ := Prod.mk.inj (Option.some.inj (h1.symm.trans h1'))
  obtain rfl : e = e' := Option.some.inj (h2.symm.trans (c ▸ h2'))
  exact ⟨rfl, rfl, by rw [← h4, ← h4', Option.mem_unique h3 h3']⟩
/-- A record that keeps lists, homes and commitments. -/
theorem Rel.same (h : Rel ball k u μ) {s : Seen F p} (e₁ : s.lists = u.seen.lists) (e₂ : s.home = u.seen.home) (e₃ : s.commits = u.seen.commits) :
    Rel ball k { u with seen := s } μ := by
  have a (a κ e i) : s.At a κ e i ↔ u.seen.At a κ e i := by simp only [Seen.At, e₁, e₂]
  have c : cell k s = cell k u.seen := by funext a c z; simp only [cell, Seen.commit, e₃]
  have m : mix k s = mix k u.seen := by funext a c'; simp only [mix, Seen.commit, e₃, c]
  exact ⟨by simpa only [e₁] using h.passed, by simpa only [e₃, a] using h.planned, h.once, by simpa only [chal, e₃, m] using h.fresh,
    by simpa only [a, c] using h.waits⟩
/-- The items of a new list have no plans. -/
theorem Rel.unplanned (h : Rel ball k u μ) {Q l} (hl : u.seen.Rules Q (.complete l)) {x} (hx : x ∈ l.positions) {κ π} (hπ : u.plans κ = some π) :
    π.1 ≠ x.attempt ∧ κ ≠ x.kit := by
  obtain ⟨-, e, i, ⟨-, a2, y, a3, a4, a5⟩, -, early⟩ := h.planned κ π hπ
  have no (o : y.attempt = x.attempt ∨ y.kit = x.kit) : False := by
    obtain ⟨j, lt, ps⟩ := (hl.2.2.2.2 x hx).2.2.2 _ e i y a2 a3 o
    obtain ⟨z, hz, ne⟩ := h.passed _ e j a2 ps
    exact ne (early j lt z hz)
  exact ⟨fun e => no (.inl (a4.trans e)), fun e => no (.inr (a5.trans e))⟩
theorem nodup_items {l : List Position} (h : (l.flatMap fun x => [Item.attempt x.attempt, .kit x.kit]).Nodup) :
    (l.map (·.attempt)).Nodup ∧ (l.map (·.kit)).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_flatMap] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    exact ⟨⟨fun ⟨y, hy, e⟩ => h.1 (.inr ⟨y, hy, .inl (by rw [e])⟩), (ih h.2.2).1⟩,
      fun ⟨y, hy, e⟩ => h.2.1 ⟨y, hy, .inr (.inl (by rw [e]))⟩, (ih h.2.2).2⟩

theorem Rel.complete (h : Rel ball k u μ) {Q l} (hl : u.seen.Rules Q (.complete l)) (κ : p.Toss) {o plans' μ'}
    (w : Walked k u l.positions true u.plans μ o plans' μ') :
    Rel ball k { u with seen := u.seen.note (.complete l) κ o, plans := plans' } μ' := by
  obtain ⟨na, nk⟩ := nodup_items hl.2.2.2.1
  have old {κ' π} (e : u.plans κ' = some π) : κ' ∉ l.positions.map (·.kit) := fun m => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    exact (h.unplanned hl hx e).2 rfl
  have keep {κ' π} (e : u.plans κ' = some π) : plans' κ' = some π := (w.off _ (old e)).trans e
  have lists {n e} (a : u.seen.lists n = some e) : update u.seen.lists l.coin (some { list := l, picks := o.map (·.2) }) n = some e := by
    rw [update_of_ne fun z => (by rw [z, hl.2.1] at a; cases a), a]
  have split {κ' π} (e : plans' κ' = some π) : u.plans κ' = some π ∨ ∃ (j : ℕ) (x : Position), l.positions[j]? = some x ∧ x.kit = κ' := by
    by_cases m : κ' ∈ l.positions.map (·.kit)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
      exact .inr ⟨j, x, hj, rfl⟩
    · exact .inl ((w.off _ m).symm.trans e)
  have at' {a κ' e i π} (t : u.seen.At a κ' e i) (e' : u.plans κ' = some π) : (u.seen.note (.complete l) κ o).At a κ' e i :=
    ⟨by simp only [Seen.note, Seen.after, List.idxOf?_eq_none_iff.2 (old e'), Option.elim]; exact t.1, lists t.2.1, t.2.2⟩
  refine ⟨fun n e j a ps => ?_, fun κ' π e => ?_, fun κ₁ κ₂ π π' e e' z => ?_, fun a c hc no => ?_, fun κ' π z e ez pend => ?_⟩
  · by_cases z : n = l.coin
    · subst z
      simp only [Seen.note, Seen.after, update_self, Option.some.injEq] at a
      subst a; cases ps
    · obtain ⟨x, hx, ne⟩ := h.passed n e j (by simpa only [Seen.note, Seen.after, update_of_ne z] using a) ps
      obtain ⟨π, hπ⟩ := Option.ne_none_iff_exists'.1 fun z : u.plans x.kit = none => ne (by simp [outcome, z])
      exact ⟨x, hx, by simpa only [outcome, keep hπ, hπ] using ne⟩
  · rcases split e with e' | ⟨j, x, hx, rfl⟩
    · obtain ⟨c, t, i, a, pk, early⟩ := h.planned κ' π e'
      refine ⟨c, t, i, at' a e', pk, fun j lt y hy => ?_⟩
      by_cases m : y.kit ∈ l.positions.map (·.kit)
      · obtain ⟨x, hx, ex⟩ := List.mem_map.1 m
        obtain ⟨j', lt', ps⟩ := (hl.2.2.2.2 x hx).2.2.2 _ t j y a.2.1 hy (.inr ex.symm)
        obtain ⟨v, hv, ne⟩ := h.passed _ t j' a.2.1 ps
        exact (ne (early j' (by omega) v hv)).elim
      · simpa only [outcome, w.off _ m] using early j lt y hy
    · obtain ⟨-, a2, a3, a4, -⟩ := w.inside j x π hx e
      have hm := List.mem_of_getElem? hx
      refine ⟨a2 ▸ (hl.2.2.2.2 x hm).1, { list := l, picks := o.map (·.2) }, j, ⟨?_, update_self .., x, hx, a2.symm, rfl⟩, a3, a4⟩
      have : (l.positions.map (·.kit)).idxOf? x.kit = some j := by
        obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hx
        have := nk.idxOf_getElem j (by simpa using lt)
        rw [List.idxOf?_eq_some_iff]
        refine ⟨by simpa using lt, by simp, fun i hi z => ?_⟩
        have := (List.Nodup.getElem_inj_iff nk (i := i) (j := j) (hi := by simp; omega) (hj := by simpa using lt)).1 (by simpa using z)
        omega
      simp only [Seen.note, Seen.after, this, Option.elim]
  · rcases split e with a | ⟨j, x, hx, rfl⟩ <;> rcases split e' with a' | ⟨j', x', hx', rfl⟩
    · exact h.once _ _ _ _ a a' z
    · exact ((h.unplanned hl (List.mem_of_getElem? hx') a).1 (z.trans (w.inside j' x' π' hx' e').2.1)).elim
    · exact ((h.unplanned hl (List.mem_of_getElem? hx) a').1 (z.symm.trans (w.inside j x π hx e).2.1)).elim
    · have := ((w.inside j x π hx e).2.1.symm.trans z).trans (w.inside j' x' π' hx' e').2.1
      rw [List.inj_on_of_nodup_map na (List.mem_of_getElem? hx) (List.mem_of_getElem? hx') this]
  · refine w.keeps a _ (fun x hx ne z => ?_) (h.fresh a c hc fun κ' π e => no κ' π (keep e))
    obtain ⟨π, hπ⟩ := Option.ne_none_iff_exists'.1 ne
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    exact no _ π hπ ((w.inside j x π hj hπ).2.1.trans z)
  · rcases split e with e' | ⟨j, x, hx, rfl⟩
    · exact w.keeps _ _ (fun x hx _ z => (h.unplanned hl hx e').1 z.symm) (h.waits κ' π z e' ez fun t i a => pend t i (at' a e'))
    · exact (w.inside j x π hx e).2.2.2.2 z ez

/-- After a verdict. The response of a pass is fixed. -/
theorem Rel.verdict (h : Rel ball k u μ) {Q a κ c D} (hv : u.seen.Rules Q (.verdict a κ c D)) (r : Option (Vec 5 Fq)) {μ'}
    (hr : r = none ∧ μ' = μ ∨ r ≠ none ∧ outcome u.plans κ ≠ none ∧ ∃ P, μ' = redraw a P μ) :
    Rel ball k { u with seen := u.seen.note (.verdict a κ c D) r } μ' := by
  obtain ⟨-, e, at₀, ps, -⟩ := hv
  let e' : Entry p.base := { e with asked := e.asked + 1, passed := r.map fun _ => e.asked }
  have lists (n) : (u.seen.note (.verdict a κ c D) r).lists n = if n = e.list.coin then some e' else u.seen.lists n := by
    simp only [Seen.note, Seen.after, at₀.1, Option.map_some, Option.some.injEq, eq_comm (a := e.list.coin)]
    split_ifs with z
    · rw [z, at₀.2.1]; rfl
    · rfl
  have up {a' κ' t i} (x : u.seen.At a' κ' t i) : (u.seen.note (.verdict a κ c D) r).At a' κ' (if t.list.coin = e.list.coin then e' else t) i := by
    split_ifs with z
    · obtain rfl : t = e := Option.some.inj (x.2.1.symm.trans (z ▸ at₀.2.1))
      exact ⟨x.1, by rw [lists, if_pos rfl], x.2.2⟩
    · exact ⟨x.1, by rw [lists, if_neg z, x.2.1], x.2.2⟩
  have mine {π} (z : u.plans κ = some π) : π.1 = a := by
    obtain ⟨-, t, i, x, -⟩ := h.planned κ π z
    exact (At.unique x at₀).2.2
  have moved {b P} (ne : ∀ π, u.plans κ = some π → r ≠ none → π.1 ≠ b) (z : redraw b P μ = μ) : redraw b P μ' = μ' := by
    rcases hr with ⟨-, rfl⟩ | ⟨r0, o, P', rfl⟩
    · exact z
    · obtain ⟨π, hπ⟩ := Option.ne_none_iff_exists'.1 fun z : u.plans κ = none => o (by simp [outcome, z])
      rw [redraw_comm (mine hπ ▸ ne π hπ r0).symm, z]
  refine ⟨fun n t j x y => ?_, fun κ' π z => ?_, h.once, fun b c' hc no => moved (fun π z _ => no κ π z) (h.fresh b c' hc no),
    fun κ' π z x y pend => moved (fun π' x' r0 same => ?_) (h.waits κ' π z x y fun t i w => ?_)⟩
  · rw [lists] at x
    split_ifs at x
    · obtain rfl := Option.some.inj x
      obtain ⟨-, -, v, hv, -, rfl⟩ := at₀
      rcases hr with ⟨rfl, -⟩ | ⟨-, o, -⟩
      · cases y
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 y
        exact ⟨v, hv, o⟩
    · exact h.passed n t j x y
  · obtain ⟨c', t, i, w, pk, early⟩ := h.planned κ' π z
    refine ⟨c', _, i, up w, ?_⟩
    split_ifs with s
    · obtain rfl : t = e := Option.some.inj (w.2.1.symm.trans (s ▸ at₀.2.1))
      exact ⟨pk, early⟩
    · exact ⟨pk, early⟩
  · obtain rfl := h.once _ _ _ _ x' x same
    have := pend _ _ (mine x ▸ up at₀)
    rw [if_pos rfl] at this
    exact r0 (Option.map_eq_none_iff.1 this)
  · have := pend _ _ (up w)
    split_ifs at this with s
    · obtain rfl : t = e := Option.some.inj (w.2.1.symm.trans (s ▸ at₀.2.1))
      exact ps
    · exact this

end LargeTables.Signer.Swap
