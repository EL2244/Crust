import ExactSeeds.SlotBatch.Proof.Joined.TidyCalls
/-! # How single steps move the world with true values -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call put)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {c : J.E.Call} {d d' d'' : J.Desk h}

theorem runOf_eq (c : J.E.Call) : runOf c = about c := by cases c <;> rfl
theorem put_self {E : SeedEngine.Setting} {β : Type} (s : E.H → ℕ → β) (i : E.H) (n : ℕ) (b : β) : put s i n b i n = b := by simp [put]
theorem put_ne {E : SeedEngine.Setting} {β : Type} (s : E.H → ℕ → β) {i j : E.H} {n m : ℕ} (b : β) (k : (j, m) ≠ (i, n)) :
    put s i n b j m = s j m := by
  unfold put
  by_cases e : j = i
  · subst e; simp [update_of_ne (show m ≠ n from fun e => k (e ▸ rfl))]
  · simp [update_of_ne e]

/-- Records keep their requests and first passes, and batches keep their values. -/
def Kept (d d' : J.Desk h) : Prop :=
  (∀ rid B, d.state.1.records rid = some B → ∃ B', d'.state.1.records rid = some B' ∧ B'.req = B.req ∧
    (B.first ≠ none → B'.first = B.first)) ∧ ∀ rid y, d.state.2 rid = some y → d'.state.2 rid = some y
theorem valueOf_congr {B B' : J.E.Record} (e : B'.req = B.req) : valueOf (h := h) B' = valueOf B := by
  funext held gives s x; simp only [valueOf, e]
theorem PassedOn.mono (k : Kept d d') {j rid out} (p : PassedOn d j rid out) : PassedOn d' j rid out := by
  obtain ⟨B, held, y, e₁, e₂, e₃, e₄⟩ := p
  obtain ⟨B', f₁, f₂, f₃⟩ := k.1 rid B e₁
  refine ⟨B', held, y, f₁, by rw [f₂]; exact k.2 _ _ e₂, by rw [f₃ (by simp [e₃]), e₃], fun s x => ?_⟩
  rw [valueOf_congr f₂, f₂]; exact e₄ s x
theorem RunsOn.mono (k : Kept d d') {j n rid} (e : d'.state.1.stand j n = d.state.1.stand j n) (p : RunsOn d j n rid) :
    RunsOn d' j n rid := by
  unfold RunsOn at *
  rw [e]
  cases hs : d.state.1.stand j n <;> simp only [hs] at p ⊢
  exacts [p, p, p.mono k]

/-- `Moves`, with two facts that make it transitive. -/
structure Mv (c : J.E.Call) (d d' : J.Desk h) : Prop where
  moves : Moves c d d'
  back : (∃ i n y, c = .verdict i n y) → ∀ j n rid r, d'.state.1.stand j n = .going rid r → d.state.1.stand j n = .going rid r
  stays : ∀ j n out, d.state.1.stand j n = .passed out → d'.state.1.stand j n = .passed out

theorem Moves.record (m : Moves c d d') {rid B} (e : d.state.1.records rid = some B) : ∃ B', d'.state.1.records rid = some B' ∧
    B'.x = B.x ∧ B'.req = B.req ∧ B'.priv = B.priv ∧ B'.car = B.car := by
  have := m.records rid
  rw [e] at this
  obtain ⟨B', e', k⟩ := Option.map_eq_some_iff.1 this
  simp only [Prod.mk.injEq] at k
  exact ⟨B', e', k⟩
theorem Mv.refl (c : J.E.Call) (d : J.Desk h) : Mv c d d :=
  ⟨⟨fun _ => rfl, fun _ _ e => e, fun _ _ _ e e' => Or.inl (by rw [e] at e'; cases e'; rfl), fun _ _ _ => rfl, fun _ _ _ e => e,
    fun _ _ _ e => Or.inl e, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩, fun _ _ _ _ _ e => e, fun _ _ _ e => e⟩
theorem Mv.trans (m : Mv c d d') (m' : Mv c d' d'') : Mv c d d'' := by
  refine ⟨⟨fun rid => (m'.moves.records rid).trans (m.moves.records rid), fun _ _ e => m'.moves.held _ _ (m.moves.held _ _ e),
    fun rid B B'' e e'' => ?_, fun j n k => (m'.moves.others j n k).trans (m.moves.others j n k),
    fun _ _ _ e => m'.moves.runs _ _ _ (m.moves.runs _ _ _ e),
    fun j n out e => (m'.moves.passes j n out e).elim (m.moves.passes j n out) Or.inr,
    fun j k => ⟨(m'.moves.count j k).1.trans (m.moves.count j k).1, (m'.moves.count j k).2.trans (m.moves.count j k).2⟩,
    fun k => (m'.moves.known k).trans (m.moves.known k)⟩, fun k _ _ _ _ e => m.back k _ _ _ _ (m'.back k _ _ _ _ e),
    fun _ _ _ e => m'.stays _ _ _ (m.stays _ _ _ e)⟩
  obtain ⟨B', e', -⟩ := m.moves.record e
  rcases m.moves.first rid B B' e e' with a | ⟨a, i, n, y, r, out, hc, h₁, h₂⟩
  · rcases m'.moves.first rid B' B'' e' e'' with b | ⟨b, i, n, y, r, out, hc, h₁, h₂⟩
    · exact Or.inl (b.trans a)
    · exact Or.inr ⟨a ▸ b, i, n, y, r, out, hc, m.back ⟨i, n, y, hc⟩ _ _ _ _ h₁, h₂⟩
  · exact Or.inr ⟨a, i, n, y, r, out, hc, h₁, m'.stays _ _ _ h₂⟩

/-- A step that changes no first pass, and the stand of the run of the call at most. -/
theorem Mv.of_quiet
    (hr : ∀ rid, (d'.state.1.records rid).map (fun B => (B.x, B.req, B.priv, B.car, B.first)) =
      (d.state.1.records rid).map fun B => (B.x, B.req, B.priv, B.car, B.first))
    (hv : ∀ rid y, d.state.2 rid = some y → d'.state.2 rid = some y)
    (hs : ∀ j n, d'.state.1.stand j n = d.state.1.stand j n ∨ (about c = some (j, n) ∧ (∀ o, d.state.1.stand j n ≠ .passed o) ∧
      (d'.state.1.stand j n = .over ∨ ∃ rid r, d'.state.1.stand j n = .going rid r ∧ (∀ j m y, c ≠ .verdict j m y) ∧
        (d.state.1.stand j n = .joined rid ∨ ∃ r', d.state.1.stand j n = .going rid r'))))
    (hc : ∀ j, (∀ i, c ≠ .draw i) → d'.state.1.count j = d.state.1.count j ∧ d'.state.1.salt j = d.state.1.salt j)
    (hk : (∀ t, c ≠ .fix t) → d'.state.1.known = d.state.1.known) : Mv c d d' := by
  have rec' {rid B} (e : d.state.1.records rid = some B) : ∃ B', d'.state.1.records rid = some B' ∧ B'.req = B.req ∧
      B'.first = B.first := by
    have := hr rid
    rw [e] at this
    obtain ⟨B', e', k⟩ := Option.map_eq_some_iff.1 this
    simp only [Prod.mk.injEq] at k
    exact ⟨B', e', k.2.1, k.2.2.2.2⟩
  have kept : Kept d d' := ⟨fun rid B e => (rec' e).imp fun _ k => ⟨k.1, k.2.1, fun _ => k.2.2⟩, hv⟩
  refine ⟨⟨fun rid => ?_, hv, fun rid B B' e e' => Or.inl ?_, fun j n k => ?_, fun j n rid p => ?_, fun j n out e => ?_, hc, hk⟩,
    fun ⟨i, m, y, k⟩ j n rid r e => ?_, fun j n out e => ?_⟩
  · simpa [Option.map_map, comp_def] using congrArg (Option.map fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2.1)) (hr rid)
  · obtain ⟨B'', e'', -, k⟩ := rec' e
    rw [e'] at e''; cases e''; exact k
  · exact (hs j n).resolve_right fun a => k ((runOf_eq c).trans a.1)
  · rcases hs j n with e | ⟨-, -, e | ⟨rid', r, e, -, e' | ⟨r', e'⟩⟩⟩
    · exact p.mono kept e
    · simp only [RunsOn, e]
    all_goals simp only [RunsOn, e, e'] at p ⊢; exact p
  · rcases hs j n with e' | ⟨-, -, e' | ⟨rid', r, e', -⟩⟩
    · exact Or.inl (e' ▸ e)
    all_goals rw [e] at e'; cases e'
  · rcases hs j n with e' | ⟨-, -, e' | ⟨rid', r, -, e', -⟩⟩
    · exact e' ▸ e
    · rw [e] at e'; cases e'
    · exact (e' _ _ _ k).elim
  · rcases hs j n with e' | ⟨-, e', -⟩
    · exact e'.trans e
    · exact (e' _ e).elim

/-- Names that all have joined stay so. -/
def Grow (d d' : J.Desk h) : Prop := ∀ rid, (∃ B ∈ d.state.1.records rid, B.Joined) → ∃ B ∈ d'.state.1.records rid, B.Joined
theorem Moves.grow (m : Moves c d d') : Grow d d' := fun rid ⟨B, e, k⟩ => by
  obtain ⟨B', e', -, e₁, e₂, -⟩ := m.record e
  exact ⟨B', e', by unfold SeedEngine.Setting.Record.Joined at *; rw [e₁, e₂]; exact k⟩

/-- The facts of `Tidy` that read no page. -/
def Core (d : J.Desk h) (S : Finset J.E.Dg) : Prop := Tidy ⟨(Inner.start (h := h)).sim, fun _ => none, d⟩ ⟨False, False, False, S, ∅⟩
theorem Tidy.core {w : J.Inner h} {φ : Flags J} (t : Tidy w φ) : Core w.desk φ.salts :=
  ⟨t.named, t.names, t.salts, t.idle, fun _ k => (k rfl).elim, t.offers, t.went, t.first, t.made⟩
theorem Core.tidy {w : J.Inner h} {φ : Flags J} (t : Core w.desk φ.salts)
    (p : ∀ rid, w.pages rid ≠ none → ∃ B ∈ w.desk.state.1.records rid, B.Joined) : Tidy w φ :=
  ⟨t.named, t.names, t.salts, t.idle, p, t.offers, t.went, t.first, t.made⟩
end ExactSeeds.SlotBatch.Joined.Proof
