import LargeTables.Proof.Join.Keeps.Defs
import LargeTables.Proof.Join.Keeps.Turn.Desk

/-! # What a call of the engine does -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (keyPoints still)
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {M : Mode F} {k₀ : Option Public}
variable (C C' N X M k₀) in
/-- One call of the functionality, or of a copy of it. -/
def Did : (z : F.setting.Both) → F.setting.Func → Both.Ans _ z → F.setting.Func → Prop
  | .inl (.store ρ l y), f, _, f' => f' = { f with store := f.store.put ρ l y }
  | .inl (.draw i), f, a, f' => (a = none ∧ f' = f) ∨ ∃ b, a = some b ∧ i ∉ C ∧ f.ready ∧ f' = { f with salts := f.salts.draw i b }
  | .inl (.start i x priv), f, a, f' => (a = none ∧ (f' = f ∨ f' = { f with salts := f.salts.spend i })) ∨ ∃ y rid B, a.isSome ∧ X.profile x = some y ∧
      f.salts.newest i = some (y.salt i) ∧ (∀ ρ w, (y.prog.given i f.store (f.held i) ρ w).isSome) ∧ B = (f.records rid).getD { x, prog := y.prog } ∧ B.x = x ∧
      B.priv i = none ∧ f' = joinedAt f i rid B priv
  | .inl (.result i n), f, a, f' => f' = f ∧ ∀ r, a = some r → f.passed i n = some r.1 ∧ ((orderOf f i n).bind size? = none → r.2 = f.outs i r.1)
  | .inr _, f, _, f' => ∀ s, Moves C C' N X M k₀ (s, f) (s, f')

theorem user_did (c : F.setting.User) (f : F.setting.Func) : Lands (fun r => Did C C' N X M k₀ (.inl c) f r.1 r.2) (user C X.profile c f) := by
  cases c with
  | store ρ l y => rfl
  | draw i => exact .ite (fun h => .map (.all _ fun a => .inr ⟨a, rfl, h.1, h.2, rfl⟩)) fun _ => .inl ⟨rfl, rfl⟩
  | start i x priv =>
    unfold user
    dsimp only
    split
    · exact .inl ⟨rfl, .inl rfl⟩
    · next y hy =>
      refine .ite (fun h => .map (.all _ fun rid => ?_)) fun _ => .inl ⟨rfl, .inl rfl⟩
      split_ifs with e
      · exact .inr ⟨y, rid, _, rfl, hy, h.1, h.2, rfl, e.1, e.2, rfl⟩
      · exact .inl ⟨rfl, .inr rfl⟩
  | result i n =>
    refine ⟨rfl, fun r e => ?_⟩
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨hg, fun _ => rfl⟩
/-- The ends of a pass. -/
theorem pass_ends (i n e a y) (f : F.setting.Func) : Lands (fun r => r.2 = f ∨
    (∃ rid B g, f.joined i n = some rid ∧ f.records rid = some B ∧ f.passed i n = none ∧ B.first = some g ∧ r.2 = { f with passed := put f.passed i n (some g) } ∧
      (f.passed i n = none)) ∨
    ∃ rid B g piece, f.joined i n = some rid ∧ f.records rid = some B ∧ f.passed i n = none ∧ (∀ j ∉ C, (B.priv j).isSome) ∧ B.first = none ∧ f.made g = none ∧
      B.prog.Within a ∧ piece ∈ B.prog.pieces.support ∧ r.2 = firstAt f i n rid g B (B.prog.outs C' (valuesOf C' f B piece a) y))
    (adversary C C' (.pass i n e a y) f) := by
  unfold adversary
  dsimp only
  split
  · next rid B h₁ h₂ =>
    rw [h₁] at h₂
    refine .ite (fun h => .after _ fun g => .ite (fun b => .inr (.inl ⟨rid, B, g, h₁, h₂, h.1, b, rfl, h.1⟩)) fun _ =>
      .ite (fun b => .map (.sample fun piece hp => .inr (.inr ⟨rid, B, g, piece, h₁, h₂, h.1, h.2, b.1, b.2.1, b.2.2, hp, rfl⟩))) fun _ => .inl rfl) fun _ => .inl rfl
  · exact .inl rfl
theorem other_did {c : F.setting.Adv} (hc : ∀ i n e a y, c ≠ .pass i n e a y) (f : F.setting.Func) :
    Lands (fun r => Did C C' N X M k₀ (.inr c) f r.1 r.2) (adversary C C' c f) := by
  cases c with
  | hash z => exact .map (.all _ fun _ s => .same _)
  | ready => exact fun s => .ready s f
  | points | chosen => exact fun s => .same _
  | pass i n e a y => exact absurd rfl (hc i n e a y)
theorem engineL_did {dealer key} (z : F.setting.Both) (f : F.setting.Func) :
    Lands (fun r => Did C C' N X (plain dealer key) k₀ z f r.1 r.2) (engineL C C' X z f) := by
  rcases z with c | c
  · exact (user_did c f).via _
  · by_cases hc : ∀ i n e a y, c ≠ .pass i n e a y
    · exact (other_did hc f).via _
    · simp only [not_forall, not_not] at hc
      obtain ⟨i, n, e, a, y, rfl⟩ := hc
      refine ((pass_ends i n e a y f).mono fun r h s => ?_).via _
      obtain h | ⟨rid, B, g, h₁, h₂, h₃, h₄, h, -⟩ | ⟨rid, B, g, piece, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h⟩ := h <;> rw [h]
      · exact .same _
      · exact .again s f i n rid g B h₁ h₂ h₃ h₄
      · simpa only [plain, ite_self] using Moves.pass (C := C) (N := N) (X := X) (M := plain dealer key) (k₀ := k₀) s f i n rid g a y piece B h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
/-- A digest that has passed has outputs. -/
def Fed (f : F.setting.Func) : Prop := (∀ i n g, f.passed i n = some g → f.made g ≠ none) ∧ ∀ rid B g, f.records rid = some B → B.first = some g → f.made g ≠ none
theorem fed_of {f : F.setting.Func} (hw : ∀ f g, f.made g ≠ none → (M.change f g).made g ≠ none) (t : Tidy C C' X M f) : Fed f := by
  have two : ∀ rid B g, f.records rid = some B → B.first = some g → f.made g ≠ none := fun rid B g a b => by
    obtain ⟨piece, shift, y, -, -, h⟩ := (t.first rid B g a b).2
    dsimp only at h
    split_ifs at h
    · obtain ⟨f₀, h₀, h⟩ := h
      rw [h]; exact hw f₀ g (by simp [h₀])
    · simp [h]
  refine ⟨fun i n g e => ?_, two⟩
  obtain ⟨rid, B, -, a, b⟩ := t.passed i n g e
  exact two rid B g a b
theorem Rewrites.feeds {change} (hw : Rewrites (F := F) C' change) (f g) (h : f.made g ≠ none) : (change f g).made g ≠ none := by
  obtain ⟨new, e | e⟩ := hw f g <;> rw [e]
  · simp
  · exact h
theorem copyBy_did (z : F.setting.Both) (f : F.setting.Func) (fed : (∃ i n e a y, z = .inr (.pass i n e a y)) → Fed f) : Lands (fun r => Did C C' N X M k₀ z f r.1 r.2) (copyBy C C' X M.change z f) := by
  rcases z with c | c
  · exact (user_did c f).via _
  · by_cases hc : ∀ i n e a y, c ≠ .pass i n e a y
    · cases c <;> first | exact absurd rfl (hc _ _ _ _ _) | (unfold copyBy engineL onPrime; exact (other_did hc f).via _)
    · simp only [not_forall, not_not] at hc
      obtain ⟨i, n, e, a, y, rfl⟩ := hc
      refine Lands.map (((pass_ends i n e a y f).mono fun r h s => ?_).via _)
      obtain h | ⟨rid, B, g, h₁, h₂, h₃, h₄, h, -⟩ | ⟨rid, B, g, piece, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h⟩ := h
      · split
        · next g e => rw [if_neg fun b => (fed ⟨_, _, _, _, _, rfl⟩).1 i n g (h ▸ e) b.1, h]; exact .same _
        · rw [h]; exact .same _
      · have e : r.2.passed i n = some g := by rw [h]; simp [Setting.put]
        simp only [e]
        rw [if_neg fun b => (fed ⟨_, _, _, _, _, rfl⟩).2 rid B g h₂ h₄ b.1, h]
        exact .again s f i n rid g B h₁ h₂ h₃ h₄
      · have e : r.2.passed i n = some g := by rw [h]; simp [firstAt, Setting.put]
        have := Moves.pass (C := C) (C' := C') (N := N) (X := X) (M := M) (k₀ := k₀) s f i n rid g a y piece B h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
        simp only [e, h₆, true_and]
        rw [← h] at this
        split_ifs at this ⊢ <;> exact this
theorem engineM_did {dealer key} (z : F.setting.Both) (s : F.setting.Func × (F.Dg → Option (Items F)))
    (fed : (∃ i n e a y, z = .inr (.pass i n e a y)) → Fed s.1) :
    Lands (fun r => Did C C' N X (star C' dealer key) k₀ z s.1 r.1 r.2.1) (engineM C C' X key z s) := by
  have base (z) (h : (∃ i n e a y, z = .inr (.pass i n e a y)) → Fed s.1) : Lands (fun r => Did C C' N X (star C' dealer key) k₀ z s.1 r.1 r.2) (copyBy C C' X (setKey C' key) z s.1) := 
    copyBy_did (M := star C' dealer key) z s.1 h
  rcases z with (_ | _ | _ | ⟨i, n⟩) | c
  iterate 3 exact .map (base _ fed)
  · unfold engineM
    dsimp only
    split
    · next g m h₁ h₂ =>
      refine .map (.all _ fun d => ⟨rfl, fun r e => ?_⟩)
      obtain rfl := Option.some.inj e
      exact ⟨h₁, fun h => by rw [h] at h₂; cases h₂⟩
    · exact .map (base (.inl (.result i n)) fed)
  · exact .map (base _ fed)

end LargeTables.Run.Over
