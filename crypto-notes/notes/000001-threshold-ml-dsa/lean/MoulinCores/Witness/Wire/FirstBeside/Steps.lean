import MoulinCores.Witness.Wire.FirstRun.Steps

/-! # The first kind: what an opening, a reply and a release change in the book, beside a corrupt set -/
noncomputable section
namespace MoulinCores.Wire.First.Witness.Beside
open Common Common.KeyOnly Finset Function Classical
open Ends (ends_ite ends_vault)
variable {p : Profile} (C : Finset p.Party) (N : Counts) (B : Book p) (n i : ℕ) (j : p.Party)

theorem ends_act {x : Act p} {Φ : Option x.Shows × Book p → Prop} (no : Φ (none, B)) (h : ∀ pk r, Outer.Ends Φ (B.act C N pk n r x)) :
    Outer.Ends Φ (Book.step C N (.act n x) B) := by
  simp only [Book.step]; split
  exacts [h _ _, no]
theorem open_facts (κ : Name) : Outer.Ends (fun o => (∀ l a ph v, o.2.phase l a = some (ph, v) → (∃ s, ph = .after s) ∨ B.phase l a = some (ph, v)) ∧
    ∀ a s l, o.2.opens a s l ≠ none → B.opens a s l ≠ none ∨ ∃ v, B.phase l a = some (.before s, v)) (Book.step C N (.act n (.open i j κ)) B) := by
  refine ends_act C N B n ⟨fun _ _ _ _ e => .inr e, fun _ _ _ e => .inl e⟩ fun pk r => ?_
  simp only [Book.act]; split
  · next s v h =>
    have key (w : View) (P : Item p → Prop) : let B' : Book p := { (B.mark j P .spent).setPhase j (n, i) (some (.after s, w)) with
        opens := update B.opens (n, i) (update (B.opens (n, i)) s (update (B.opens (n, i) s) j (some w))) }
        (∀ l a ph v, B'.phase l a = some (ph, v) → (∃ s, ph = .after s) ∨ B.phase l a = some (ph, v)) ∧
          ∀ a s l, B'.opens a s l ≠ none → B.opens a s l ≠ none ∨ ∃ v, B.phase l a = some (.before s, v) := by
      refine ⟨fun l a ph v e => ?_, fun a s' l e => ?_⟩
      · replace e : ((B.mark j P .spent).setPhase j (n, i) (some (.after s, w))).phase l a = _ := e
        rw [Book.setPhase_phase] at e; split_ifs at e
        · cases e; exact .inl ⟨_, rfl⟩
        · exact .inr e
      · by_cases x : a = (n, i) ∧ s' = s ∧ l = j
        · obtain ⟨rfl, rfl, rfl⟩ := x; exact .inr ⟨_, h⟩
        · refine .inl fun z => e ?_
          show update B.opens (n, i) (update (B.opens (n, i)) s (update (B.opens (n, i) s) j (some w))) a s' l = none
          by_cases x₁ : a = (n, i)
          · subst x₁
            by_cases x₂ : s' = s
            · subst x₂; rw [update_self, update_self, update_of_ne fun x₃ => x ⟨rfl, rfl, x₃⟩]; exact z
            · rw [update_self, update_of_ne x₂]; exact z
          · rw [update_of_ne x₁]; exact z
    simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.seq_iff, Outer.Ends.pure_iff, ends_vault]
    exact ⟨fun _ _ => ⟨fun _ _ _ => key .., fun _ => key ..⟩, fun _ => ⟨fun _ _ _ _ e => .inr e, fun _ _ _ e => .inl e⟩⟩
  · exact ⟨fun _ _ _ _ e => .inr e, fun _ _ _ e => .inl e⟩
theorem tell_facts (S : ∀ l a s v, B.phase l a = some (.after s, v) → B.opens a s l = some v) (ψ D) : ∃ r B', Book.step C N (.act n (.tell i j ψ D)) B = pure (r, B') ∧ ∀ l a v, B'.phase l a = some (.releasing, v) →
    B.phase l a = some (.releasing, v) ∨ testing B' (.act n (.tell i j ψ D)) r = some (a, l, v) := by
  have no : ∀ l a v, B.phase l a = some (.releasing, v) →
    B.phase l a = some (.releasing, v) ∨ testing B (.act n (.tell i j ψ D)) none = some (a, l, v) := fun _ _ _ e => .inl e
  simp only [Book.step]; split
  swap
  · exact ⟨_, _, rfl, no⟩
  simp only [Book.act]; split
  swap
  · exact ⟨_, _, rfl, no⟩
  rename_i s w h
  refine ⟨_, _, rfl, fun l a v e => ?_⟩
  by_cases x : l = j ∧ a = (n, i)
  · obtain ⟨rfl, rfl⟩ := x
    refine .inr ?_
    split_ifs at e ⊢ with h₁ h₂ <;> simp only [Book.setPhase_phase, Book.close_phase, and_self, if_true, Option.some.injEq, Prod.mk.injEq,
      reduceCtorEq, false_and, true_and] at e
    subst h₂ e
    exact congrArg (Option.map _) (S _ _ _ _ h)
  · refine .inl ?_
    split_ifs at e <;> simpa only [Book.setPhase_phase, Book.close_phase, if_neg x] using e
theorem release_facts : Outer.Ends (fun o => o.2.signed = B.signed ∧ o.2.opens = B.opens ∧ ((o.1 = none ∧ o.2 = B) ∨
    ∃ u, B.phase j (n, i) = some (.releasing, u) ∧ (∀ l a, o.2.phase l a = if l = j ∧ a = (n, i) then none else B.phase l a) ∧
      ∀ a l, o.2.releases a l = if a = (n, i) ∧ l = j then some u else B.releases a l)) (Book.step C N (.act n (.release i j)) B) := by
  refine ends_act C N B n ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩ fun pk r => ?_
  simp only [Book.act]; split
  · next u h =>
    have e₁ (P : Item p → Prop) (l a) : ((B.mark j P .spent).close j (n, i)).phase l a = if l = j ∧ a = (n, i) then none else B.phase l a :=
      Book.close_phase ..
    have e₂ (a l) : update B.releases (n, i) (update (B.releases (n, i)) j (some u)) a l = if a = (n, i) ∧ l = j then some u else B.releases a l := by
      simp only [update_apply]; grind
    refine (ends_ite ..).2 ⟨fun _ => (Outer.Ends.map_iff _ _).2 ((ends_ite ..).2 ⟨fun _ => (Outer.Ends.seq_iff _ _).2 fun t => ?_,
      fun _ => ⟨rfl, rfl, .inr ⟨u, h, e₁ _, e₂⟩⟩⟩), fun _ => ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩⟩
    refine (Outer.Ends.pure_iff _).2 ?_
    dsimp only
    split_ifs <;> exact ⟨rfl, rfl, .inr ⟨u, h, e₁ _, e₂⟩⟩
  · exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩

end MoulinCores.Wire.First.Witness.Beside
