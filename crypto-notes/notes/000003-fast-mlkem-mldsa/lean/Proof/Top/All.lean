import Proof.Top.Tree
/-! # `Good` for each of several postconditions gives `Good` for their conjunction -/
namespace PQ.Top

theorem Good.all {M} (T : Tree) : ∀ {α : Type} (_ : α) {σ} {Φ : α → Nat → List Bytes → Prop}, (∀ a, Good M T σ (Φ a)) →
    Good M T σ fun c v => ∀ a, Φ a c v := by
  induction T with
  | leaf => exact fun _ _ _ h => h
  | call _ _ _ ih => exact fun a _ _ h i hi => ⟨(h a i hi).1, fun o x y => ih a fun b => (h b i hi).2 o x y⟩
  | bin _ _ _ _ _ ih => exact fun a _ _ h r x y => ih a fun b => h b r x y
  | cast _ _ _ _ ih => exact fun a _ _ h => ih a h
  | test _ _ _ i1 i2 =>
    intro _ a _ _ h; simp only [Good] at h ⊢
    split <;> rename_i c <;> simp only [c, ite_true, ite_false] at h
    · exact i2 a h
    · exact i1 a h
  | upTo _ _ _ ih => exact fun a _ _ h => ⟨(h a).1, ih a fun b => (h b).2⟩
  | sub _ _ i1 i2 => exact fun a _ _ h => (i1 a h).mono fun _ _ k => i2 a k
  | most _ _ _ i1 i2 =>
    refine fun a _ _ h => (i1 a h).mono fun c v k => ?_
    split <;> rename_i e <;> simp only [e, ite_true, ite_false] at k
    · exact i2 a k
    · exact k
  | loop code _ _ ih =>
    intro α a σ Φ h
    obtain ⟨I, h⟩ := Classical.skolem.1 h
    obtain ⟨k, h0⟩ := h a
    refine ⟨fun φ k => I a φ k ∧ ∀ b, ∃ j, I b φ j, k, ⟨h0.1, fun b => (h b).imp fun _ => (·.1)⟩, fun φ k hk => ?_⟩
    obtain ⟨j, hj⟩ := Classical.skolem.1 hk.2
    refine (ih (α := Option α) none (Φ := fun o c v => if c = code then ∃ k', k' < o.elim k j ∧ I (o.getD a) v k' else Φ (o.getD a) c v) fun
      | none => h0.2 φ k hk.1
      | some b => let ⟨_, x⟩ := h b; x.2 φ _ (hj b)).mono fun c v x => ?_
    split <;> rename_i e <;> simp only [e, ite_true, ite_false] at x
    · obtain ⟨k', lt, y⟩ := x none
      exact ⟨k', lt, y, fun b => (x (some b)).imp fun _ => (·.2)⟩
    · exact fun b => x (some b)
  | stuck => exact fun a _ _ h => h a

end PQ.Top
