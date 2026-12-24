import Refine.Flat.Proof.Cuts
/-! # Loops that push one value at each turn -/
namespace Refine.Flat
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust

theorem push_pt {α β : Type} [Inhabited α] (R : α → β → Prop) (f : ℕ → β)
    (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α))) (a b : Usize)
    (v₀ : alloc.vec.Vec α) (h0 : v₀.val = []) (hab : a.val ≤ b.val)
    (hs : ∀ (i : Usize) it it' (v : alloc.vec.Vec α), a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      v.val.length < Usize.max → body (it, v) ⦃ r => ∃ x w, r = cont (it', w) ∧ w.val = v.val ++ [x] ∧ R x (f (i.val - a.val)) ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) ⦃ r => r = done v ⦄) :
    loop body (⟨a, b⟩, v₀) ⦃ v => Pt R v.val (b.val - a.val) f ⦄ := by
  refine index_loop body (fun k v => a.val ≤ k ∧ Pt R v.val (k - a.val) f) _ _ _ _ hab ⟨le_rfl, by simpa [h0] using Pt.nil⟩ ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' v h1 hi e (by have := h2.1; scalar_tac)) ?_
    rintro _ ⟨x, w, rfl, hw, hx⟩
    refine ⟨w, rfl, by omega, ?_⟩
    rw [hw, show i.val + 1 - a.val = i.val - a.val + 1 by omega]
    exact (h2.push hx).congr fun j _ => by rw [Function.update_eq_self]
  · rintro it it' v e ⟨_, h⟩
    exact spec_mono (hd it it' v e) fun _ r => ⟨v, r, h⟩

theorem push_pt0 {α β : Type} [Inhabited α] (R : α → β → Prop) (f : ℕ → β)
    (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α))) (b : Usize) {n : ℕ}
    (hn : b.val = n) (v₀ : alloc.vec.Vec α) (h0 : v₀.val = [])
    (hs : ∀ (i : Usize) it it' (v : alloc.vec.Vec α), i.val < n → nextOf it = ok (some i, it') →
      v.val.length < Usize.max → body (it, v) ⦃ r => ∃ x w, r = cont (it', w) ∧ w.val = v.val ++ [x] ∧ R x (f i.val) ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) ⦃ r => r = done v ⦄) :
    loop body (⟨0#usize, b⟩, v₀) ⦃ v => Pt R v.val n f ⦄ := by
  subst hn
  exact push_pt R f body 0#usize b v₀ h0 (by simp) (fun i it it' v _ => hs i it it' v) hd

theorem vec_clone_eq {α : Type} (i : core.clone.Clone α) (hi : ∀ x, i.clone x = ok x) (v : alloc.vec.Vec α) :
    alloc.vec.CloneVec.clone i v = ok v := by
  obtain ⟨w, hw, e⟩ := spec_imp_exists (Slice.clone_spec (clone := i.clone) (s := v.slice) fun x _ => hi x)
  simp [alloc.vec.CloneVec.clone, hw, ← e]
theorem to_vec_val {α : Type} (i : core.clone.Clone α) (hi : ∀ x, i.clone x = ok x) (s : Slice α) :
    alloc.slice.Slice.to_vec i s ⦃ v => v.val = s.val ⦄ := by
  obtain ⟨w, hw, e⟩ := spec_imp_exists (Slice.clone_spec (clone := i.clone) (s := s) fun x _ => hi x)
  simp [alloc.slice.Slice.to_vec, hw, ← e]

end Refine.Flat
