import Refine.Flat.Proof.Points
import Rust.Std.Spec
/-! # Loops that change each entry of a slice once, and loops that push one entry at each turn -/
namespace Refine.Flat
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust
variable {T β : Type} [Inhabited T]

theorem each_loop (body : Span × Slice T → Result (ControlFlow (Span × Slice T) (Slice T))) {R R' : T → β → Prop}
    {p q : ℕ → β} (b : Usize) (s : Slice T) (h0 : Pt R s.val b.val p)
    (hs : ∀ (i : Usize) it it' (x : Slice T), i.val < b.val → nextOf it = ok (some i, it') → x.length = b.val →
      R x.val[i.val]! (p i.val) → body (it, x) ⦃ r => ∃ v, R' v (q i.val) ∧ r = cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => Pt R' r.val b.val q ⦄ := by
  refine index_loop body (fun k x => x.length = b.val ∧ ∀ j < b.val, if j < k then R' x.val[j]! (q j) else R x.val[j]! (p j))
    _ _ b _ (by simp) ⟨h0.1, fun j hj => by simpa using h0.2 j hj⟩ ?_ ?_
  · rintro i it it' x hi e ⟨hl, h⟩
    refine spec_mono (hs i it it' x hi e hl (by simpa using h i hi)) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hl' : x.val.length = b.val := hl
    refine ⟨_, rfl, by simpa using hl, fun j hj => ?_⟩
    rw [Slice.set_val_eq]
    by_cases c : j = i.val
    · subst c
      rw [if_pos (by omega), getElem!_pos _ _ (by simp; omega), List.getElem_set_self]; exact hv
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (Ne.symm c), ← getElem!_pos x.val j (by omega)]
      have := h j hj
      by_cases d : j < i.val
      · rw [if_pos d] at this; rwa [if_pos (by omega)]
      · rw [if_neg d] at this; rwa [if_neg (by omega)]
  · rintro it it' x e ⟨hl, h⟩
    exact spec_mono (hd it it' x e) fun _ r => ⟨x, r, hl, fun j hj => by simpa [hj] using h j hj⟩

theorem pushing_loop (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    {R : T → β → Prop} {p : ℕ → β} (b : Usize) (s : alloc.vec.Vec T) (h0 : s.val = [])
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < b.val → nextOf it = ok (some i, it') → x.val.length = i.val →
      body (it, x) ⦃ r => ∃ v y, R v (p i.val) ∧ y.val = x.val ++ [v] ∧ r = cont (it', y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => Pt R r.val b.val p ⦄ := by
  refine index_loop body (fun k x => Pt R x.val k p) _ _ b _ (by simp) (h0 ▸ Pt.nil) ?_ ?_
  · intro i it it' x hi e h
    refine spec_mono (hs i it it' x hi e h.1) ?_
    rintro _ ⟨v, y, hv, hy, rfl⟩
    exact ⟨_, rfl, hy ▸ (h.push hv).congr fun j _ => by rw [Function.update_eq_self]⟩
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun _ r => ⟨x, r, h⟩

theorem Pt.copies {R : T → β → Prop} {x : T} {y : β} (h : R x y) (n : ℕ) : Pt R (List.replicate n x) n fun _ => y :=
  ⟨List.length_replicate, fun i hi => by rwa [getElem!_pos _ _ (List.length_replicate.symm ▸ hi), List.getElem_replicate]⟩

omit [Inhabited T] in
theorem clone_array {N : Usize} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (a : Array T N) :
    (core.clone.CloneArray N inst).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => h x)
  exact e

end Refine.Flat
