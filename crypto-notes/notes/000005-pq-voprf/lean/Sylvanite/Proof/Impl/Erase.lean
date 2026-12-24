import Meta.Num
import Sylvanite.Spec.Code.Erase
import Sylvanite.Gen.Erase
/-! erase.rs: every entry becomes zero and no length changes. -/
open Aeneas Aeneas.Std sylvanite_core Result

namespace Sylvanite.Impl.Api

theorem fill_zero {T} (c : core.clone.Clone T) (x : Slice T) (v : T) (h : c.clone v ⦃ w => w = v ⦄) :
    (do let x1 ← core.slice.Slice.fill c x v
        sylvanite_ct.keep x1
        ok x1) ⦃ r => r.length = x.length ∧ ∀ y ∈ r.val, y = v ⦄ := by
  step with core.slice.Slice.fill.spec c x v h as ⟨r, h1, h2⟩
  step
  exact ⟨h1, fun y hy => List.eq_of_mem_replicate (h2 ▸ hy)⟩

@[step] theorem erase_bytes_spec (x) :
    erase.bytes x ⦃ r => r.length = x.length ∧ ∀ y ∈ r.val, y = 0#u8 ⦄ :=
  fill_zero _ _ _ (by simp)

@[step] theorem erase_words32_spec (x) :
    erase.words32 x ⦃ r => r.length = x.length ∧ ∀ y ∈ r.val, y = 0#u32 ⦄ :=
  fill_zero _ _ _ (by simp)

@[step] theorem erase_words_spec (x) :
    erase.words x ⦃ r => r.length = x.length ∧ ∀ y ∈ r.val, y = 0#u64 ⦄ :=
  fill_zero _ _ _ (by simp)

@[step] theorem erase_digests_spec (x) : erase.digests x ⦃ r => r.length = x.length ∧
    ∀ y ∈ r.val, y = Array.repeat num(digestWords)#usize 0#u64 ⦄ :=
  fill_zero _ _ _ (WP.spec_mono (core.array.CloneArray.clone_spec _ _ fun _ _ => rfl) fun _ h => h.symm)

@[step] theorem erase_outputs_spec (x) : erase.outputs x ⦃ r => r.length = x.length ∧
    ∀ y ∈ r.val, y = Array.repeat num(digestBytes)#usize 0#u8 ⦄ :=
  fill_zero _ _ _ (WP.spec_mono (core.array.CloneArray.clone_spec _ _ fun _ _ => rfl) fun _ h => h.symm)

theorem mem_set_take {α} {P : α → Prop} {l : List α} {i : ℕ} {a : α} (h : ∀ y ∈ l.take i, P y)
    (ha : P a) : ∀ y ∈ (l.set i a).take (i + 1), P y := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  simp only [List.length_take, List.length_set] at hj
  rw [List.getElem_take, List.getElem_set]
  split
  · exact ha
  · exact h _ (List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩)

@[step] theorem erase_elements_spec (x) : erase.elements x ⦃ r => r.length = x.length ∧
    ∀ y ∈ r.val, ∀ w ∈ y.v.val, w = 0#u32 ⦄ := by
  unfold erase.elements
  have : erase.elements_loop x 0#usize ⦃ r => r.length = x.length ∧
      ∀ y ∈ r.val, ∀ w ∈ y.v.val, w = 0#u32 ⦄ := by
    unfold erase.elements_loop
    apply loop.spec_decr_nat (fun (p : Slice _ × Usize) => x.length - p.2.val)
      (fun p => p.1.length = x.length ∧ p.2.val ≤ x.length ∧
        ∀ y ∈ p.1.val.take p.2.val, ∀ w ∈ y.v.val, w = 0#u32)
    · rintro ⟨s, i⟩ ⟨h1, h2, h3⟩
      unfold erase.elements_loop.body
      dsimp only at *
      split
      · step as ⟨s1, hs1⟩
        step as ⟨j, hj⟩
        refine ⟨by simp [hs1, ← h1], by scalar_tac, ?_, by scalar_tac⟩
        rw [hs1, hj, Slice.set_val_eq]
        exact mem_set_take h3 fun w hw => by simpa using hw
      · simp only [WP.spec_ok]
        exact ⟨h1, by rwa [List.take_of_length_le (by scalar_tac)] at h3⟩
    · simp
  step with this as ⟨r, h1, h2⟩
  step
  exact ⟨h1, h2⟩

theorem filled_of {α} {v : alloc.vec.Vec α} {s : Slice α} {z} (l : s.length = v.slice.length)
    (h : ∀ y ∈ s.val, y = z) : (⟨s⟩ : alloc.vec.Vec α) = each (fun _ => z) v := by
  apply alloc.vec.Vec.ext
  rw [each, alloc.vec.Vec.from_val, List.map_const']
  exact List.eq_replicate_iff.2 ⟨l, h⟩

@[step] theorem erase_strings_spec (x) :
    erase.strings x ⦃ r => r.val = x.val.map (each fun _ => 0#u8) ⦄ := by
  unfold erase.strings erase.strings_loop
  apply loop.spec_decr_nat (fun (p : Slice _ × Usize) => x.length - p.2.val)
    (fun p => p.2.val ≤ x.length ∧
      p.1.val = (x.val.take p.2.val).map (each fun _ => 0#u8) ++ x.val.drop p.2.val)
  · rintro ⟨s, i⟩ ⟨h2, h3⟩
    have h1 : s.length = x.length := by
      have := congrArg List.length h3
      simp only [List.length_append, List.length_map, List.length_take, List.length_drop] at this
      dsimp only at h2; scalar_tac
    unfold erase.strings_loop.body
    dsimp only at *
    split
    · have hi : i.val < x.val.length := by scalar_tac
      step as ⟨v, back, hv, hb⟩
      simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
      step as ⟨s1, hl, hs1⟩
      step as ⟨j, hj⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have e : v = x.val[i.val] := by
        rw [hv]; simp only [h3]
        rw [List.getElem_append_right (by simp)]; simp [Nat.min_eq_left hi.le]
      rw [hb, hj, Slice.set_val_eq, filled_of hl hs1, h3, List.take_succ_eq_append_getElem hi,
        List.drop_eq_getElem_cons hi, List.set_append_right _ _ (by simp), e, List.map_append,
        List.length_map, List.length_take, Nat.min_eq_left hi.le, Nat.sub_self, List.set_cons_zero,
        List.append_assoc]
      rfl
    · simp only [WP.spec_ok]
      rw [h3, List.take_of_length_le (by scalar_tac), List.drop_of_length_le (by scalar_tac),
        List.append_nil]
  · simp

theorem filled_elements {v : alloc.vec.Vec (fp.Fp num(limbs)#usize)} {s} (l : s.length = v.slice.length)
    (h : ∀ y ∈ s.val, ∀ w ∈ y.v.val, w = 0#u32) : (⟨s⟩ : alloc.vec.Vec _) = each (fun _ => zeroF) v :=
  filled_of l fun ⟨y⟩ hy => congrArg fp.Fp.mk (Aeneas.Std.Array.ext _ _ (by
    rw [Array.repeat_val]; exact List.eq_replicate_iff.2 ⟨by simp, h _ hy⟩))

end Sylvanite.Impl.Api
