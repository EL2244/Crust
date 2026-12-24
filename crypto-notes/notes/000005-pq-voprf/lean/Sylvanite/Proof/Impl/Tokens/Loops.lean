import Aeneas
/-! The loops that test or filter the elements of a slice. -/
open Aeneas Aeneas.Std Result ControlFlow

namespace Sylvanite.Impl.Tok
variable {α β : Type}

/-- A search that stops when the test returns `stop`. The test may read the elements before the current one. -/
theorem search_loop (s : Slice α) (stop : Bool) (P : List α → Prop)
    (body : Bool × Usize → Result (ControlFlow (Bool × Usize) Bool))
    (h0 : ¬ P []) (up : ∀ i, P (s.val.take i) → P s.val)
    (h1 : ∀ i, body (stop, i) = ok (done stop))
    (h2 : ∀ i : Usize, s.length ≤ i.val → body (!stop, i) = ok (done !stop))
    (h3 : ∀ (i : Usize) (h : i.val < s.val.length), ¬ P (s.val.take i.val) → body (!stop, i) ⦃ r =>
      ∃ b j, r = cont (b, j) ∧ j.val = i.val + 1 ∧ (b = stop ↔ P (s.val.take i.val ++ [s.val[i.val]])) ⦄) :
    loop body (!stop, 0#usize) ⦃ r => r = stop ↔ P s.val ⦄ := by
  apply loop.spec_decr_nat (fun p : Bool × Usize => s.length - p.2.val)
    (fun p => p.2.val ≤ s.length ∧ (p.1 = stop ↔ P (s.val.take p.2.val)))
  · rintro ⟨b, i⟩ ⟨hi, hb⟩
    dsimp only at hi hb
    by_cases e : b = stop
    · subst e
      rw [h1]
      simpa using up _ (hb.1 rfl)
    obtain rfl : b = !stop := by cases b <;> cases stop <;> simp_all
    by_cases h : i.val < s.val.length
    · apply WP.spec_mono (h3 i h fun p => e (hb.2 p))
      rintro _ ⟨b, j, rfl, hj, hb⟩
      refine ⟨⟨by simp only; scalar_tac, ?_⟩, by simp only; scalar_tac⟩
      simpa only [hj, List.take_succ_eq_append_getElem h] using hb
    · rw [h2 i (by scalar_tac)]
      rw [List.take_of_length_le (by omega)] at hb
      exact (WP.spec_ok _).2 hb
  · simpa using h0

theorem any_loop (s : Slice α) (f : α → Result Bool) (v : α → β) (p : β → Bool) (hf : ∀ x, f x ⦃ b => b = p (v x) ⦄) :
    loop (fun (x : Bool × Usize) => if x.1 then ok (done true) else
      if x.2 < s.len then do
        let e ← s.index_usize x.2
        let b ← f e
        let j ← x.2 + 1#usize
        ok (cont (b, j))
      else ok (done false)) (false, 0#usize) ⦃ r => r = (s.val.map v).any p ⦄ := by
  apply WP.spec_mono (search_loop s true (fun l => (l.map v).any p = true) _ (by simp) ?_ (fun _ => rfl) ?_ ?_)
  · intro r h; exact Bool.eq_iff_iff.2 h
  · intro i h
    obtain ⟨x, m, h⟩ := List.any_eq_true.1 h
    exact List.any_eq_true.2 ⟨x, (List.take_sublist i _).map v |>.subset m, h⟩
  · intro i h
    have : ¬ i < s.len := by scalar_tac
    exact if_neg this
  · intro i h n
    have : i < s.len := by scalar_tac
    simp only [Bool.not_true, Bool.false_eq_true, if_false, this, if_true]
    step as ⟨e, he⟩
    step with hf as ⟨b, hb⟩
    step as ⟨j, hj⟩
    refine ⟨_, _, rfl, hj, ?_⟩
    simp only [Bool.not_eq_true] at n
    rw [List.map_append, List.any_append, n, hb, he]; simp

theorem all_loop (s : Slice α) (f : α → Result Bool) (v : α → β) (p : β → Bool) (hf : ∀ x, f x ⦃ b => b = p (v x) ⦄) :
    loop (fun (x : Bool × Usize) => if x.1 then
      if x.2 < s.len then do
        let e ← s.index_usize x.2
        let b ← f e
        let j ← x.2 + 1#usize
        ok (cont (b, j))
      else ok (done true) else ok (done false)) (true, 0#usize) ⦃ r => r = (s.val.map v).all p ⦄ := by
  apply WP.spec_mono (search_loop s false (fun l => (l.map v).all p = false) _ (by simp) ?_ (fun _ => rfl) ?_ ?_)
  · intro r h; cases r <;> simp_all
  · intro i h
    obtain ⟨x, m, h⟩ := List.all_eq_false.1 h
    exact List.all_eq_false.2 ⟨x, (List.take_sublist i _).map v |>.subset m, h⟩
  · intro i h
    have : ¬ i < s.len := by scalar_tac
    exact if_neg this
  · intro i h n
    have : i < s.len := by scalar_tac
    simp only [Bool.not_false, this, if_true]
    step as ⟨e, he⟩
    step with hf as ⟨b, hb⟩
    step as ⟨j, hj⟩
    refine ⟨_, _, rfl, hj, ?_⟩
    simp only [Bool.not_eq_false] at n
    rw [List.map_append, List.all_append, n, hb, he]; simp

theorem filter_loop (s : Slice α) (f : α → Result Bool) (cl : α → Result α) (hc : ∀ x, cl x = ok x) (v : α → β)
    (p : β → Bool) (hf : ∀ x, f x ⦃ b => b = p (v x) ⦄) (o : alloc.vec.Vec α) (hl : o.length + s.length ≤ Usize.max) :
    loop (fun (x : alloc.vec.Vec α × Usize) =>
      if x.2 < s.len then do
        let e ← s.index_usize x.2
        let b ← f e
        let o ← if b then do
            let e1 ← cl e
            alloc.vec.Vec.push x.1 e1
          else ok x.1
        let j ← x.2 + 1#usize
        ok (cont (o, j))
      else ok (done x.1)) (o, 0#usize) ⦃ r => r.val.map v = o.val.map v ++ (s.val.map v).filter p ⦄ := by
  apply loop.spec_decr_nat (fun x : alloc.vec.Vec α × Usize => s.length - x.2.val)
    (fun x => x.2.val ≤ s.length ∧ x.1.length ≤ o.length + x.2.val ∧
      x.1.val.map v = o.val.map v ++ ((s.val.take x.2.val).map v).filter p)
  · rintro ⟨a, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    split
    · have h : i.val < s.val.length := by scalar_tac
      step as ⟨e, he⟩
      step with hf as ⟨b, hb⟩
      split
      · rename_i t
        simp only [hc, bind_tc_ok]
        step as ⟨a', ha⟩
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, by simp [ha] at *; omega, ?_, by scalar_tac⟩
        simp [hj, List.take_succ_eq_append_getElem h, ha, h3, ← he, ← hb, t, -List.map_take, -List.take_append_getElem]
      · rename_i t
        simp only [bind_tc_ok]
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        simp [hj, List.take_succ_eq_append_getElem h, h3, ← he, ← hb, t, -List.map_take, -List.take_append_getElem]
    · rw [List.take_of_length_le (by scalar_tac)] at h3
      exact (WP.spec_ok _).2 h3
  · simp

theorem vec_clone (I : core.clone.Clone α) (hc : ∀ x, I.clone x = ok x) (v : alloc.vec.Vec α) :
    alloc.vec.CloneVec.clone I v = ok v := by
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := I.clone) (s := v.slice) fun x _ => hc x)
  simp only [alloc.vec.CloneVec.clone, e, bind_tc_ok]

theorem slice_to_vec (I : core.clone.Clone α) (hc : ∀ x, I.clone x = ok x) (s : Slice α) :
    alloc.slice.Slice.to_vec I s ⦃ r => r.val = s.val ⦄ := by
  apply WP.spec_mono (alloc.slice.Slice.to_vec_spec _ s fun x _ => hc x)
  rintro r rfl; rfl

theorem sat_add (a b : U64) : (core.num.U64.saturating_add a b).val = min (a.val + b.val) (2 ^ 64 - 1) := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
  have : UScalar.max .U64 = 2 ^ 64 - 1 := by scalar_tac
  rw [this, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega), min_comm]

theorem sat_sub (a b : U64) : (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  have := a.bv.isLt
  rw [Nat.mod_eq_of_lt (by omega)]; omega

end Sylvanite.Impl.Tok
