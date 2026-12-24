import Refine.GlazeLasting.Proof.Code.Weights
import Refine.GlazeLasting.Proof.Code.Poly
import Refine.GlazeLasting.Proof.Use.Code
import Refine.MoulinCore.Proof.Secret
/-! # signed, weighed, total, extend and complete -/
noncomputable section
namespace Refine.GlazeLasting.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset
open Refine.Moulin (secret_deref secret_deref_mut secret_new)
variable [L : Arith.Laws]

/-- The array holds the values with the signs of their weights. -/
def Turned (M : Usize) (a : Std.Array zq.Zq M) (v : List ZQ) : Prop := ∀ j < M.val, IsZ a.val[j]! (turned M.val v j)
theorem signed_spec (M : Usize) (x : Slice zq.Zq) {u v : List ZQ} (h : AreZ x.val u) (fit : u.length ≤ M.val)
    (e : ∀ j < M.val, u.getD j 0 = v.getD j 0) : code.signed M x ⦃ (a : Std.Array zq.Zq M) => Turned M a v ⦄ := by
  have hl := h.length
  unfold code.signed code.signed_loop
  simp only [secret_new, bind_tc_ok]
  refine spec_mono (fill_loop _ (fun j z => IsZ z (turned M.val u j)) 0#usize x.len (Array.repeat M zq.Zq.ZERO) (by simp) (by simp; omega) ?_ ?_) ?_
  · intro j it it' a _ hj en _ _
    have hj : j.val < x.val.length := by simpa using hj
    unfold code.signed_loop.body
    simp only [en, bind_tc_ok, secret_deref_mut, lift]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    have hz := h.get hj
    have par : (i1 &&& 1#usize = 0#usize) ↔ (M.val - 1 - j.val) % 2 = 0 := by
      rw [UScalar.eq_equiv, UScalar.val_and, show (1#usize).val = 1 from rfl, Nat.and_one_is_mod, e1, ei]; rfl
    have la : a.val.length = M.val := a.property
    split
    · next c =>
      step as ⟨z, ez⟩
      step as ⟨a1, ea⟩
      exact ⟨z, by rw [ez, turned, sg, if_pos (par.1 c), ← bang_z]; simpa using hz, by rw [ea]⟩
    · next c =>
      step as ⟨z, ez⟩
      step with L.neg (ez ▸ hz) as ⟨z1, ez1⟩
      step as ⟨a1, ea⟩
      exact ⟨z1, by rw [turned, sg, if_neg (fun k => c (par.2 k)), ← bang_z]; simpa using ez1, by rw [ea]⟩
  · intro it it' a en
    unfold code.signed_loop.body
    simp [en]
  · rintro a ⟨h1, h2⟩ j hj
    rw [turned, ← e j hj]
    by_cases c : j < x.val.length
    · exact h1 j (by simp) (by simpa using c)
    · rw [h2 j (.inr (by simpa using c)), Array.repeat_val, rep_get _ hj, List.getD_eq_default _ _ (by omega), mul_zero]; exact L.zero

theorem weighed_spec {M : Usize} (a : Std.Array zq.Zq M) (k : Std.Array U64 M) {f : ℕ → ZQ} {w : ℕ → ℕ} (few : M.val ≤ 64)
    (ha : ∀ j < M.val, IsZ a.val[j]! (f j)) (hk : ∀ j < M.val, (k.val[j]!).val = w j) (hw : ∀ j < M.val, w j < 2 ^ 50) :
    code.weighed a k ⦃ z => IsZ z (∑ j ∈ range M.val, (w j : ℕ) * f j) ⦄ := by
  unfold code.weighed code.weighed_loop
  have la : a.val.length = M.val := a.property
  have lk : k.val.length = M.val := k.property
  refine spec_bind (index_loop _ (fun j s => IsSum j s (∑ i ∈ range j, (w i : ℕ) * f i)) (fun s => IsSum M.val s (∑ i ∈ range M.val, (w i : ℕ) * f i))
    _ _ _ (by simp) (by simpa using L.sum_zero) ?_ ?_) fun s hs => L.reduce hs (by omega)
  · intro j it it' s hj en hs
    unfold code.weighed_loop.body
    simp only [en, bind_tc_ok]
    step as ⟨z, ez⟩
    step as ⟨i, ei⟩
    have vz : IsZ z (f j.val) := by rw [ez, ← getElem!_pos a.val j.val (by omega)]; exact ha _ hj
    have vi : i.val = w j.val := by rw [ei, ← getElem!_pos k.val j.val (by omega)]; exact hk _ hj
    step with L.add_small i hs vz (vi ▸ hw _ hj) (by omega) as ⟨s1, e1⟩
    exact ⟨s1, rfl, by rw [sum_range_succ, ← vi]; exact e1⟩
  · intro it it' s en hs
    unfold code.weighed_loop.body
    simp only [en, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs⟩

omit L in
theorem getD_take (v : List ZQ) {n j : ℕ} (h : j < n) : (v.take n).getD j 0 = v.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]
theorem total_ok (x : Slice zq.Zq) (v : List ZQ) (h : AreZ x.val v) (hl : 23 ≤ v.length) : code.total x ⦃ z => IsZ z (total v) ⦄ := by
  have := h.length
  obtain ⟨t, et, ht⟩ := total_table
  unfold code.total
  simp only [opened_ok, bind_tc_ok]
  step as ⟨s, es⟩
  have hs : AreZ s.val (v.take 23) := by rw [es]; simpa [List.slice] using h.take 23
  step with signed_spec 23#usize s (v := v) hs (by simp) (fun j hj => getD_take v hj) as ⟨a, ha⟩
  simp only [secret_deref, bind_tc_ok, et]
  rw [total_eq]
  exact weighed_spec a t (by simp) ha ht fun j hj => tot_small j hj 12 le_rfl

theorem extend_ok (x : Slice zq.Zq) (v : List ZQ) (h : AreZ x.val v) (hl : 23 ≤ v.length) : code.extend x ⦃ a => IsCols a (extend v) ⦄ := by
  have := h.length
  obtain ⟨t, et, ht⟩ := from_opened
  unfold code.extend code.extend_loop
  simp only [opened_ok, bind_tc_ok]
  step as ⟨s, es⟩
  have hs : AreZ s.val (v.take 23) := by rw [es]; simpa [List.slice] using h.take 23
  step with signed_spec 23#usize s (v := v) hs (by simp) (fun j hj => getD_take v hj) as ⟨a, ha⟩
  step as ⟨s1, back, e1, l1, eb⟩
  step as ⟨s2, e2, l2⟩
  step as ⟨s3, e3⟩
  refine spec_mono (fill_loop _ (fun c z => ∀ hc : c < 31, IsZ z (extend v ⟨c, hc⟩)) 23#usize params.COLUMNS (back s3) (by simp) (by simp) ?_ ?_) ?_
  · intro c it it' o lo hc en _ _
    have hc : c.val < 31 := by simpa using hc
    have lo : 23 ≤ c.val := lo
    unfold code.extend_loop.body
    simp only [en, bind_tc_ok, secret_deref, et, opened_ok]
    step as ⟨i1, ei⟩
    step as ⟨a2, ea⟩
    have lt : t.val.length = 8 := by simpa using t.property
    step with weighed_spec a a2 (w := fun j => wt 23 (j + 1) (24 + (c.val - 23))) (by simp) ha (fun j hj => by
      rw [ea, ← getElem!_pos t.val i1.val (by omega), ht _ (by simp; omega) j hj, ei]; rfl) (fun j hj => opened_small _ (by omega) j hj) as ⟨z, ez⟩
    step as ⟨a3, e3⟩
    exact ⟨z, fun _ => by rw [extend_high v ⟨_, hc⟩ lo]; exact ez, by rw [e3]⟩
  · intro it it' a en
    unfold code.extend_loop.body
    simp [en]
  · rintro r ⟨h1, h2⟩
    refine .of_get fun c => ?_
    by_cases lo : c.val < 23
    · rw [h2 _ (.inl lo), extend_low v c lo, ← bang_z, eb, e3,
        List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp only [Slice.length] at l2; omega, by simp⟩, e2, Nat.sub_zero,
        List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Nat.zero_add]
      exact h.get! (by omega)
    · exact h1 c (by simpa using lo) (by simp) c.2

theorem complete_ok (x : Slice zq.Zq) (v : List ZQ) (z t) (h : AreZ x.val v) (hl : 22 ≤ v.length) (hz : IsZ z t) :
    code.complete x z ⦃ a => IsCols a (complete v t) ⦄ := by
  have := h.length
  obtain ⟨k, ek, hk⟩ := total_table
  unfold code.complete
  simp only [free_ok, bind_tc_ok, secret_new, secret_deref, secret_deref_mut, ek]
  step as ⟨s1, back, e1, l1, eb⟩
  step as ⟨s2, e2, l2⟩
  step as ⟨s3, e3⟩
  have full (a : Std.Array zq.Zq 23#usize) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice zq.Zq)) a () =
    ok a.to_slice := rfl
  simp only [full, bind_tc_ok]
  have lb : (back s3).val.length = 23 := by simpa using (back s3).property
  have hb : AreZ (back s3).val (v.take 22 ++ [0]) := by
    refine .of_get (by simp [lb]; omega) fun i hi => ?_
    simp only [Slice.length] at l2
    rw [eb, e3]
    by_cases c : i < 22
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩, e2, Nat.sub_zero,
        List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Nat.zero_add, bang_z, List.getD_append _ _ _ _ (by simp; omega), getD_take v c, ← bang_z]
      exact h.get! (by omega)
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), Array.repeat_val, rep_get _ (show i < (23#usize).val by simp; omega), bang_z,
        List.getD_append_right _ _ _ _ (by simp; omega), show i - (v.take 22).length = 0 by simp; omega]
      exact L.zero
  step with total_ok (back s3).to_slice (v.take 22 ++ [0]) (by rw [Array.val_to_slice]; exact hb) (by simp; omega) as ⟨z0, e0⟩
  step with L.sub hz e0 as ⟨z1, ez1⟩
  step as ⟨i3, ei3⟩
  step with L.from_u64 i3 as ⟨z2, ez2⟩
  step with L.inverse ez2 as ⟨z3, ez3⟩
  step with L.mul ez1 ez3 as ⟨z4, ez4⟩
  step as ⟨a6, e6⟩
  have v3 : i3.val = tot 22 12 := by rw [← hk 22 (by omega), ei3, getElem!_pos k.val 22 (by simpa using k.property ▸ (by decide : 22 < (23#usize).val))]
  have l22 : (v.take 22).length = 22 := by simp; omega
  refine extend_ok _ _ ?_ (by simp; omega)
  rw [Array.val_to_slice, e6, Array.set_val_eq]
  refine (hb.set ez4 _).congr ?_
  rw [show (22#usize).val = 22 from rfl, List.set_append_right _ _ (by omega), l22, last, total_unit, v3, total_push _ l22, mul_zero, add_zero, div_eq_mul_inv]
  rfl
end Refine.GlazeLasting.Code
