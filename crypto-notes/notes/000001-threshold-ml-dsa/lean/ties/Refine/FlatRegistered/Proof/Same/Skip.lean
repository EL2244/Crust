-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Fixed
import Rust.FlatVerifyRegistered.Funs.BooleanForms
/-! # The skip round and the Lagrange weights -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Aggregate.Iop.Inner Refine.Aggregate Refine.Flat Refine.Flat.Forms aggregate_flat_verify_registered
open Aggregate.Iop.Fields (K)

/-- The values of the subspace polynomials at z. -/
def AtIs (a : Array e.E 7#usize) (z : L) : Prop := Pt IsL a.val 7 (Forms.sub z)

variable {B : Bool8 K L} {z : L} {a : Array e.E 7#usize} {t : ℕ → L}

set_option maxRecDepth 4000 in
theorem subspace_values_spec (x : e.E) : boolean.forms.subspace_values x ⦃ r => AtIs r (toL x) ⦄ := by
  unfold boolean.forms.subspace_values boolean.forms.subspace_values_loop
  refine range_loop _ 6 (fun i (y : Array e.E 7#usize) => Pt IsL (y.val.take (i + 1)) (i + 1) (sub (toL x))) _ _ _ rfl (by simp)
    ⟨rfl, fun i hi => by obtain rfl : i = 0 := by simpa using hi
                         rfl⟩ ?_ ?_
  · intro i it it' y hi h hy
    simp only [boolean.forms.subspace_values_loop.body, h, bind_tc_ok]
    have hl : y.val.length = 7 := by simp
    have g : y.index_usize i ⦃ u => toL u = sub (toL x) i.val ⦄ := by
      step as ⟨u, hu⟩
      have := hy.get (i := i.val) (by simp; omega)
      rwa [List.getElem_take, ← hu] at this
    step with g as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step with g as ⟨u', hu'⟩
    step as ⟨w, hw⟩
    step with STEP_is.array_at i hi as ⟨c, hc⟩
    step with E_mul_k_spec as ⟨r, hr⟩
    step as ⟨j, hj⟩
    step as ⟨y', hy'⟩
    refine ⟨y', rfl, ?_⟩
    have e : y'.val.take (i.val + 1 + 1) = y.val.take (i.val + 1) ++ [r] := by
      rw [hy', Array.set_val_eq, hj, List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by omega)]
      rfl
    rw [e]
    refine (hy.push (y := sub (toL x) (i.val + 1)) ?_).congr fun j _ => by rw [Function.update_eq_self]
    rw [IsL, hr, hw, hv, hu, hu', hc.up, sub]
  · intro it y h hy
    simp only [boolean.forms.subspace_values_loop.body, h, bind_tc_ok]
    exact ⟨y, rfl, by rwa [List.take_of_length_le (by simp)] at hy⟩

theorem side_spec (ha : AtIs a z) (k h : Usize) (hk : k.val < 6) (hh : h.val < 2 ^ (6 - k.val)) :
    boolean.forms.side a k h ⦃ r => toL r = sub z k.val + up (1 ^^^ whatW k.val h.val) ⦄ := by
  unfold boolean.forms.side
  step with Pt.array_at ha k (by omega) as ⟨u, hu⟩
  step with what_spec k h hk hh as ⟨w, hw⟩
  simp only [lift, bind_tc_ok]
  step as ⟨v, hv⟩
  step as ⟨r, hr⟩
  rw [hr, hu, hv, toK, UScalar.val_xor, hw]
  rfl

theorem skip_fold_spec (ha : AtIs a z) (g : Slice e.E) (k : Usize) (hk : k.val < 6)
    (hg : Pt IsL g.val (2 ^ (6 - k.val)) (folded z t k.val)) :
    boolean.forms.skip_fold g a k ⦃ r => Pt IsL r.val (2 ^ (6 - (k.val + 1))) (folded z t (k.val + 1)) ⦄ := by
  have all : ∀ k < 6, 2 ^ (6 - k) = 2 * 2 ^ (5 - k) ∧ 2 ^ (6 - (k + 1)) = 2 ^ (5 - k) ∧ 2 ^ (5 - k) ≤ 32 := by decide
  obtain ⟨e1, e2, e3⟩ := all _ hk
  have hl := hg.1
  unfold boolean.forms.skip_fold boolean.forms.skip_fold_loop
  step as ⟨half, hh⟩
  have hh : half.val = 2 ^ (5 - k.val) := by scalar_tac
  rw [e2]
  refine range_loop _ (2 ^ (5 - k.val)) (fun i (y : alloc.vec.Vec e.E) => Pt IsL y.val i (folded z t (k.val + 1))) _ _ _ hh
    (by simp) Pt.nil ?_ ?_
  · intro i it it' y hi h hy
    simp only [boolean.forms.skip_fold_loop.body, h, bind_tc_ok]
    step as ⟨j, hj⟩
    step with hg.at j (by omega) as ⟨low, hlow⟩
    step as ⟨j', hj'⟩
    step as ⟨j2, hj2⟩
    step with hg.at j2 (by omega) as ⟨high, hhigh⟩
    step as ⟨j3, hj3⟩
    step with side_spec ha k j3 hk (by omega) as ⟨s, hs⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step with hy.pushed (by omega) (x := w) (by
      rw [IsL, hw, hv, hu, hs, hlow, hhigh, hj3, hh, hj, hj2, hj', folded_step z t hk]) as ⟨y', hy'⟩
    exact ⟨y', rfl, hy'⟩
  · intro it y h hy
    simp only [boolean.forms.skip_fold_loop.body, h, bind_tc_ok]
    exact ⟨y, rfl, hy⟩

theorem with_sum_spec (g : alloc.vec.Vec e.E) (hg : Pt IsL g.val 63 t) :
    boolean.forms.with_sum g ⦃ r => Pt IsL r.val 64 fun m => if m < 63 then t m else ∑ l ∈ range 63, t l ⦄ := by
  unfold boolean.forms.with_sum boolean.forms.with_sum_loop
  refine WP.spec_bind (range_loop _ 63 (fun i x => toL x = ∑ l ∈ range i, t l) (fun x => toL x = ∑ l ∈ range 63, t l) _ _
    (by simpa using hg.1) (by simp) (by simp [toL_ZERO]) ?_ ?_) fun s hs => ?_
  · intro i it it' x hi h hx
    simp only [boolean.forms.with_sum_loop.body, h, bind_tc_ok]
    step with hg.vec_at i hi as ⟨u, hu⟩
    step with plus_spec as ⟨w, hw⟩
    exact ⟨w, rfl, by rw [hw, hx, hu, sum_range_succ]⟩
  · intro it x h hx
    simp only [boolean.forms.with_sum_loop.body, h, bind_tc_ok]
    exact ⟨x, rfl, hx⟩
  · exact (hg.congr fun i hi => (if_pos hi).symm).pushed (by norm_num) hs

theorem skip_value_of (hB : Words B) (g : alloc.vec.Vec e.E) (hg : Pt IsL g.val 63 t) (ha : AtIs a z) :
    boolean.forms.skip_value g a ⦃ r => toL r = B.skip (fun i => t i) z ⦄ := by
  unfold boolean.forms.skip_value boolean.forms.skip_value_loop
  step with with_sum_spec g hg as ⟨g1, h1⟩
  set t' := fun m => if m < 63 then t m else ∑ l ∈ range 63, t l
  refine WP.spec_bind (range_loop _ 6 (fun i (y : alloc.vec.Vec e.E) => Pt IsL y.val (2 ^ (6 - i)) (folded z t' i))
    (fun y => Pt IsL y.val 1 (folded z t' 6)) _ _ rfl (by simp)
    (h1.congr fun i _ => by simp [folded, weight]) ?_ ?_) fun g2 h2 => ?_
  · intro i it it' y hi h hy
    simp only [boolean.forms.skip_value_loop.body, h, bind_tc_ok]
    step with skip_fold_spec ha _ i hi hy.deref as ⟨y', hy'⟩
    exact ⟨y', rfl, hy'⟩
  · intro it y h hy
    simp only [boolean.forms.skip_value_loop.body, h, bind_tc_ok]
    exact ⟨y, rfl, hy⟩
  · step with h2.vec_at 0#usize (by simp) as ⟨u, hu⟩
    step with Pt.array_at ha 6#usize (by simp) as ⟨v, hv⟩
    step as ⟨r, hr⟩
    rw [hr, hu, hv, skip_eq hB]
    simp [folded]

theorem lagrange_split_spec (ha : AtIs a z) (lag : Slice e.E) (k : Usize) (hk : k.val < 6)
    (hg : Pt IsL lag.val (2 ^ (5 - k.val)) (upper z (k.val + 1))) :
    boolean.forms.lagrange_split lag a k ⦃ r => Pt IsL r.val (2 * 2 ^ (5 - k.val)) (upper z k.val) ⦄ := by
  have all : ∀ k < 6, 2 ^ (6 - k) = 2 * 2 ^ (5 - k) ∧ 2 ^ (5 - k) ≤ 32 := by decide
  obtain ⟨e1, e3⟩ := all _ hk
  have hl := hg.1
  unfold boolean.forms.lagrange_split boolean.forms.lagrange_split_loop
  step as ⟨c, hc⟩
  refine range_loop _ (2 ^ (5 - k.val)) (fun i (y : alloc.vec.Vec e.E) => Pt IsL y.val (2 * i) (upper z k.val)) _ _ _
    (by simpa using hl) (by simp) Pt.nil ?_ ?_
  · intro i it it' y hi h hy
    simp only [boolean.forms.lagrange_split_loop.body, h, bind_tc_ok]
    step with hg.at i hi as ⟨u, hu⟩
    step with side_spec ha k i hk (by omega) as ⟨s, hs⟩
    step as ⟨low, hlow⟩
    step with hy.pushed (by omega) (x := low) (by
      rw [IsL, hlow, hu, hs, upper_step z hk, factor_even, Nat.mul_div_cancel_left _ (by norm_num)]) as ⟨y1, h1⟩
    step with hg.at i hi as ⟨u', hu'⟩
    step as ⟨w, hw⟩
    step with h1.pushed (by omega) (x := w) (by
      rw [IsL, hw, hlow, hu, hs, hu', upper_step z hk, factor_odd, show (2 * i.val + 1) / 2 = i.val by omega]; ring) as ⟨y2, h2⟩
    exact ⟨y2, rfl, h2⟩
  · intro it y h hy
    simp only [boolean.forms.lagrange_split_loop.body, h, bind_tc_ok]
    exact ⟨y, rfl, hy⟩

theorem lagrange_of (hB : Words B) (ha : AtIs a z) : boolean.forms.lagrange a ⦃ r => Pt IsL r.val 64 (B.lag z) ⦄ := by
  unfold boolean.forms.lagrange boolean.forms.lagrange_loop
  step as ⟨one, h1⟩
  step with (Pt.nil (R := IsL) (p := upper z 6)).pushed (v := alloc.vec.Vec.new e.E) (by norm_num) (x := one)
    (by simp [IsL, h1, upper]) as ⟨v, hv⟩
  refine range_loop _ 6 (fun i (y : alloc.vec.Vec e.E) => Pt IsL y.val (2 ^ i) (upper z (6 - i))) _ _ _ rfl (by simp) hv ?_ ?_
  · intro i it it' y hi h hy
    simp only [boolean.forms.lagrange_loop.body, h, bind_tc_ok]
    step as ⟨k, hk⟩
    have e : 5 - k.val = i.val := by omega
    step with lagrange_split_spec ha _ k (by omega) (by rw [e, show k.val + 1 = 6 - i.val by omega]; exact hy.deref) as ⟨y', hy'⟩
    exact ⟨y', rfl, by rwa [e, ← pow_succ', show k.val = 6 - (i.val + 1) by omega] at hy'⟩
  · intro it y h hy
    simp only [boolean.forms.lagrange_loop.body, h, bind_tc_ok]
    exact ⟨y, rfl, hy.congr fun i hi => by rw [lag_eq hB z hi, ← upper_zero]⟩

end Refine.FlatRegistered.Code
