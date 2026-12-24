import Refine.GyreHelpedBatch.Statement.Values
import Refine.GyreHelped.Proof.Field
/-! # Inner products and weights -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)

theorem cast64 (a : U32) : (UScalar.cast .U64 a).val = a.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := a.hBounds; simp at this ⊢; omega)
theorem dot_spec {x y : List Fq} (row values : Slice U32) (hr : Holds row.val x) (hv : Holds values.val y)
    (h : x.length ≤ y.length) : pack.dot row values ⦃ r => Is r (∑ i ∈ range x.length, x.getD i 0 * y.getD i 0) ⦄ := by
  have hl := hr.length
  have hl' := hv.length
  unfold pack.dot pack.dot_loop
  refine WP.spec_bind (index_loop _ (fun k (s : U64) => s.val ≤ q + k % 32 * 2 ^ 46 ∧
      (s.val : Fq) = ∑ i ∈ range k, x.getD i 0 * y.getD i 0) (fun s : U64 => s.val ≤ q + 31 * 2 ^ 46 ∧
      (s.val : Fq) = ∑ i ∈ range x.length, x.getD i 0 * y.getD i 0) _ _ _ (by simp) (by simp) ?_ ?_) fun s hs => ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hi : i.val < row.val.length := by simpa using hi
    simp only [pack.dot_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step with slice_get as ⟨a, ha⟩
    step with slice_get as ⟨b, hb⟩
    have ha' : Is a (x.getD i.val 0) := ha ▸ hr.getD hi
    have hb' : Is b (y.getD i.val 0) := hb ▸ hv.getD (by omega)
    have la := ha'.lt
    have lb := hb'.lt
    have ca := cast64 a
    have cb := cast64 b
    have hp : a.val * b.val ≤ 2 ^ 46 := by
      have : a.val * b.val ≤ 2 ^ 23 * 2 ^ 23 := Nat.mul_le_mul (by unfold q at la; omega) (by unfold q at lb; omega)
      simpa using this
    have hq : q < 2 ^ 23 := by decide
    have hm : i.val % 32 < 32 := Nat.mod_lt _ (by decide)
    step as ⟨p, ep⟩
    rw [ca, cb] at ep
    step as ⟨t, et⟩
    step as ⟨m, em⟩
    have key : (t.val : Fq) = ∑ j ∈ range (i.val + 1), x.getD j 0 * y.getD j 0 := by
      rw [sum_range_succ, et, ep, Nat.cast_add, Nat.cast_mul, h2, ha'.cast, hb'.cast]
    split
    · step as ⟨u, eu⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [cast64, eu]; have := Nat.mod_lt t.val (show 0 < q by decide); omega
      · rw [cast64, eu, ZMod.natCast_mod, key]
    · rename_i c
      have : i.val % 32 ≠ 31 := fun h' => c (by apply UScalar.eq_of_val_eq; rw [em, h']; rfl)
      refine ⟨_, rfl, ?_, key⟩
      omega
  · rintro it it' s e ⟨h1, h2⟩
    simp only [pack.dot_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, ?_, ?_⟩
    · have : row.len.val % 32 ≤ 31 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _)
    · rwa [show row.len.val = x.length by simpa using hl] at h2
  · have hq : q < 2 ^ 23 := by decide
    refine WP.spec_mono (Mldsa.reduce_spec s (by omega)) fun r hr => ?_
    rw [← hs.2]; exact is_mod hr

/-- The place of a target among distinct nodes, or their count. -/
theorem node_spec {x : List Fq} {a} (nodes : Slice U32) (hn : Holds nodes.val x) (hx : x.Nodup) (t : U32) (ht : Is t a) :
    pack.weights_loop1_loop0 ⟨0#usize, nodes.len⟩ nodes t nodes.len ⦃ r => r.val = x.idxOf a ⦄ := by
  have hl := hn.length
  unfold pack.weights_loop1_loop0
  refine index_loop _ (fun k (r : Usize) => r.val = if x.idxOf a < k then x.idxOf a else x.length) _ _ _ _ (by simp)
    (by simpa using hl) ?_ ?_
  · rintro j it it' r hj e h
    have hj : j.val < nodes.val.length := by simpa using hj
    simp only [pack.weights_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with slice_get as ⟨v, hv⟩
    have h1 := hn.get (hl ▸ hj)
    rw [← hv] at h1
    split
    · rename_i c
      have e1 : x[j.val]'(hl ▸ hj) = a := by rw [← h1.cast, c, ht.cast]
      have : x.idxOf a = j.val := by rw [← e1]; exact hx.idxOf_getElem _ _
      exact ⟨_, rfl, by rw [this, if_pos (by omega)]⟩
    · rename_i c
      have : x.idxOf a ≠ j.val := by
        intro h'
        have h2 : x[j.val]'(hl ▸ hj) = a := by simp only [← h']; exact List.getElem_idxOf _
        exact c (UScalar.eq_of_val_eq (by rw [h1, ht, h2]))
      refine ⟨_, rfl, ?_⟩
      rw [h]; split <;> split <;> omega
  · rintro it it' r e h
    simp only [pack.weights_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, ?_⟩
    rw [h, show nodes.len.val = x.length by simpa using hl]
    have := List.idxOf_le_length (a := a) (l := x)
    split <;> omega
theorem prod_erase {x : List Fq} (hx : x.Nodup) (i : Fin x.length) (f : Fq → Fq) :
    ∏ j ∈ univ.erase i, f x[j] = ∏ b ∈ x.toFinset.erase x[i.val], f b := by
  have inj : Function.Injective fun j : Fin x.length => x[j] := fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hx).1 h)
  rw [← prod_image (s := univ.erase i) (g := fun j : Fin x.length => x[j]) (f := f) inj.injOn, image_erase inj]
  congr 2
  ext b
  simp [List.mem_iff_getElem, Fin.exists_iff]
theorem weight_self {s : Finset Fq} (a : Fq) : ∏ b ∈ s.erase a, (a - b) * (a - b)⁻¹ = 1 :=
  prod_eq_one fun _ hb => mul_inv_cancel₀ (sub_ne_zero.2 (ne_of_mem_erase hb).symm)
theorem weight_other {s : Finset Fq} {a t : Fq} (ht : t ∈ s) (h : t ≠ a) : ∏ b ∈ s.erase a, (t - b) * (a - b)⁻¹ = 0 :=
  prod_eq_zero (mem_erase.2 ⟨h, ht⟩) (by simp)
/-- The weights at any targets, nodes among them. -/
theorem weights_all [Wide] {x y : List Fq} (nodes targets : Slice U32) (hn : Holds nodes.val x) (ht : Holds targets.val y)
    (hx : x.Nodup) (hs : Small x) (hs' : Small y) : pack.weights nodes targets ⦃ r =>
      Rows r.val (y.map fun t => x.map fun a => ∏ b ∈ x.toFinset.erase a, (t - b) * (a - b)⁻¹) ⦄ := by
  have hl := hn.length
  unfold pack.weights pack.weights_loop0 pack.weights_loop1
  refine WP.spec_bind (push_loop _ (fun i r => ∀ hi : i < x.length, Is r (∏ j ∈ univ.erase (⟨i, hi⟩ : Fin x.length), (x[i] - x[j]))⁻¹) _ _ rfl ?_ ?_)
    fun den hden => ?_
  · intro i it it' v hi e hv
    have hi : i.val < x.length := by simpa [← hl] using hi
    simp only [pack.weights_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with denominator_spec nodes hn i hi as ⟨d, hd⟩
    step with inverse_is hd as ⟨u, hu⟩
    step as ⟨w, hw⟩
    exact ⟨u, w, fun _ => hu, hw, rfl⟩
  · intro it it' v e
    simp [pack.weights_loop0.body, e]
  refine WP.spec_mono (push_loop _ (fun t (row : alloc.vec.Vec U32) => ∀ h : t < y.length, Holds row.val
    (x.map fun a => ∏ b ∈ x.toFinset.erase a, (y[t] - b) * (a - b)⁻¹)) _ _ rfl ?_ ?_) fun r hr => ?_
  · intro t it it' v hi e hv
    have hi : t.val < targets.val.length := by simpa using hi
    have hi' : t.val < y.length := ht.length ▸ hi
    simp only [pack.weights_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with slice_get as ⟨a, ha⟩
    have ha' : Is a y[t.val] := ha ▸ ht.get hi'
    step with node_spec nodes hn hx a ha' as ⟨n, hn'⟩
    unfold pack.weights_loop1_loop1
    refine WP.spec_bind (push_loop _ (fun i r => ∀ hi : i < x.length,
      Is r (∏ b ∈ x.toFinset.erase x[i], (y[t.val] - b) * (x[i] - b)⁻¹)) _ _ rfl ?_ ?_) fun row hrow => ?_
    · intro i it it' w hi e hw
      have hi0 : i.val < nodes.val.length := by simpa using hi
      have hi : i.val < x.length := hl ▸ hi0
      simp only [pack.weights_loop1_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
      split
      · rename_i c
        have c : x.idxOf y[t.val] < x.length := by rw [← hn', ← hl]; simpa using c
        have e1 : x[x.idxOf y[t.val]] = y[t.val] := List.getElem_idxOf _
        split
        · rename_i c'
          step as ⟨w', hw'⟩
          refine ⟨_, w', fun _ => ?_, hw', rfl⟩
          have : x[i.val] = y[t.val] := by rw [← e1]; congr 1; rw [c', hn']
          rw [this, weight_self]; rfl
        · rename_i c'
          step as ⟨w', hw'⟩
          refine ⟨_, w', fun _ => ?_, hw', rfl⟩
          rw [weight_other (by simpa using List.idxOf_lt_length_iff.1 c)]
          · rfl
          · intro h'
            apply c'
            apply UScalar.eq_of_val_eq
            rw [hn', h', hx.idxOf_getElem]
      · step with vec_get as ⟨d, hd⟩
        step with numerator_spec nodes hn a ha' i hi d (hd ▸ hden.2 _ (by simpa using hi0) hi) as ⟨m, hm⟩
        step as ⟨w', hw'⟩
        refine ⟨m, w', fun _ => ?_, hw', rfl⟩
        rw [← prod_erase hx ⟨i.val, hi⟩ fun b => (y[t.val] - b) * (x[i.val] - b)⁻¹]
        rwa [prod_mul_distrib, prod_inv_distrib, mul_comm]
    · intro it it' v e
      simp [pack.weights_loop1_loop1.body, e]
    step as ⟨o, ho⟩
    refine ⟨row, o, fun _ => holds_iff.2 ⟨by simpa [hl] using hrow.1, fun i h => ?_⟩, ho, rfl⟩
    have h' : i < x.length := by simpa using h
    simpa using hrow.2 i (by simpa [hl] using h') h'
  · intro it it' v e
    simp [pack.weights_loop1.body, e]
  · have hr1 : r.val.length = y.length := by simpa [ht.length] using hr.1
    refine List.forall₂_iff_get.2 ⟨by simpa using hr1, fun i h1 h2 => ?_⟩
    have h2' : i < y.length := by simpa using h2
    have := hr.2 i (by simpa [ht.length] using h2') h2'
    rw [getElem!_pos _ i h1] at this
    simpa using this

theorem rows_iff {l x} : Rows l x ↔ l.length = x.length ∧ ∀ i (hi : i < x.length), Holds l[i]!.val x[i] := by
  rw [Rows, List.forall₂_iff_get]
  refine and_congr_right fun hl => ⟨fun h i hi => ?_, fun h i h1 h2 => ?_⟩
  · rw [getElem!_pos l i (hl ▸ hi)]; exact h i _ hi
  · have := h i h2
    rwa [getElem!_pos l i h1] at this
theorem Rows.length {l x} (h : Rows l x) : l.length = x.length := (rows_iff.1 h).1
theorem Rows.get {l x} (h : Rows l x) {i : ℕ} (hi : i < x.length) : Holds l[i]!.val x[i] := (rows_iff.1 h).2 i hi
theorem Rows.ofFn_get {n : ℕ} {l} {x : Fin n → List Fq} (h : Rows l (ofFn x)) (i : Fin n) : Holds l[i.val]!.val (x i) := by
  simpa using h.get (i := i.val) (by simp)
theorem rows_ofFn {n : ℕ} {l} {x : Fin n → List Fq} (hl : l.length = n) (h : ∀ i : Fin n, Holds l[i.val]!.val (x i)) :
    Rows l (ofFn x) := rows_iff.2 ⟨by simpa using hl, fun i hi => by simpa using h ⟨i, by simpa using hi⟩⟩
/-- The inner product of two vectors. -/
theorem dot_ofFn {n : ℕ} {x y : Fin n → Fq} (row values : Slice U32) (hr : Holds row.val (ofFn x)) (hv : Holds values.val (ofFn y)) :
    pack.dot row values ⦃ r => Is r (∑ i, x i * y i) ⦄ := by
  refine WP.spec_mono (dot_spec row values hr hv (by simp)) fun r h => ?_
  rw [List.length_ofFn, ← Fin.sum_univ_eq_sum_range (fun i => (ofFn x).getD i 0 * (ofFn y).getD i 0)] at h
  simpa using h
end Refine.GyreHelpedBatch
