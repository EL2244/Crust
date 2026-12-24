import Refine.GraupelKeygen.Proof.Base
import Refine.MoulinUnaided.Proof.Mac
import Refine.GraupelFhe.Proof.Slices
/-! # The weighted sum of the forms, and vectors of elements by their places -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
open Finset
open _root_.MoulinUnaided (el group)
omit X

/-! ## Vectors of elements -/
/-- The list holds the first n values of x. -/
def Ent (l : List moulin_core.field.F3) (n : ℕ) (x : ℕ → F) : Prop := l.length = n ∧ ∀ i < n, Elt l[i]! (x i)
section Ent
variable {l u : List moulin_core.field.F3} {n k : ℕ} {x y : ℕ → F}
theorem Ent.elts (h : Ent l n x) : Elts l fun i : Fin n => x i := Upto.elts ⟨h.1, fun j hj => h.2 j hj⟩
theorem Ent.of {z : Fin n → F} (h : Elts l z) (e : ∀ i : Fin n, z i = x i) : Ent l n x :=
  ⟨h.length, fun i hi => e ⟨i, hi⟩ ▸ h.at ⟨i, hi⟩⟩
theorem Ent.congr (h : Ent l n x) (e : ∀ i < n, x i = y i) : Ent l n y := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem Ent.part (h : Ent l n x) (a : ℕ) (ha : a + k ≤ n) : Ent ((l.drop a).take k) k fun i => x (a + i) := by
  refine ⟨by simp [h.1]; omega, fun i hi => ?_⟩
  have := h.2 (a + i) (by omega)
  simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos hi, List.getElem?_drop] using this
theorem Ent.drop (h : Ent l n x) (a : ℕ) (ha : a + k = n) : Ent (l.drop a) k fun i => x (a + i) := by
  have := h.part (k := k) a ha.le
  rwa [List.take_of_length_le (by simp [h.1]; omega)] at this
theorem Ent.take (h : Ent l n x) (hk : k ≤ n) : Ent (l.take k) k x := by simpa using h.part (k := k) 0 (by omega)
theorem Ent.set (h : Ent l n x) {i : ℕ} {a z} (ha : Elt a z) : Ent (l.set i a) n fun j => if j = i then z else x j := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  have lj : j < l.length := h.1 ▸ hj
  by_cases e : j = i
  · subst e; simpa [lj] using ha
  · have := h.2 j hj
    simpa [lj, e, Ne.symm e] using this
theorem Ent.index {v : alloc.vec.Vec _} (h : Ent v.val n x) {i : Usize} (hi : i.val < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v i ⦃ a => Elt a (x i.val) ⦄ := h.elts.upto.vec_index hi
/-- The values of s take the places from a on. -/
theorem Ent.copy {v : alloc.vec.Vec _} {s : Slice _} (h : Ent v.val n x) (hs : Ent s.val k y) (a b : Usize) (hb : b.val = a.val + k)
    (hn : b.val ≤ n) : ∃ t back, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice _) v ⟨a, b⟩ = ok (t, back) ∧
      core.slice.Slice.copy_from_slice moulin_core.field.F3.Insts.CoreMarkerCopy t s = ok s ∧
      Ent (back s).val n fun i => if a.val ≤ i ∧ i < b.val then y (i - a.val) else x i := by
  obtain ⟨⟨t, back⟩, e, h1, h2, h3⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ v.slice
    (by show a.val ≤ b.val; omega) (by show b.val ≤ v.val.length; rw [h.1]; omega))
  obtain ⟨s', e', rfl⟩ := spec_imp_exists (core.slice.Slice.copy_from_slice.step_spec moulin_core.field.F3.Insts.CoreMarkerCopy t s
    (by have := hs.1; simp only [Slice.length] at *; omega))
  refine ⟨t, fun z => ⟨back z⟩, by simp only [alloc.vec.Vec.index_mut, e, bind_tc_ok]; rfl, e', ?_, fun i hi => ?_⟩
  · show (back s').val.length = n
    rw [h3]; simp [← h.1]; rfl
  · show Elt (back s').val[i]! _
    rw [h3]
    simp only [Slice.setSlice!_val, List.getElem!_eq_getElem?_getD]
    rw [GraupelFhe.setSlice_get? _ _ _ (by have := h.1; have := hs.1; show _ ≤ v.val.length; omega), hs.1, ← hb]
    split
    · simpa only [List.getElem!_eq_getElem?_getD] using hs.2 (i - a.val) (by omega)
    · have := h.2 i hi
      rw [List.getElem!_eq_getElem?_getD] at this
      exact this
end Ent

/-! ## Sums -/
theorem el_add (a b : Fp) : el (a + b) = el a + el b := map_add _ a b
theorem el_mul (a b : Fp) : el (a * b) = el a * el b := map_mul _ a b
theorem el_neg (a : Fp) : el (-a) = -el a := map_neg _ a
theorem el_sub (a b : Fp) : el (a - b) = el a - el b := map_sub _ a b
theorem el_sum (s : Finset ℕ) (g : ℕ → Fp) : el (∑ i ∈ s, g i) = ∑ i ∈ s, el (g i) := map_sum _ g s
theorem one_sum (n c i : ℕ) (g : ℕ → F) :
    ∑ f ∈ range n, g f * el (if i = c + f then 1 else 0) = if c ≤ i ∧ i < c + n then g (i - c) else 0 := by
  split
  · rw [sum_eq_single (i - c) (fun f _ hf => by rw [if_neg (by omega)]; simp) (fun hf => absurd (mem_range.2 (by omega)) hf),
      if_pos (by omega)]
    simp
  · exact sum_eq_zero fun f hf => by rw [if_neg (by have := mem_range.1 hf; omega)]; simp
theorem split_sum (g : ℕ → F) : ∑ f ∈ range 5390, g f =
    ∑ f ∈ range 2, g f + ∑ f ∈ range 512, g (2 + f) + ∑ f ∈ range 512, g (514 + f) + ∑ f ∈ range 4364, g (1026 + f) := by
  rw [show 5390 = 2 + 512 + 512 + 4364 from rfl, sum_range_add, sum_range_add, sum_range_add]
variable (U) (v : Public) (w : ℕ → F)
/-- The transpose of the matrix on the weights from place a on. -/
def across (a i : ℕ) : F := ∑ k : Fin 512, w (a + k) * el (entryOf (U.projection v.sid (v.coin 1)) k i)
/-- The factor at place i before the claims. -/
def beforeClaims (i : ℕ) : F :=
  if At.a ≤ i ∧ i < At.bits then across U v w 514 (i - At.a) * el (-(rounded (i - At.a) : Fp))
  else if At.gamma ≤ i ∧ i < At.long then across U v w 514 (i - At.gamma)
  else if At.n ≤ i ∧ i < At.gamma then w (1026 + (i - At.n))
  else if At.m2 ≤ i ∧ i < At.n then w (2 + (i - At.m2))
  else if At.m ≤ i ∧ i < At.m2 then across U v w 2 (i - At.m)
  else if At.bits ≤ i ∧ i < At.m then w (i - At.bits) else 0
theorem across_eq (a i : ℕ) (hi : i < 61440) : ∑ f ∈ range 512, w (a + f) * el (v.entry U f i) = across U v w a i := by
  rw [across, sum_range]
  exact sum_congr rfl fun k _ => by rw [entry_eq v k.2 hi]
theorem factor_sum {i : ℕ} (hi : i < At.long) : ∑ f ∈ range 5390, w f * el (v.factor U f i) =
    beforeClaims U v w i + ∑ d : Fin 4364, w (1026 + d) * el (v.digitAt U (ofDigit d).1 (ofDigit d).2 i) := by
  have e1 : ∑ f ∈ range 2, w f * el (v.factor U f i) = if At.bits ≤ i ∧ i < At.bits + 2 then w (i - At.bits) else 0 := by
    rw [← one_sum]
    exact sum_congr rfl fun f hf => by rw [Public.factor, if_pos (mem_range.1 hf)]
  have e2 : ∑ f ∈ range 512, w (2 + f) * el (v.factor U (2 + f) i) = (if At.m2 ≤ i ∧ i < At.m2 + 512 then w (2 + (i - At.m2)) else 0) +
      if At.m ≤ i ∧ i < At.m2 then across U v w 2 (i - At.m) else 0 := by
    rw [← one_sum 512 At.m2 i fun f => w (2 + f)]
    have s (f) (hf : f ∈ range 512) : v.factor U (2 + f) i = (if i = At.m2 + f then 1 else 0) +
        if At.m ≤ i ∧ i < At.m2 then (v.entry U f (i - At.m) : Fp) else 0 := by
      have := mem_range.1 hf
      rw [Public.factor, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    rw [sum_congr rfl fun f hf => by rw [s f hf, el_add, mul_add], sum_add_distrib]
    refine congrArg (_ + ·) ?_
    split
    · exact across_eq U v w 2 _ (by simp only [At.m, At.m2] at *; omega)
    · simp
  have e3 : ∑ f ∈ range 512, w (514 + f) * el (v.factor U (514 + f) i) = (if At.m3 ≤ i ∧ i < At.m3 + 512 then w (514 + (i - At.m3)) else 0) +
      if At.gamma ≤ i then across U v w 514 (i - At.gamma) else
        if At.a ≤ i ∧ i < At.bits then across U v w 514 (i - At.a) * el (-(rounded (i - At.a) : Fp)) else 0 := by
    rw [← one_sum 512 At.m3 i fun f => w (514 + f)]
    have s (f) (hf : f ∈ range 512) : v.factor U (514 + f) i = (if i = At.m3 + f then 1 else 0) +
        if At.gamma ≤ i then (v.entry U f (i - At.gamma) : Fp) else
          if At.a ≤ i ∧ i < At.bits then ((-rounded (i - At.a) * v.entry U f (i - At.a) : ℤ) : Fp) else 0 := by
      have := mem_range.1 hf
      rw [Public.factor, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    rw [sum_congr rfl fun f hf => by rw [s f hf, el_add, mul_add], sum_add_distrib]
    refine congrArg (_ + ·) ?_
    split
    · exact across_eq U v w 514 _ (by simp only [At.gamma, At.long] at *; omega)
    split
    · rw [← across_eq U v w 514 _ (by simp only [At.a, At.bits] at *; omega), sum_mul]
      exact sum_congr rfl fun f _ => by rw [Int.cast_mul, Int.cast_neg, el_mul]; ring
    · simp
  have e4 : ∑ f ∈ range 4364, w (1026 + f) * el (v.factor U (1026 + f) i) = (if At.n ≤ i ∧ i < At.n + 4364 then w (1026 + (i - At.n)) else 0) +
      ∑ d : Fin 4364, w (1026 + d) * el (v.digitAt U (ofDigit d).1 (ofDigit d).2 i) := by
    rw [← one_sum 4364 At.n i fun f => w (1026 + f), ← sum_range fun d => w (1026 + d) * el (v.digitAt U (ofDigit d).1 (ofDigit d).2 i),
      ← sum_add_distrib]
    refine sum_congr rfl fun f _ => ?_
    rw [Public.factor, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
    exact (congrArg _ (el_add _ _)).trans (mul_add _ _ _)
  rw [split_sum, e1, e2, e3, e4, ← add_assoc, beforeClaims]
  refine congrArg (· + _) ?_
  clear e1 e2 e3 e4
  generalize across U v w 514 (i - At.gamma) = x1, across U v w 514 (i - At.a) * el (-(rounded (i - At.a) : Fp)) = x2,
    across U v w 2 (i - At.m) = x3
  simp only [At.a, At.bits, At.m, At.m2, At.m3, At.n, At.gamma, At.long] at hi ⊢
  split_ifs <;> first | omega | (simp only [add_zero, zero_add]; try exact congrArg w (by omega))
/-- The weighted sum of the forms on the shifts. -/
theorem shifts_sum : ∑ f ∈ range 5390, w f * el (v.form U v.shift 1 f) = across U v w 514 0 * el (-116906) +
    ∑ k : Fin 34188, (∑ f ∈ range 5390, w f * el (v.factor U f (At.m + k))) * el (v.shift (At.m + k)) := by
  have c : ∑ f ∈ range 5390, w f * el (if 514 ≤ f ∧ f < 1026 then 1 * 116906 * (v.entry U (f - 514) 0 : Fp) else 0) =
      across U v w 514 0 * el 116906 := by
    rw [split_sum, sum_eq_zero (s := range 2) fun f hf => by rw [if_neg (by have := mem_range.1 hf; omega)]; simp,
      sum_eq_zero (s := range 512) fun f hf => by rw [if_neg (by have := mem_range.1 hf; omega)]; simp,
      sum_eq_zero (s := range 4364) fun f hf => by rw [if_neg (by omega)]; simp, ← across_eq U v w 514 0 (by omega), sum_mul, zero_add, zero_add,
      add_zero]
    exact sum_congr rfl fun f hf => by
      rw [if_pos (by have := mem_range.1 hf; omega), Nat.add_sub_cancel_left, one_mul, el_mul]; ring
  have l : ∑ f ∈ range 5390, w f * el (∑ i ∈ range At.long, v.factor U f i * v.shift i) =
      ∑ k : Fin 34188, (∑ f ∈ range 5390, w f * el (v.factor U f (At.m + k))) * el (v.shift (At.m + k)) := by
    rw [← sum_range fun k => (∑ f ∈ range 5390, w f * el (v.factor U f (At.m + k))) * el (v.shift (At.m + k))]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [show At.long = At.m + 34188 from rfl, sum_range_add, sum_eq_zero (s := range At.m) fun i hi => by
      rw [Public.shift, if_pos (mem_range.1 hi), mul_zero], zero_add, el_sum, mul_sum]
    exact sum_congr rfl fun k _ => by rw [el_mul, mul_assoc]
  simp only [Public.form, el_sub, mul_sub, sum_sub_distrib]
  rw [c, l, el_neg]; ring
end Refine.GraupelKeygen
