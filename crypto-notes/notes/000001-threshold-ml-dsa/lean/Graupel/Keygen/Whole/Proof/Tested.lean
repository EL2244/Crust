import Graupel.Keygen.Whole.Proof.Plan
import Graupel.Keygen.Whole.Proof.Cells
import Graupel.Keygen.Whole.Proof.Moduli
/-! # Key generation: on true forms the tests of the parties are those of the checks -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common
open Checks (P' Upload Bits Weights prime primeQ count digit digitSum groupWeight groupTotal centred joined)
open Moulin (Fp)
open Cells
attribute [local irreducible] rowsUnderSk rowsUnderOk places group

namespace Tests
/-! ## The forms on any values -/
section
variable (T : Table) (bits : Bits) (w : Weights layout) (z : Cell → Fp) (one : Fp)
theorem on_bit (b : Fin 2) : (Form.bit b).on T bits w z one = z (.bit b) := by
  unfold Form.on
  simp only [sum_cell, Form.factor, Int.cast_zero, zero_mul, sum_const_zero, Int.cast_ite, Int.cast_one, ite_mul, one_mul,
    sum_ite_eq, mem_univ, if_true, zero_add, add_zero, sub_zero]
theorem on_second (r : Fin 512) :
    (Form.second r).on T bits w z one = ∑ i : Fin 28672, entry bits r i * z (.bare (.mask i)) + z (.bare (.second r)) := by
  unfold Form.on
  simp only [sum_cell, sum_bare, Form.factor, Int.cast_zero, zero_mul, sum_const_zero, Int.cast_ite, Int.cast_one, ite_mul,
    one_mul, sum_ite_eq, mem_univ, if_true, zero_add, add_zero, sub_zero]
theorem on_third (r : Fin 512) : (Form.third r).on T bits w z one =
    ∑ k : Fin 128, entry bits r k * (z (.bare (.gamma k)) - rounded k * z (.secret (.auto k))) + z (.bare (.third r)) -
      one * (116906 * entry bits r 0 : ℤ) := by
  unfold Form.on
  rw [sum_cell, sum_auto _ fun p h => by cases p <;> first | exact (h _ rfl).elim | exact zero_mul _]
  simp only [sum_bare, Form.factor, Int.cast_zero, zero_mul, sum_const_zero, Int.cast_ite, Int.cast_one, ite_mul,
    one_mul, sum_ite_eq, mem_univ, if_true, zero_add, add_zero, mul_sub, sum_sub_distrib, Int.cast_mul, Int.cast_neg, neg_mul,
    sum_neg_distrib, mul_assoc, mul_left_comm (entry bits r _ : Fp)]
  ring
theorem on_digit (d : Digit) : (Form.digit d).on T bits w z one =
    ∑ c, (digit (d.1.weight T bits w c).valMinAbs d.2 : ℤ) * z c + z (.bare (.digit d)) := by
  unfold Form.on
  simp only [Form.factor, Int.cast_add, add_mul, sum_add_distrib, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, if_true, sub_zero]
/-- The digit sums of a claim, on values a and weights u that are those of the long row in other places. -/
theorem sums_eq (t : Target) {ι : Type} [Fintype ι] (u : ι → ZMod t.p) (a : ι → ℤ)
    (h : ∀ g : ZMod t.p → Fp, g 0 = 0 → ∑ c, g (t.weight T bits w c) * z c = ∑ i, g (u i) * a i) :
    digitSum (P' := Moulin.P) u a (fun k => z (.bare (.digit ⟨t, k⟩))) = fun k => (Form.digit ⟨t, k⟩).on T bits w z one := by
  funext k
  rw [on_digit, digitSum, h (fun y => (digit y.valMinAbs k : ℤ)) (by rw [ZMod.valMinAbs_zero, digit_zero, Int.cast_zero])]
  simp only [Int.cast_sum, Int.cast_mul]
theorem cast_centred {n : ℕ} (x : Fin n → Fp) (i) : ((centred (n := n) x i : ℤ) : Fp) = x i := ZMod.coe_valMinAbs (x i)
/-- A sum against a padded vector reads the first columns. -/
theorem sum_padded {n : ℕ} (hn : n ≤ 61440) (x : Fin n → ℤ) (r : Fin 512) :
    ∑ j, Projection.ternary (bits r j) * Checks.padded x j = ∑ j : Fin n, entry bits r j * x j := by
  refine (Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn) _ _ (fun j h => ?_) fun j => ?_).symm
  · rw [Checks.padded, dif_neg fun l => h ⟨⟨j, l⟩, rfl⟩, mul_zero]
  · rw [Checks.padded, dif_pos (show (j.castLE hn).val < n from j.2), entry,
      show Fin.ofNat 61440 j = j.castLE hn from Fin.ext (Nat.mod_eq_of_lt (j.2.trans_le hn))]
    rfl
theorem cast_image {n : ℕ} (hn : n ≤ 61440) (x : Fin n → Fp) (o : Fin 512 → Fp) (r : Fin 512) :
    ((Projection.image bits (Checks.padded (centred x)) (centred o) r : ℤ) : Fp) = ∑ j : Fin n, entry bits r j * x j + o r := by
  simp only [Projection.image, sum_padded bits hn, Int.cast_add, Int.cast_sum, Int.cast_mul, cast_centred]
end
theorem weight_congr {L} {U U' : Upload L} (h : U.lin = U'.lin) (bits l c) : groupWeight U bits l c = groupWeight U' bits l c := by
  funext i
  cases i <;> simp only [groupWeight, h]
theorem total_congr {L} {U U' : Upload L} (h : U.ct = U'.ct) (bits s l c) : groupTotal U bits s l c = groupTotal U' bits s l c := by
  simp only [groupTotal, h]

/-! ## The upload -/
variable {T N : ℕ} {C : Finset Party} {L : Lead} {ω : Fin 4 → Coin} {R : Others} {s : Run} {v : View}
theorem value_secret (p : Place) : values L ω R v (.secret p) = L.value p := add_zero _
theorem cast_gamma (k : Fin 128) : (((uploaded T N C L ω R s v).values (.inr k) : ℤ) : Fp) = values L ω R v (.bare (.gamma k)) :=
  (Int.cast_add ..).trans ((congrArg _ (cast_centred ..)).trans (add_sub_cancel ..))
theorem abs_le_sq {ι : Type} (S : Finset ι) (x : ι → ℤ) : ∑ i ∈ S, |x i| ≤ ∑ i ∈ S, x i ^ 2 :=
  sum_le_sum fun _ _ => (Int.le_self_sq _).trans_eq (sq_abs _)
theorem abs_le_card {ι : Type} [Fintype ι] {x : ι → ℤ} {b : ℤ} (h : ∀ i, |x i| ≤ b) : ∑ i, |x i| ≤ Fintype.card ι * b :=
  (sum_le_card_nsmul _ _ _ fun _ _ => h _).trans_eq (nsmul_eq_mul ..)
theorem sized (h : Bounded L.value) : (uploaded T N C L ω R s v).Sized := by
  refine ⟨?_, fun i hi => ?_⟩
  · show ∑ i, |L.value (places.symm i)| + ∑ k : Fin 128, |rounded k * L.value (.auto k) + if k = 0 then 116906 else 0| ≤ 2 ^ 40
    rw [places.symm.sum_comp fun p => |L.value p|, sum_place]
    have sk := abs_le_card (x := fun y : Fin 4 × Fin 15360 => L.value (.sk y.1 y.2)) fun y => h.sk y.1 y.2
    have lock := abs_le_card (x := fun y : Fin 5 × Fin 960 => L.value (.lock y.1 y.2)) fun y => h.lock y.1 y.2
    have ok := abs_le_card h.ok
    have s1 := abs_le_card h.s1
    have s2 := abs_le_card h.s2
    have square := (sum_le_sum fun a _ => abs_le_sq univ fun k => L.value (.square a k)).trans h.square
    have product := (sum_le_sum fun j _ => abs_le_sq univ fun k => L.value (.product j k)).trans h.product
    have rest := abs_le_sq (univ.erase 0) fun k => L.value (.auto k)
    have pos : 0 ≤ ∑ k ∈ univ.erase 0, |L.value (.auto k)| := sum_nonneg fun _ _ => abs_nonneg _
    have key := h.key
    have low := h.low
    have centre : ∑ k ∈ univ.erase (0 : Fin 128), |rounded k * L.value (.auto k) + if k = 0 then 116906 else 0| =
        8 * ∑ k ∈ univ.erase 0, |L.value (.auto k)| := by
      rw [mul_sum]
      exact sum_congr rfl fun k hk => by rw [rounded, if_neg (ne_of_mem_erase hk), if_neg (ne_of_mem_erase hk), add_zero, abs_mul]; rfl
    rw [Fintype.sum_prod_type, Fintype.card_prod] at sk lock
    rw [filter_ne'] at key
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin 128)), ← add_sum_erase _ _ (mem_univ (0 : Fin 128)), centre, rounded, if_pos rfl,
      if_pos rfl, abs_of_nonneg (a := L.value (.auto 0)) (by omega), abs_of_nonneg (a := _ + 116906) (by omega)]
    simp only [Fintype.card_fin] at sk lock ok s1 s2
    omega
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hi
    have := j.2
    omega
end Tests
open Tests

theorem tested : Tested := by
  refine ⟨Moduli.fits, fun T N C L ω R s t v fit set h => ?_⟩
  have form (f) : v.forms f = f.on v.table v.bits v.weights (values L ω R v) 1 := (sub_eq_zero.1 (h f)).symm
  obtain ⟨bit, k1, k2, k3, k4, k5⟩ := set.tests
  have sums (t : Target) {ι : Type} [Fintype ι] (u : ι → ZMod t.p) (a : ι → ℤ) h :
      digitSum (P' := P') u a (fun k => values L ω R v (.bare (.digit ⟨t, k⟩))) = fun k => v.forms (.digit ⟨t, k⟩) :=
    (sums_eq v.table v.bits v.weights _ 1 t u a h).trans (funext fun k => (form _).symm)
  refine ⟨funext fun b => ?_, ⟨⟨k1, ?_, ?_⟩, fun l c => ?_, fun c => ?_, fun l c => ?_⟩, sized⟩
  · exact (add_zero _).symm.trans ((on_bit ..).symm.trans ((form _).symm.trans (bit b)))
  · refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun r _ => congrArg (ZMod.valMinAbs · ^ 2) ?_)) k2
    exact (cast_image v.bits (by norm_num) ..).trans ((form _).trans (on_second ..)).symm
  · refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun r _ => congrArg (ZMod.valMinAbs · ^ 2) ?_)) k3
    refine (cast_image v.bits (by norm_num) ..).trans (Eq.trans ?_ ((form _).trans (on_third ..)).symm)
    simp only [uploaded, value_secret, Int.cast_add, Int.cast_mul, Int.cast_ite, Int.cast_zero, ← sub_sub, mul_sub, sum_sub_distrib,
      mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, Fin.val_zero]
    ring
  · have e := sums (.rows l c) (groupWeight (uploaded T N C L ω R s v) v.bits l (v.weights.1 l c))
      (Sum.elim (uploaded T N C L ω R s v).values (centred (uploaded T N C L ω R s v).mask)) fun g g0 => by
        rw [weight_congr (U := uploaded T N C L ω R s v) (U' := upload v.table) rfl, Fintype.sum_sum_type, Fintype.sum_sum_type, ← places.sum_comp, sum_cell, sum_bare]
        simp only [Target.weight, g0, zero_mul, sum_const_zero, add_zero, value_secret]
        rw [add_right_comm, add_assoc]
        refine congrArg₂ (· + ·) (sum_congr rfl fun p _ => ?_) (congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun k _ => ?_))
        · exact congrArg (fun p => g _ * (L.value p : Fp)) (places.symm_apply_apply p).symm
        · exact congrArg (g _ * ·) (cast_centred (fun i => values L ω R v (.bare (.mask i))) i).symm
        · exact congrArg (g _ * ·) (cast_gamma k).symm
    intro J
    rw [show J = _ from e, total_congr (U := uploaded T N C L ω R s v) (U' := upload v.table) rfl]
    exact ⟨fun k => k4.1 _, k4.2 (.rows l c) _ rfl⟩
  · have e := sums (.key c) (fun i => ∑ r, v.weights.2.1 c r * (uploaded T N C L ω R s v).A r i) (uploaded T N C L ω R s v).secret
      fun g g0 => by
        rw [← places.sum_comp, sum_cell]
        simp only [Target.weight, g0, zero_mul, sum_const_zero, add_zero, value_secret]
        simp only [uploaded, Equiv.symm_apply_apply]
    intro J
    rw [show J = _ from e]
    exact ⟨fun k => k4.1 _, k4.2 (.key c) _ rfl⟩
  · have e := sums (.shares l c) (v.weights.2.2 l c) (fun j => (uploaded T N C L ω R s v).secret (layout.key j)) fun g g0 => by
      rw [sum_cell, sum_ok _ fun p n => by cases p <;> first | exact (n _ rfl).elim | exact (congrArg (· * _) g0).trans (zero_mul _)]
      simp only [Target.weight, g0, zero_mul, sum_const_zero, add_zero, value_secret]
      exact sum_congr rfl fun k _ => congrArg (fun p => g _ * (L.value p : Fp)) (places.symm_apply_apply _).symm
    intro β J
    rw [show J = _ from e]
    obtain ⟨f, f1, f2, f3⟩ := k5 l c
    refine ⟨fun k => k4.1 _, f, f1, f2, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
    have lt := (mem_filter.1 hj).2.1
    have e : Fin.ofNat 128 (j.val + 1 - 1) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
    refine (f3 _ (mem_Icc.2 (by omega))).trans ?_
    simp only [uploaded, e, set.lists j hj]
    rfl
end Graupel.Keygen.Whole
