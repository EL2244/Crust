import Graupel.Proof.NoiseSlotClass
import Graupel.Proof.NoiseSlotRow
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Finset Function Graupel.Proof.Rows

theorem across_dot (T n x : Zeta5) : ∑ a, acrossMul T n a * x a = ∑ j, n j * zeta5Mul T x j := by
  simp [acrossMul, times5_eq, Fin.sum_univ_four]; ring
theorem coef_smul (c : ZMod P4) (f i) : c • coef f i = coef (fun a => c • f a) i := by
  rw [coef, coef, smul_comm, smul_sum]; simp only [smul_mul_assoc]
theorem slots_zero {N Q : ℕ} {y m c : RingSk} (hN : (N : ZMod P4) = 0) (h : (N : RingSk) ∣ c * y + Q * m) (s : Slot) :
    slots c s * slots y s + Q * slots m s = 0 := by
  have hc := map_dvd (wideHom s) h
  rwa [map_natCast, ← map_natCast (algebraMap (ZMod P4) PairRing), hN, map_zero, zero_dvd_iff, map_add, map_mul, map_mul,
    map_natCast, ← slots_apply, ← slots_apply, ← slots_apply] at hc
theorem smul_of_zero {Q : ℕ} {k : ZMod P4} {a b : PairRing} (h : ⟨k, 0⟩ * a + Q * b = 0) : (Q : ZMod P4) • b = -k • a := by
  rw [show (⟨k, 0⟩ : PairRing) = algebraMap _ _ k from rfl] at h
  rw [Algebra.smul_def, Algebra.smul_def, map_neg, map_natCast]
  linear_combination h
variable {y : RingSk} {m : Parts} (h : (P4 : RingSk) ∣ cof * y + Graupel.Q * RingSk.element m)
include h
theorem killed (k) (j) : ((zeta5Mul (fourthPower tp) (m · k) j : ℤ) : ZMod P4) = 0 := by
  have co : IsCoprime (P4 : RingSk) (Graupel.Q : RingSk) := (by decide +kernel : Nat.Coprime P4 Graupel.Q).cast
  have : (P4 : RingSk) ∣ RingSk.element (partsMul (fourthPower tp) m) := co.dvd_of_dvd_mul_left (by
    have e : Graupel.Q * RingSk.element (partsMul (fourthPower tp) m) = Rows.tp ^ 4 * (cof * y + Graupel.Q * RingSk.element m) - P4 * y := by
      rw [elt_times, five_fourth, ← tp_four, cof, Rows.tp]; ring
    exact e ▸ dvd_sub (h.mul_left _) (dvd_mul_right ..))
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 ((dvd_elt ..).1 this j k)
theorem weigh_eq {W : Weights} {c : Fin 60 → Fin 4 → ZMod P4} {n : Fin 60 → Zeta5}
    (hW : ∀ t a, (W t a : ZMod P4) = c t a - acrossMul (fourthPower tp) (n t) a) (i : Fin 256) :
    (weigh W m i : ZMod P4) = ∑ a, ∑ t : Fin 60, c t a * m a ⟨256 * t + i, by omega⟩ := by
  simp only [weigh, Int.cast_sum, Int.cast_mul, hW, sub_mul, sum_sub_distrib]
  rw [sub_eq_self, sum_comm]
  refine sum_eq_zero fun t _ => ?_
  have := congrArg (Int.cast (R := ZMod P4)) (across_dot (fourthPower tp) (n t) (m · ⟨256 * t + i, by omega⟩))
  simpa only [Int.cast_sum, Int.cast_mul, killed h, mul_zero, sum_const_zero] using this
theorem onRow_scaled (r i) : (Graupel.Q : ZMod P4) • onRow (RingSk.element m) r i = -keyRowCofactor • onRow y r i := by
  have k (s) : slots cof s = ⟨keyRowCofactor, 0⟩ := (named s).2.2.2
  have (s : Slot) : (Graupel.Q : ZMod P4) • slots (RingSk.element m) s = -keyRowCofactor • slots y s := by
    have := slots_zero (ZMod.natCast_self P4) h s
    exact smul_of_zero (k s ▸ this)
  simp only [onRow, coef_smul, this]
omit h in
def pick (p : ℕ) : PairRing →ₗ[ZMod P4] ZMod P4 where
  toFun x := if p = 0 then x.re else x.im
  map_add' x y := by split_ifs <;> simp
  map_smul' x y := by split_ifs <;> simp
theorem rows_scaled (rows : Finset (Fin 3 × Fin 20)) (p) (i : Fin 256) :
    Graupel.Q * ∑ a, ∑ t : Fin 60, (∑ r ∈ rows, pick p (basisAt a t r)) * m a ⟨256 * t + i, by omega⟩ =
             -keyRowCofactor * ∑ r ∈ rows, pick p (onRow y r i) := by
  have := onRow_scaled h
  generalize (Graupel.Q : ZMod P4) = Q, -keyRowCofactor = c at this ⊢
  simp only [mul_sum rows, ← smul_eq_mul c, ← map_smul, ← this]
  simp only [onRow_elt, map_smul, map_sum, map_zsmul, smul_eq_mul, ← mul_sum, sum_mul]
  refine congrArg _ ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [sum_comm]
  simp only [zsmul_eq_mul, mul_comm]
omit h
theorem pick_zero (x : PairRing) : pick 0 x = x.re := by simp [pick]
theorem row_injective : Injective row := by decide +kernel
theorem unit_constants : IsUnit keyRowCofactor ∧ IsUnit pairDelta ∧ IsUnit (Graupel.Q : ZMod P4) := by
  rw [cofactor_eq, delta_eq]
  exact ⟨(ZMod.isUnit_iff_coprime 1335847 _).2 (by decide +kernel), (ZMod.isUnit_iff_coprime 340837298064 _).2 (by decide +kernel),
    (ZMod.isUnit_iff_coprime ..).2 (by decide +kernel)⟩
theorem some_held : Some := fun rows p scale F y I x hF hx m h i hi => by
  have unit := (unit_constants.1.mul hF).mul (unit_constants.2.1.pow p)
  have one := ZMod.mul_inv_of_unit _ unit
  have key := hx i hi
  generalize hv : (keyRowCofactor * F * pairDelta ^ p)⁻¹ = v at one
  rw [← ZMod.intCast_eq_intCast_iff, weigh_eq h (c := fun t a => (∑ r ∈ rows, pick p (basisAt a t r)) * (-(Graupel.Q * scale) * v))
    (fun t a => by
      simp only [weightsAt, Pi.sub_apply, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hv,
        sum_image row_injective.injOn, basisAt_eq]; rfl)]
  change _ = scale * ∑ r ∈ rows, pick p (onRow y r i) at key
  simp only [mul_right_comm _ (-(Graupel.Q * scale) * v), ← sum_mul]
  linear_combination -(scale * v) * rows_scaled h rows p i + x i * one - keyRowCofactor * v * key
theorem single_held : Single := fun k j => funext fun t => by
  simp only [readWeights, weightsAt, sum_singleton]
def eta (a : Fin 4) : ZMod P4 := if a.val % 2 = 0 then 348342873131 else 1364959189
theorem sum_basis (a : Fin 4) (t : Fin 60) : 2 * (∑ r, basisAt a t r).re = eta a := by
  have parts : ∀ (a : Fin 4) (c : Fin 10), let x := (∑ q : Fin 20, pairRoot (77 * 2 ^ (1 + 2 * (q.val / 10)) * 2 ^ a.val) *
      pairRoot (35 * 2 ^ (q.val % 10) * 2 ^ c.val)); x.re = -eta a ∧ x.im = 0 := by rw [zeta_eq]; decide +kernel
  have five (a : Fin 4) (c : Fin 10) : ∑ q : Fin 20, pairRoot (77 * 2 ^ (1 + 2 * (q.val / 10)) * 2 ^ a.val) *
      pairRoot (35 * 2 ^ (q.val % 10) * 2 ^ c.val) = ⟨-eta a, 0⟩ := QuadraticAlgebra.ext (parts a c).1 (parts a c).2
  have seven : ∀ b : Fin 6, 2 * (∑ z : Fin 3, pairRoot (55 * 3 ^ (2 * z.val) * 3 ^ b.val)).re = -1 := by rw [zeta_eq]; decide +kernel
  have : ∑ r, basisAt a t r = (∑ z : Fin 3, pairRoot (55 * 3 ^ (2 * z.val) * 3 ^ (t.val / 10))) * ⟨-eta a, 0⟩ := by
    rw [← five a ⟨t % 10, by omega⟩, sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  rw [this, QuadraticAlgebra.re_mul]
  linear_combination -eta a * seven ⟨t / 10, by omega⟩
theorem ones : ∃ n, ∀ a, 1 = -eta a - acrossMul (fourthPower tp) n a :=
  ⟨![227099994601, 307884424128, 227099994601, 307884424128], by decide +kernel⟩
theorem all_held : All := fun y I x hx m h i hi => by
  obtain ⟨n, one⟩ := ones
  rw [← ZMod.intCast_eq_intCast_iff, weigh_eq h (c := fun t a => (∑ r, pick 0 (basisAt a t r)) * -2) fun t a => by
    rw [← map_sum, pick_zero, Pi.one_apply, Pi.one_apply, Int.cast_one]; linear_combination one a + sum_basis a t]
  refine unit_constants.2.2.mul_left_cancel (.trans ?_ (hx i hi).symm)
  simp only [mul_right_comm _ (-2 : ZMod P4), ← sum_mul, ← pick_zero]
  linear_combination -2 * rows_scaled h univ 0 i
end Graupel.Proof.Noise.Slots
