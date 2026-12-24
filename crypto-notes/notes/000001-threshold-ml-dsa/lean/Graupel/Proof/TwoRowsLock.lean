import Graupel.Proof.KeepNoiseSpec
import Graupel.Proof.RowsLimbs
import Graupel.Proof.RowsZero
import Graupel.Proof.TwoRowsSpec
open Common
noncomputable section
namespace Graupel.Proof.Two.Rows
open Classical Finset Function Graupel.Proof.Rows
open Graupel (RQ)

theorem noise_tail : rowsOk.noise.map (·.2.2) = (each 3 fun _ => Keep.Noise.law.map ringElement).bind fun e =>
    (each 20 fun _ => Keep.Noise.law.map LockRing.element).map (e, ·) := ext_mean fun g => by
  simp only [mean_map, mean_bind, mean_bind', mean_pure', okErrors, mean_const]; rfl

theorem cut8_iff (v v' : Coefficients) : LockRing.element v = LockRing.element v' ↔ ∀ i, (v i : ZMod lockModulus) = v' i := by
  rw [LockRing.element, LockRing.element, Ideal.Quotient.eq, ← RingOk.element_sub, RingOk.element_mem_span]
  exact forall_congr' fun k => by rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]; rfl
theorem cut8_onto : Surjective LockRing.element := Ideal.Quotient.mk_surjective.comp RingOk.element_bijective.2
theorem cut8_centred (y : LockRing) : LockRing.element (LockRing.centred y) = y :=
  ((cut8_iff ..).2 fun _ => ZMod.coe_valMinAbs _).trans (rightInverse_invFun cut8_onto y)
theorem centred_cut8 (v : Coefficients) (i) : LockRing.centred (LockRing.element v) i = (v i : ZMod lockModulus).valMinAbs :=
  congrArg ZMod.valMinAbs ((cut8_iff ..).1 (rightInverse_invFun cut8_onto (LockRing.element v)) i)
theorem list_dvd (y : ℤ) : ∀ l : List ℕ, l.Nodup → (∀ p ∈ l, p.Prime) → (((l.prod : ℕ) : ℤ) ∣ y ↔ ∀ p ∈ l, (p : ℤ) ∣ y)
  | [], _, _ => by simp
  | a :: l, nd, pr => by
    have co : a.Coprime l.prod := Nat.coprime_list_prod_right_iff.2 fun p hp =>
      (Nat.coprime_primes (pr a (by simp)) (pr p (by simp [hp]))).2 fun e => (List.nodup_cons.1 nd).1 (e ▸ hp)
    rw [List.forall_mem_cons, ← list_dvd y l (List.nodup_cons.1 nd).2 fun p hp => pr p (by simp [hp]), List.prod_cons,
      Nat.cast_mul]
    exact ⟨fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩, fun h => co.cast.mul_dvd h.1 h.2⟩
theorem gadget_held : Gadget := by
  have eight : lockPrimes.Nodup ∧ ∀ p ∈ lockPrimes, p ∈ chainPrimes := by decide +kernel
  refine ⟨by decide +kernel, fun v v' => ?_, cut8_centred, fun v h => funext fun i => ?_, by decide +kernel⟩
  · simp only [cut8_iff, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    rw [lockModulus, forall_congr' fun i => list_dvd _ lockPrimes eight.1 fun p hp => chain_prime p (eight.2 p hp)]
    exact ⟨fun h p hp i => h i p hp, fun h i p hp => h p hp i⟩
  · rw [centred_cut8, ZMod.valMinAbs_spec]
    have := abs_lt.1 (show |v i * 2| < lockModulus by rw [abs_mul, mul_comm]; exact h i)
    exact ⟨rfl, this.1, this.2.le⟩

theorem placed_held : Placed := fun D => by
  refine ⟨fun k h => dif_neg (by omega), fun zero => funext fun i => ?_⟩
  unfold lockColumns
  split_ifs with h
  · have := i.isLt
    unfold lockInRows lockPosition
    dsimp only
    rw [dif_pos (by omega)]
    exact congrArg D (Fin.ext (by dsimp only; omega))
  · exact (zero i (by omega)).symm
theorem lockPart_at (D) (a : ℕ) (k : Fin 5) (h g : Fin 2) : lockPart a D ⟨4 * k + 2 * h + g, by omega⟩ =
    if h.val = a then LockRing.element (lockInRows (D k)) * lockGadget g else 0 := by
  have e : (⟨(4 * k + 2 * h + g) / 4, by omega⟩ : Fin 5) = k := Fin.ext (by dsimp only; omega)
  rw [lockPart, show (4 * k.val + 2 * h.val + g.val) / 2 % 2 = h by omega, show (4 * k.val + 2 * h.val + g.val) % 2 = g by omega, e]
theorem payloads_held : Payloads := fun E x κ y => by
  refine ⟨fun k h g => ?_, fun i => ?_, ?_, ?_⟩
  · show 0 + lockPart 0 κ.D _ + lockPart 1 κ.D _ * LockRing.element y = _
    rw [lockPart_at, lockPart_at]
    rcases h with ⟨_ | _ | _, h⟩
    · rw [if_pos rfl, if_neg zero_ne_one]; ring
    · rw [if_neg (Nat.succ_ne_zero 0), if_pos rfl]; ring
    · omega
  · show rowsUnderOk[i].payload x (κ.s.1, 0) 0 + 0 + 0 * _ = _
    rw [zero_mul, add_zero, add_zero]
  · show ringElement _ * roundedQuotient q + 0 + 0 * _ = _
    rw [zero_mul, add_zero, add_zero]
  · show (0 : Fin 3 → RQ) + 0 + 0 * _ = _
    rw [zero_mul, add_zero, add_zero]

theorem counts_held : Counts :=
  ⟨by decide +kernel, by decide +kernel, ⟨bits 18571 18572 (by norm_num) (by norm_num) (by decide +kernel), by decide +kernel⟩,
    by decide +kernel, by decide +kernel, bits 4528 4529 (by norm_num) (by norm_num) (by decide +kernel),
    bits 3336 3337 (by norm_num) (by norm_num) (by decide +kernel)⟩
theorem switch_kind (i : Fin rowsUnderOk.length) : rowsUnderOk[i].kind = .switch :=
  of_decide_eq_true (List.mem_filter.1 (List.getElem_mem i.2)).2
end Graupel.Proof.Two.Rows
