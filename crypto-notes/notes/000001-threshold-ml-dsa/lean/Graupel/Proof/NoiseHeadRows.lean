import Graupel.Proof.NoiseSlotRules
import Graupel.Proof.RowsSbar
open Common
noncomputable section
namespace Graupel.Proof.Noise.Slots.Outs
open Finset Function Graupel.Proof.Rows
open Common (Pair)

theorem coef_mul (c : PairRing) (f) (i) : coef (fun a => c * f a) i = c * coef f i := by
  simp only [coef, mul_assoc, ← mul_sum, mul_smul_comm]
theorem coef_add (f g) (i) : coef (fun a => f a + g a) i = coef f i + coef g i := by
  simp only [coef, add_mul, sum_add_distrib, smul_add]
theorem coef_sum {ι} (t : Finset ι) (f : ι → Fin 256 → PairRing) (i) : coef (fun a => ∑ j ∈ t, f j a) i = ∑ j ∈ t, coef (f j) i := by
  simp only [coef, sum_mul, ← smul_sum]; rw [sum_comm]
theorem spell_add (f g : Fin 256 → PairRing) (c a) : spell (fun i => f i + c * g i) a = spell f a + c * spell g a := by
  simp only [spell, add_mul, sum_add_distrib, mul_assoc, mul_sum]
theorem re_sum {ι} (t : Finset ι) (f : ι → PairRing) : (∑ j ∈ t, f j).re = ∑ j ∈ t, (f j).re :=
  map_sum (QuadraticAlgebra.reₗ 7 0) f t
theorem slots_val {r a l f v} (h : Has r a l f 4 v) : slots (r.vs a.wire) = f • v := by
  rw [← h.val, Run.val, h.factor, smul_inv_smul]
def packed (A B : Slot → ℤ) : Values := fun s =>
  spell (fun a => A (s.1, s.2.1, a) + (⟨0, pairDelta⟩ : PairRing) * B (s.1, s.2.1, a)) s.2.2

variable [hF : Fact First]
theorem shows_row {F : U} {y A B} (hy : slots y = F • packed A B) (q : Fin 3 × Fin 20) {part} (hp : part = 0 ∨ part = 1)
    (scale) (x : Fin 256 → ℤ) (hx : ∀ i, (x i : ZMod P4) = scale * (if part = 0 then A else B) (q.1, q.2, i)) :
    Shows (weightsAt {row q} part scale F) Q y .univ x :=
  image_singleton row q ▸ hF.out.2.2.2.2.1 {q} part scale F y _ x F.isUnit fun i _ => by
    have : onRow y q i = algebraMap _ _ F.val * (A (q.1, q.2, i) + (⟨0, pairDelta⟩ : PairRing) * B (q.1, q.2, i)) := by
      simp only [onRow, hy, Pi.smul_apply, Units.smul_def, Algebra.smul_def, coef_mul, packed]
      rw [hF.out.2.2.1]
    rw [sum_singleton, this, hx]
    rcases hp with rfl | rfl <;> simp <;> ring

theorem coef_sbar (A B i s) (r : Fin 3 × Fin 20) (t) :
    coef (fun a => (packed A B * slots (RingSk.element (keyRowSum i s))) (r.1, r.2, a)) t = ∑ j, sbarAt i j r *
      (polyMul (fun a => A (r.1, r.2, a)) (polyConj (keyPolynomial s j)) t +
        (⟨0, pairDelta⟩ : PairRing) * polyMul (fun a => B (r.1, r.2, a)) (polyConj (keyPolynomial s j)) t) := by
  have prod (f g a) := congrFun (hF.out.2.2.2.1 f g) a
  simp only [Pi.mul_apply] at prod
  simp only [Pi.mul_apply, packed, hF.out.2.2.2.2.2.2.2 i s r, spell_add, mul_sum, mul_left_comm _ (sbarAt ..), add_mul,
    mul_assoc, prod, coef_sum, coef_mul, coef_add, hF.out.2.2.1 _]
omit hF in
theorem source_row : ∀ (k : Fin 7) j, (∀ r, (nonceSource k j).2.1 = row r ↔ r = (0, (noncePlace k j).2)) ∧
    ((nonceSource k j).2.2 = 0 ∨ (nonceSource k j).2.2 = 1) := by decide +kernel
def six (j : Fin 11) : ℤ := if 5 ≤ j.val then 6 else 1
theorem sum_sbar (A B : Slot → ℤ) (i : Fin 5) (k : Fin 7) (s t)
    (hk : ∀ j, (nonceSource (if i.val < 3 then i.val else 6) j).2 = (nonceSource k j).2) :
    2 * keyRowCofactor * ∑ r : Fin 3 × Fin 20, (algebraMap _ _ (keyRowFactor * (chainPrime 7 : ZMod P4)⁻¹) *
      coef (fun a => (packed A B * slots (RingSk.element (keyRowSum i s))) (r.1, r.2, a)) t).re =
    Q * (40 * ∑ j, if 3 ≤ i.val ∧ (nonceSource (if i.val < 3 then i.val else 6) j).1 ≠ i.val - 3 then 0 else
     six j * polyMul (fun a => (if (nonceSource k j).2.2 = 0 then A else B) (0, (noncePlace k j).2, a)) (polyConj (keyPolynomial s j)) t : ℤ) := by
  have zero : 2 * keyRowCofactor * (keyRowFactor * (chainPrime 7 : ZMod P4)⁻¹) * chainPrime 7 * (2 * keyRowCofactor * keyRowFactor)⁻¹ = 1 := by
    rw [cofactor_eq, factor_eq]; decide +kernel
  have one : 2 * keyRowCofactor * (keyRowFactor * (chainPrime 7 : ZMod P4)⁻¹) * chainPrime 7 * (2 * keyRowCofactor * keyRowFactor * (7 * pairDelta))⁻¹ *
      (7 * pairDelta) = 1 := by rw [cofactor_eq, delta_eq, factor_eq]; decide +kernel
  simp only [coef_sbar, mul_sum, re_sum, Int.cast_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (0, (noncePlace k j).2) (fun r _ hr => by simp [sbarAt, hk, ((source_row k j).1 r).not.2 hr]) (by simp)]
  simp only [sbarAt, hk, ((source_row k j).1 _).2 rfl, ne_eq, not_true, or_false]
  by_cases h : 3 ≤ i.val ∧ ¬(nonceSource (if i.val < 3 then i.val else 6) j).1 = i.val - 3
  · simp [h]
  have w : ((if 5 ≤ j.val then 6 else 1 : ZMod P4)) = six j := by rw [six]; split_ifs <;> simp
  rw [if_neg h, if_neg h, w]
  rcases (source_row k j).2 with h | h <;> simp only [h, if_true, one_ne_zero, if_false] <;>
    simp [QuadraticAlgebra.algebraMap_eq, -mul_eq_mul_left_iff]
  · linear_combination (Q * 40 * six j * polyMul (fun a => A (0, (noncePlace k j).2, a)) (polyConj (keyPolynomial s j)) t : ZMod P4) * zero
  · linear_combination (Q * 40 * six j * polyMul (fun a => B (0, (noncePlace k j).2, a)) (polyConj (keyPolynomial s j)) t : ZMod P4) * one
omit hF in
theorem paired_eq (v : Fin 11 → Fin 256 → ℤ) (s : Pair) (t) : correlation 1 6
    (fun i => v (i.divNat.castAdd 6) i.modNat, fun i => v (i.divNat.natAdd 5) i.modNat) s t =
    ∑ j, six j * polyMul (v j) (polyConj (keyPolynomial s j)) t := by
  have left (j : Fin 5) : keyPolynomial s (j.castAdd 6) = Common.part s.1 j := funext fun a =>
    (congrArg _ (Fin.ext rfl)).trans (Fin.append_left s.1 s.2 (finProdFinEquiv (j, a)))
  have right (j : Fin 6) : keyPolynomial s (j.natAdd 5) = Common.part s.2 j := funext fun a =>
    (congrArg (Fin.append s.1 s.2) (Fin.ext (by simp [finProdFinEquiv]; omega))).trans (Fin.append_right s.1 s.2 (finProdFinEquiv (j, a)))
  have back {n} (g : Fin n → Fin 256 → ℤ) (j) : Common.part (fun i => g i.divNat i.modNat) j = g j := funext fun a =>
    congrArg (fun x : Fin n × Fin 256 => g x.1 x.2) (finProdFinEquiv.left_inv (j, a))
  rw [Fin.sum_univ_add (a := 5) (b := 6), correlation, mul_sum, mul_sum]
  simp only [left, right, back fun j : Fin 5 => v (j.castAdd 6), back fun j : Fin 6 => v (j.natAdd 5)]
  exact congrArg₂ _ (sum_congr rfl fun j _ => by rw [six, if_neg (by simp)]) (sum_congr rfl fun j _ => by rw [six, if_pos (by simp)])
end Graupel.Proof.Noise.Slots.Outs
