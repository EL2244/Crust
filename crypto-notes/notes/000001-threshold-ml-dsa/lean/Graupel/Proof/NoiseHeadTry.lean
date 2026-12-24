import Graupel.Proof.NoiseHeadRows
import Graupel.Proof.NoiseHeadSums
noncomputable section
namespace Graupel.Proof.Noise.Slots.Outs
open Finset Function Graupel.Proof.Rows
open Graupel (maskSpot)

theorem mask_sum {σ : Spot → ℤ} (hσ : Signed σ) (k) :
    ∑ i : Fin 12, -(((P4 + 2 ^ i.val) / 2 ^ (i.val + 1) * (P4 / 2 + 1) : ℕ) : ZMod P4) *
      (σ (maskSpot k i false) * σ (partner 0 (maskSpot k i false)) : ℤ) = (mask (indexOf σ k) : ZMod P4) - K0 := by
  have next : ∀ k i, partner 0 (maskSpot k i false) = maskSpot k i true := by decide +kernel
  have sign (i) : σ (maskSpot k i false) * σ (maskSpot k i true) = 1 ∨ σ (maskSpot k i false) * σ (maskSpot k i true) = -1 := by
    rcases hσ (maskSpot k i false) with h | h <;> rcases hσ (maskSpot k i true) with h' | h' <;> simp [h, h']
  have half : 2 * ((P4 / 2 + 1 : ℕ) : ZMod P4) = 1 := by decide +kernel
  rw [show (K0 : ZMod P4) = ∑ i : Fin 12, (((P4 + 2 ^ i.val) / 2 ^ (i.val + 1) * (P4 / 2 + 1) : ℕ) : ZMod P4) by decide +kernel,
    mask, ← Fin.sum_univ_eq_sum_range (fun i => indexOf σ k / 2 ^ (11 - i) % 2 * ((P4 + 2 ^ i) / 2 ^ (i + 1))) 12,
    Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [indexOf, digit _ (fun i => by rcases sign i with h | h <;> simp [h]) i, next, Nat.cast_mul, Nat.cast_mul]
  generalize (((P4 + 2 ^ i.val) / 2 ^ (i.val + 1) : ℕ) : ZMod P4) = b
  rcases sign i with h | h <;> rw [h]
  · simp
  · simp only [sub_neg_eq_add, Int.reduceAdd, Int.reduceDiv, Int.toNat_one, Int.cast_neg, Int.cast_one, Nat.cast_one]
    linear_combination b * half

def headRows (k : Fin 7) : Finset (Fin 3 × Fin 20) := univ.filter fun r => r.1 = 0 ∧
  (r.2 = (maskSpot k 0 false).1 ∨ r.2 = coinPlace k ∨ ∃ i : Fin 219, r.2 = (noiseSpot k (.inr i)).1)
theorem headWeights_eq (k) : headWeights k = weightsAt ((headRows k).image row) 0 1 (1 / gone 7 1 : U) := by
  rw [headWeights, one_div, ← ZMod.inv_coe_unit, gone_coe]
  refine congrArg₂ (weightsAt · 0 1 ·) ?_ rfl
  revert k; decide +kernel
def terms (X : Fin 4 → Slot → ℤ) (k : Fin 7) : ZMod P4 :=
  ∑ i : Fin 12, -(((P4 + 2 ^ i.val) / 2 ^ (i.val + 1) * (P4 / 2 + 1) : ℕ) : ZMod P4) * X 0 (0, maskSpot k i false) +
    ∑ i : Fin 219, (if i.val < 40 then 1 else if i.val < 80 then 300 else if i.val < 120 then 90000 else 385727 : ZMod P4) *
      X 1 (0, noiseSpot k (.inr i)) + 17365 * X 2 (0, coinPlace k, 0) + 31483 * X 3 (0, coinPlace k, 0)
theorem terms_eq (X k) : terms X k = ∑ r ∈ headRows k, ∑ a, ∑ n, headWeight k n (r.1, r.2, a) * X n (r.1, r.2, a) := by
  have one (w : ZMod P4) (g : Slot → ZMod P4) : ∑ r ∈ headRows k, ∑ a, (if r.1 ≠ 0 then 0 else
      if noiseSpot k (.inl 0) = (r.2, a) then w else 0) * g (r.1, r.2, a) = w * g (0, coinPlace k, 0) := by
    simpa only [Fintype.sum_unique, coin_first] using pick (ι := Unit) (headRows k) (fun _ => noiseSpot k (.inl 0)) (fun _ => w) g
      fun _ => by simp [headRows, coin_first]
  simp only [Fin.sum_univ_four, sum_add_distrib, headWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [pick (headRows k) (maskSpot k · false) _ (fun s => X 0 s) fun i => by simp [headRows, maskSpot],
    pick (headRows k) (fun i => noiseSpot k (.inr i)) _ (fun s => X 1 s) fun i => by
      simp only [headRows, mem_filter, mem_univ, true_and]; exact .inr (.inr ⟨i, rfl⟩),
    one _ fun s => X 2 s, one _ fun s => X 3 s, terms]
theorem head_sum {σ : Spot → ℤ} (hσ : Signed σ) (u A B : Slot → ℤ) (k)
    (hA : A (0, coinPlace k, 0) = ∑ i : Fin 346, u (0, noiseSpot k (.inl i)))
    (hB : B (0, coinPlace k, 0) = ∑ i : Fin 346 with i.val < 123, u (0, noiseSpot k (.inl i))) :
    ((noiseOf (fun i => u (0, noiseSpot k i)) + mask (indexOf σ k) - K0 : ℤ) : ZMod P4) =
      terms ![fun s => σ s.2 * σ (partner 0 s.2), u, fun s => (A s - B s) * (A s - B s), fun s => B s * B s] k := by
  have rest : A (0, coinPlace k, 0) - B (0, coinPlace k, 0) = ∑ i : Fin 346 with 123 ≤ i.val, u (0, noiseSpot k (.inl i)) := by
    rw [hA, hB, ← sum_filter_add_sum_filter_not univ (fun i : Fin 346 => i.val < 123), add_sub_cancel_left]
    simp only [not_lt]
  simp only [terms, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mask_sum hσ, rest, hB, noiseOf]
  push_cast
  ring

theorem point_turn (n : ℕ) : point (n * 512) = 1 := by
  have : point 512 = 1 := by
    rw [point, ← pow_mul]; exact (fast_eq _ 80 _ (by norm_num)).trans (by decide +kernel)
  rw [point, mul_comm n, pow_mul, ← point, this, one_pow]
variable [hF : Fact First] {r : Run}
theorem shows_sum (rows) (F : U) (y : RingSk) (V : Slot → ZMod P4) (hy : slots y = fun s => algebraMap _ _ (F * (256 * V s))) (x : ℤ)
    (hx : (x : ZMod P4) = ∑ r ∈ rows, ∑ a, V (r.1, r.2, a)) :
    Shows (weightsAt (rows.image row) 0 1 F) Q y {0} fun _ => x :=
  hF.out.2.2.2.2.1 rows 0 1 F y _ _ F.isUnit fun i hi => by
    obtain rfl : i = 0 := hi
    have : (256 : ZMod P4)⁻¹ * 256 = 1 := by decide +kernel
    simp only [onRow, coef, hy, Fin.val_zero, Nat.sub_zero, point_turn, mul_one, ← map_sum, if_true, QuadraticAlgebra.re_smul,
      QuadraticAlgebra.algebraMap_re, hx, pow_zero, one_mul, smul_eq_mul, ← mul_sum]
    linear_combination (-(F * ∑ r ∈ rows, ∑ a, V (r.1, r.2, a))) * this
theorem gives_weighed (x : Fin 4 → Ct) (X : Fin 4 → Slot → ℤ) (hX : ∀ n, r.val (x n) = whole (X n)) (w : Fin 4 → Slot → ZMod P4) :
    Gives r (do rescale (← ptdot ⟨0, 7, 1, 4⟩ (List.ofFn fun n =>
      (x n, plain 4 fun s => w n s * (256 * ((x n).factor⁻¹ : U))))) 1)
    fun c => slots (r.vs c.wire) = fun s => algebraMap _ _ ((1 / gone 7 1 : U) * (256 * ∑ n, w n s * X n s)) :=
  (gives_ptdot _ _ _).bind fun _ hc => (gives_rescale hc.1 le_rfl 1).mono fun d hd => by
    have one (n) : slots (plain 4 (fun s => w n s * (256 * ((x n).factor⁻¹ : U))) r.E) * slots (r.vs (x n).wire) =
        fun s => algebraMap _ _ (256 * (w n s * X n s)) := funext fun s => by
      have := congrFun (hX n) s
      rw [Run.val, Pi.smul_apply, Units.smul_def, Algebra.smul_def, whole] at this
      rw [near_four.1 (near_plain 4 _), Pi.mul_apply]
      simp only [map_mul, map_intCast, ← this]
      ring
    rw [slots_val hd, List.map_ofFn, List.sum_ofFn]
    funext s
    simp only [comp_def, one]
    simp [slots_eq, Units.smul_def, Algebra.smul_def, mul_sum]
theorem gives_head (x : Fin 4 → Ct) (X : Fin 4 → Slot → ℤ) (hX : ∀ n, r.val (x n) = whole (X n)) (k) :
    Gives r (do rescale (← ptdot ⟨0, 7, 1, 4⟩ (List.ofFn fun n =>
      (x n, plain 4 fun s => headWeight k n s * (256 * ((x n).factor⁻¹ : U))))) 1)
    fun c => ∀ H : ℤ, H = terms X k → Shows (headWeights k) Q (r.vs c.wire) {0} fun _ => H :=
  (gives_weighed x X hX (headWeight k)).mono fun _ h H e => headWeights_eq k ▸ shows_sum _ _ _ _ h H (e.trans (terms_eq X k))
end Graupel.Proof.Noise.Slots.Outs
