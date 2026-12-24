import Gyre.Online.Proof.LawView
/-! # Draws with a chosen nonce

The witnesses and controls all take `m = 0`, `u = 0` and a small nonce `y`, for which each opened value can be computed. -/
noncomputable section
namespace Gyre.Online
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

variable {A : Mat} {s : Pair} {d t : Vec 6 Fq} {c : Fin 256 → ℤ} {y : Vec 5 ℤ} {m' W : Vec 6 ℤ}

theorem mem_boxInt {n w : ℕ} {lo' : ℤ} {v : Vec n ℤ} (h : ∀ i, lo' ≤ v i ∧ v i ≤ lo' + w) :
    v ∈ (boxInt n lo' w).support := by
  obtain ⟨x, rfl⟩ := exists_fromBox h
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨x, PMF.mem_support_uniformOfFintype x, rfl⟩
theorem mem_masks {m : Pair} (h : InRange m) : m ∈ masks.support := by
  simp only [masks, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨m.1, mem_boxInt fun i => by have := h.1 i; omega, m.2, mem_boxInt fun k => by have := h.2 k; omega, rfl⟩
/-- The wide nonce whose nonce is `y`, for `m = 0`. -/
def wide (y : Vec 5 ℤ) : Vec 5 Fq := modq fun i => 8 * (523776 + y i)
theorem nonceOf_wide (hy : ∀ i, |y i| ≤ 1000) : nonceOf (wide y) 0 = y := funext fun i => by
  have := abs_le.1 (hy i)
  have e : ((wide y i).val : ℤ) = 8 * (523776 + y i) := val_of_int rfl (by omega) (by omega)
  simp only [nonceOf, Pi.zero_apply]; omega
/-- The view of this draw. -/
abbrev chosen (A : Mat) (s : Pair) (d : Vec 6 Fq) (y : Vec 5 ℤ) (m' : Vec 6 ℤ) (c : Fin 256 → ℤ) : View :=
  viewOf A s (maskSample A (0, m')) d (wide y) 0 c
theorem psi_chosen (hy : ∀ i, |y i| ≤ 1000) (hb : Bounds c s t) (i) :
    (((chosen A s d y m' c).2.1 i).val : ℤ) = 8 * (523776 + y i + scale c s.1 i) := by
  have := abs_le.1 (hy i); have := abs_le.1 (hb.one i)
  refine val_of_int ?_ (by omega) (by omega)
  simp only [viewOf, wide, modq, Pi.add_apply, Pi.smul_apply]
  rw [nsmul_eq_mul, scale_modq_apply]; push_cast; ring
theorem z_chosen (hy : ∀ i, |y i| ≤ 1000) (hb : Bounds c s t) (ct : Bytes) :
    (signature A t ct c (chosen A s d y m' c) 0).z = modq y + scale c (modq s.1) := funext fun i => by
  have h := psi_chosen (A := A) (d := d) (m' := m') hy hb i
  have e : ((((chosen A s d y m' c).2.1 i).val / 8 : ℕ) : ℤ) = 523776 + y i + scale c s.1 i := by omega
  have e' := congrArg (Int.cast : ℤ → Fq) e
  rw [Int.cast_natCast] at e'
  simp only [signature, Pi.add_apply, Pi.zero_apply, scale_modq_apply, modq]
  rw [e']; push_cast; ring
theorem low_chosen (hy : ∀ i, |y i| ≤ 1000) (hW : ∀ k, A.app (modq y) k = (W k : ℤ))
    (hr : ∀ k, -261684 ≤ W k + m' k ∧ W k + m' k ≤ 261683) (hb : Bounds c s t) :
    rounded d (scaled A (wide y) (maskSample A (0, m')) 0) 0 = 0 ∧
      ∀ k, vOf (chosen A s d y m' c) k = W k + m' k - scale c s.2 k := by
  have hx (k) : scaled A (wide y) (maskSample A (0, m')) 0 k = ((16 * (W k + m' k + 261880) : ℤ) : Fq) := by
    rw [scaled_eq (m := (0, m')), nonceOf_wide hy, hW]; simp
  have hw : rounded d (scaled A (wide y) (maskSample A (0, m')) 0) 0 = 0 := funext fun k => by
    have := hr k; have := offset_range (d k)
    rw [rounded, lift_eq (hx k).symm (by omega) (by unfold q; omega), Int.cast_mul,
      show ((16 : ℤ) : ZMod 16) = 0 from rfl]
    simp
  refine ⟨hw, fun k => ?_⟩
  have := hr k; have := abs_le.1 (hb.two k)
  have e : (((chosen A s d y m' c).2.2 k).val : ℤ) = 16 * (W k + m' k + 261880 - scale c s.2 k) := by
    refine val_of_int ?_ (by omega) (by omega)
    simp only [viewOf, Pi.sub_apply, Pi.smul_apply, hx, scale_modq_apply]
    rw [nsmul_eq_mul]; push_cast; ring
  have e1 : ((chosen A s d y m' c).1 k).val = 0 := by
    rw [show (chosen A s d y m' c).1 = _ from hw]; rfl
  unfold vOf; omega
theorem psi_window (hy : ∀ i, |y i| ≤ 1000) (hb : Bounds c s t) (i) :
    8 * 196 ≤ ((chosen A s d y m' c).2.1 i).val ∧ ((chosen A s d y m' c).2.1 i).val < q - 8 * 196 := by
  have h := psi_chosen (A := A) (d := d) (m' := m') hy hb i
  have := abs_le.1 (hy i); have := abs_le.1 (hb.one i)
  unfold q; omega
/-- A signature fixes the nonce of the pass that gives it. -/
theorem nonce_eq {H mu σ} {y : Vec 5 Fq} (h : passOut H A s mu y = some σ) :
    y = σ.z - scale (sampleInBall (H σ.ct)) (modq s.1) := by
  unfold passOut at h
  dsimp only at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  exact (add_sub_cancel_right _ _).symm
end Gyre.Online
