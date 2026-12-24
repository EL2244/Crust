import Graupel.Generator.Proof.Uniform
/-! A uniform place in an arc of `L ≥ w` residues is a mixture of ramps that fall from a place or rise to it. -/
noncomputable section
namespace Graupel.Generator
open Common Classical
open scoped ENNReal

/-- The weight of the ramp at an integer. -/
def rho (w : ℕ) (v : ℤ) : ℕ := if 0 ≤ v ∧ v < w then (w - v).toNat else 0

theorem sum_ramp (w : ℕ) : 2 * ∑ i : Fin w, (w - i.val) = w * (w + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => w - i) w]
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [mul_add, ih]; ring

theorem sum_rho (w : ℕ) (v : ℤ) : ∑ i : Fin w, (if v = (i.val : ℤ) then w - i.val else 0) = rho w v := by
  unfold rho
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨v.toNat, by omega⟩ : Fin w)]
    · rw [if_pos (by simp; omega)]; simp; omega
    · intro i _ hi
      rw [if_neg]; intro hv; apply hi; ext; simp; omega
    · simp
  · refine Finset.sum_eq_zero fun i _ => if_neg ?_
    have := i.2; omega

theorem rho_pair (w : ℕ) (s : ℕ) (x : ℤ) :
    rho w (x - s) + rho w (s + w - x) = if (s : ℤ) ≤ x ∧ x ≤ s + w then w else 0 := by
  unfold rho; split_ifs <;> omega

theorem rho_cover (w m : ℕ) (x : ℤ) :
    rho w x + rho w ((w + m : ℕ) - 1 - x) + ∑ s ∈ Finset.range m, (if (s : ℤ) ≤ x ∧ x ≤ s + w then 1 else 0) =
      if 0 ≤ x ∧ x < (w + m : ℕ) then w + 1 else 0 := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; unfold rho; split_ifs <;> omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    revert ih
    generalize (∑ s ∈ Finset.range m, (if (s : ℤ) ≤ x ∧ x ≤ s + w then 1 else 0)) = t
    unfold rho; split_ifs <;> omega

variable {w : ℕ} [NeZero w]

theorem ramp_apply (i : Fin w) : ramp w i = (2 * (w - i.val) : ℕ) * ((w * (w + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hs : (∑' i : Fin w, ((w - i.val : ℕ) : ℝ≥0∞)) = (∑ i : Fin w, (w - i.val) : ℕ) := by
    rw [tsum_fintype]; push_cast; rfl
  have hw := NeZero.pos w
  have h2 := sum_ramp w
  have h0 : ∑ i : Fin w, (w - i.val) ≠ 0 := by intro h; rw [h] at h2; have : 0 < w * (w + 1) := by positivity
                                               omega
  unfold ramp
  rw [dif_pos ⟨by rw [hs]; exact_mod_cast h0, by rw [hs]; simp⟩, PMF.normalize_apply, hs, ← h2]
  push_cast
  rw [ENNReal.mul_inv (by simp) (by simp), mul_mul_mul_comm, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

theorem ramp_map (g : ℤ → ℤ) (x v : ℤ) (h : ∀ e, x = g e ↔ v = e) :
    (ramp w).map (fun e => g e.val) x = (2 * rho w v : ℕ) * ((w * (w + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [map_apply_fin, ← sum_rho, Finset.mul_sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [h, ramp_apply]
  split_ifs <;> simp

/-- The place at which the ramp ends. -/
def land (y : Bool × ℕ) (e : ℤ) : ℤ := if y.1 then y.2 + e else y.2 - e

theorem split_ramp {L : ℕ} [NeZero L] (hL : w ≤ L) :
    (split w L).bind (fun y => (ramp w).map fun e => land y e.val) = (unif (Fin L)).map fun i => (i.val : ℤ) := by
  obtain ⟨m, hm, hLm⟩ : ∃ m, L - w = m ∧ L = w + m := ⟨_, rfl, by omega⟩
  have hw := NeZero.pos w
  ext x
  have hr : (unif (Fin L)).map (fun i => (i.val : ℤ)) x =
      (if 0 ≤ x ∧ x < (w + m : ℕ) then 1 else 0 : ℕ) * ((w + m : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [map_apply_fin]
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨x.toNat, by omega⟩ : Fin L)]
      · rw [if_pos (by simp; omega)]; simp [← hLm]
      · intro i _ hi
        rw [if_neg]; intro hv; apply hi; ext; simp; omega
      · simp
    · simp only [Nat.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun i _ => if_neg ?_
      have := i.2; omega
  rw [hr, split]
  subst hm
  rw [PMF.monad_map_eq_map, PMF.bind_map, bind_apply_fin]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Function.comp, unif_apply]
  have a1 : (ramp w).map (fun e => land (true, 0) e.val) x = _ := ramp_map (land (true, 0)) x x (by simp [land])
  have a2 : (ramp w).map (fun e => land (false, L - 1) e.val) x = _ :=
    ramp_map (land (false, L - 1)) x ((w + (L - w) : ℕ) - 1 - x) (by intro e; simp only [land]; simp; omega)
  have a3 (s : ℕ) : (ramp w).map (fun e => land (true, s) e.val) x = _ :=
    ramp_map (land (true, s)) x (x - s) (by intro e; simp only [land]; simp; omega)
  have a4 (s : ℕ) : (ramp w).map (fun e => land (false, s + w) e.val) x = _ :=
    ramp_map (land (false, s + w)) x (s + w - x) (by intro e; simp only [land]; simp; omega)
  simp only [a1, a2, a3, a4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool]
  have key := rho_cover w (L - w) x
  have hsum : ∑ s : Fin (L - w), (2 * rho w (x - s.val) + 2 * rho w (s.val + w - x)) =
      2 * w * ∑ s ∈ Finset.range (L - w), (if (s : ℤ) ≤ x ∧ x ≤ s + w then 1 else 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun s => 2 * rho w (x - s) + 2 * rho w (s + w - x)) (L - w), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_add, rho_pair]; split_ifs <;> simp
  set c : ℝ≥0∞ := ((w + (w + (L - w) * 2) : ℕ) : ℝ≥0∞)⁻¹
  set d : ℝ≥0∞ := ((w * (w + 1) : ℕ) : ℝ≥0∞)⁻¹
  have hs2 : ∑ s : Fin (L - w), (c * ((2 * rho w (x - s.val) : ℕ) * d) + c * ((2 * rho w (s.val + w - x) : ℕ) * d)) =
      c * d * (∑ s : Fin (L - w), (2 * rho w (x - s.val) + 2 * rho w (s.val + w - x)) : ℕ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    push_cast; ring
  rw [hs2, hsum]
  have : (w : ℝ≥0∞) * (c * ((2 * rho w x : ℕ) * d)) + ((w : ℝ≥0∞) * (c * ((2 * rho w ((w + (L - w) : ℕ) - 1 - x) : ℕ) * d)) +
      c * d * (2 * w * ∑ s ∈ Finset.range (L - w), (if (s : ℤ) ≤ x ∧ x ≤ s + w then 1 else 0) : ℕ)) =
      c * d * (2 * w * (rho w x + rho w ((w + (L - w) : ℕ) - 1 - x) +
        ∑ s ∈ Finset.range (L - w), (if (s : ℤ) ≤ x ∧ x ≤ s + w then 1 else 0)) : ℕ) := by
    push_cast; ring
  rw [this, key]
  split_ifs
  · have e1 : c = 2⁻¹ * ((w + (L - w) : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (by simp) (by simp)]
      have : w + (w + (L - w) * 2) = 2 * (w + (L - w)) := by ring
      simp only [c]; rw [this, Nat.cast_mul]; rfl
    have e2 : d * (w * (w + 1) : ℕ) = 1 := ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)
    have e3 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
    calc c * d * (2 * w * (w + 1) : ℕ) = (2⁻¹ * 2) * (d * (w * (w + 1) : ℕ)) * ((w + (L - w) : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [e1]; push_cast; ring
      _ = _ := by rw [e2, e3]; simp
  · simp
end Graupel.Generator
