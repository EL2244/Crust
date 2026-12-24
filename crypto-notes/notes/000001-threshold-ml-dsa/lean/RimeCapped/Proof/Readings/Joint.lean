import RimeCapped.Proof.Readings.Fine
/-! # The joint law of a kept draw, its index and its refinement -/
noncomputable section
namespace RimeCapped
open Finset hiding image
open Classical Function Real Common Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {e N : ℝ} {α β : Type}

theorem map_given_apply {p : PMF α} {E : α → Prop} (h : p.toOuterMeasure {x | E x} ≠ 0) (f : α → β) (b : β) :
    (f <$> given p E) b = (mean p fun a => ind (E a ∧ f a = b)) / p.toOuterMeasure {x | E x} := by
  rw [map_apply', ENNReal.eq_div_iff h (event_ne_top _ _), mul_mean_given]
  exact mean_congr _ fun a _ => by by_cases c : E a <;> simp [c]
theorem event_eq_map (p : PMF α) (f : α → β) (b : β) : p.toOuterMeasure {x | f x = b} = (f <$> p) b := by
  rw [map_apply', mean_ind]
/-- Masses on values within the factor k, and a chance of failure that is not small, give a factor for all masses. -/
theorem within_of_some {p p' : PMF (Option β)} {k : ℝ} (k1 : 1 ≤ k) (k2 : k - 1 ≤ 1 / 2 ^ 28)
    (h : ∀ b, p (some b) ≤ .ofReal k * p' (some b) ∧ p' (some b) ≤ .ofReal k * p (some b)) (l : .ofReal (1 / 2 ^ 21) ≤ p' none) :
    Within (1 + 2 ^ 22 * (k - 1)) p p' := by
  have gap (p p' : PMF (Option β)) (h : ∀ b, p' (some b) ≤ .ofReal k * p (some b)) : (p none).toReal ≤ (p' none).toReal + (k - 1) := by
    have a (p : PMF (Option β)) := ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_some_le_one p)
    have s (p : PMF (Option β)) : (p none).toReal + (∑' b, p (some b)).toReal = 1 := by
      rw [← ENNReal.toReal_add (p.apply_ne_top _) (a p), none_add_tsum, ENNReal.toReal_one]
    have m := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (a p)) ((ENNReal.tsum_le_tsum h).trans_eq ENNReal.tsum_mul_left)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at m
    nlinarith [s p, s p', (p none).toReal_nonneg]
  have g1 := gap p p' fun b => (h b).2
  have g2 := gap p' p fun b => (h b).1
  replace l := (ENNReal.ofReal_le_iff_le_toReal (p'.apply_ne_top _)).1 l
  have w : ENNReal.ofReal k ≤ .ofReal (1 + 2 ^ 22 * (k - 1)) := ENNReal.ofReal_le_ofReal (by linarith)
  have fin (p p' : PMF (Option β)) (g : (p none).toReal ≤ (1 + 2 ^ 22 * (k - 1)) * (p' none).toReal) :
      p none ≤ .ofReal (1 + 2 ^ 22 * (k - 1)) * p' none := by
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top none), ← ENNReal.ofReal_toReal (p'.apply_ne_top none), ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal g
  refine ⟨fun | none => fin p p' ?_ | some b => (h b).1.trans (mul_le_mul_left w _),
    fun | none => fin p' p ?_ | some b => (h b).2.trans (mul_le_mul_left w _)⟩
  · nlinarith
  · have : 1 / 2 ^ 22 ≤ (p none).toReal := by linarith
    nlinarith

variable (t : Vec 6 Fq) (h : Centre) (I : Places ρ.m)
/-- A kept draw, the index of its point, and the outcome of its refinement on I. -/
def Row.reading (ρ : Row) (e N : ℝ) (A : Mat) (t : Vec 6 Fq) (h : Centre) (I : Places ρ.m) : PMF (Pair × ρ.Index × Option (Vec 6 ℤ)) :=
  (sure (ρ.coarse e N A t h)).bind fun y => (y, index (image A y - t), ·) <$> finer e A t h y I
theorem mean_reading (g : Pair × ρ.Index × Option (Vec 6 ℤ) → ℝ≥0∞) : mean (ρ.reading e N A t h I) g =
    mean (sure (ρ.coarse e N A t h)) fun y => mean (finer e A t h y I) fun o => g (y, index (image A y - t), o) := by
  simp only [reading, mean_bind, mean_map']
theorem reading_index : (·.2.1) <$> ρ.reading e N A t h I = (fun y => index (image A y - t)) <$> sure (ρ.coarse e N A t h) :=
  ext_mean fun g => by simp only [mean_map', mean_reading, mean_const]
theorem image_refined (y : Pair) (r : Vec 6 ℤ) : image A (y.1, y.2 + r) = image A y + modq r := by
  simp only [image, modq_add, add_assoc]
theorem reading_eq (y : Pair) (k : ρ.Index) (o : Option (Vec 6 ℤ)) : ρ.reading e N A t h I (y, k, o) =
    sure (ρ.coarse e N A t h) y * ind (index (image A y - t) = k) * finer e A t h y I o := by
  rw [← mean_ind_eq, mean_reading, mean, tsum_eq_single y, mul_assoc, ← mean_ind_eq (finer ..), ← mean_mul]
  · simp only [Prod.mk.injEq, true_and, ind_and, mean_mul]
  · intro z hz
    simp [hz]
variable (F : Fit ρ κ) (G : Good ρ κ A) (S : ρ.Side e N)
include F G S
/-- **The joint mass** of the index k, the refinement r and the refined vector (y₁, y₂ + r). -/
theorem reading_some (y : Pair) (k : ρ.Index) (r : Vec 6 ℤ) : ρ.reading e N A t h I (y, k, some r) =
    (if image A (y.1, y.2 + r) = point k + modq r + t then
      .ofReal (bell (lowered e I) (cast (y.1, y.2 + r) - h) / ρ.gridSum e A t h) else 0) * idealFiner k I (some r) := by
  have s := gridSum_pos t h F G S I
  have c : image A (y.1, y.2 + r) = point k + modq r + t ↔ image A y = point k + t := by
    rw [image_refined, add_right_comm, add_left_inj]
  rw [reading_eq, kept_index t h F G S I]
  simp only [c]
  split_ifs with c
  · rw [ENNReal.ofReal_div_of_pos s, ENNReal.ofReal_div_of_pos s, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm,
      bell_mul_finer t h F I S c, mul_right_comm]
  · simp
/-- The mass of the index k with the refinement r. -/
theorem outcome_some (k : ρ.Index) (r : Vec 6 ℤ) : ((·.2) <$> ρ.reading e N A t h I) (k, some r) =
    .ofReal (cosetReal A (lowered e I) h (point k + modq r + t) / ρ.gridSum e A t h) * idealFiner k I (some r) := by
  rw [← tsum_coset_div h ((F.above_lowered S I).positive F) (gridSum_pos t h F G S I), ← ENNReal.tsum_mul_right,
    ← (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight r)).tsum_eq, map_apply', mean, ENNReal.tsum_prod']
  refine tsum_congr fun y => ?_
  rw [tsum_eq_single (k, some r) fun v hv => by rw [ind_neg hv, mul_zero], ind_pos rfl, mul_one]
  exact reading_some t h I F G S y k r
/-- The mass of the index k. -/
theorem reading_index_apply (k : ρ.Index) : ((·.2.1) <$> ρ.reading e N A t h I) k =
    .ofReal (cosetReal A (ρ.broad e) h (point k + t) / ρ.gridSum e A t h) := by rw [reading_index, index_apply t h F G S I]
theorem index_ne_zero (k : ρ.Index) : (ρ.reading e N A t h I).toOuterMeasure {v | v.2.1 = k} ≠ 0 := by
  rw [event_eq_map, reading_index_apply t h I F G S]
  exact (ENNReal.ofReal_pos.2 (div_pos (cosetReal_pos F G (F.above_broad S I) _ _) (gridSum_pos t h F G S I))).ne'
theorem outcome_ne_zero {k : ρ.Index} {r : Vec 6 ℤ} (hr : idealFiner k I (some r) ≠ 0) :
    ((·.2) <$> ρ.reading e N A t h I) (k, some r) ≠ 0 := by
  rw [outcome_some t h I F G S]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (div_pos (cosetReal_pos F G (F.above_lowered S I) _ _) (gridSum_pos t h F G S I))).ne' hr
/-- Given the index, the mass of a refinement is the ideal one times a ratio of two coset sums. -/
theorem given_index_some (k : ρ.Index) (r : Vec 6 ℤ) : ((·.2.2) <$> given (ρ.reading e N A t h I) (·.2.1 = k)) (some r) =
    .ofReal (cosetReal A (lowered e I) h (point k + modq r + t) / cosetReal A (ρ.broad e) h (point k + t)) * idealFiner k I (some r) := by
  have s := gridSum_pos t h F G S I
  rw [map_given_apply (index_ne_zero t h I F G S k), event_eq_map, reading_index_apply t h I F G S,
    mean_congr (ρ.reading e N A t h I) (g' := fun v => ind (v.2 = (k, some r))) fun v _ => ind_congr (by rw [Prod.ext_iff]),
    ← map_apply', outcome_some t h I F G S,
    ENNReal.mul_div_right_comm, ← ENNReal.ofReal_div_of_pos (div_pos (cosetReal_pos F G (F.above_broad S I) _ _) s),
    div_div_div_cancel_right₀ s.ne']
theorem given_index_ratio (k : ρ.Index) (r : Vec 6 ℤ) :
    ((·.2.2) <$> given (ρ.reading e N A t h I) (·.2.1 = k)) (some r) ≤ .ofReal κ.e1 * idealFiner k I (some r) ∧
    idealFiner k I (some r) ≤ .ofReal κ.e1 * ((·.2.2) <$> given (ρ.reading e N A t h I) (·.2.1 = k)) (some r) := by
  have b := cosetReal_pos F G (F.above_broad S I) h (point k + t)
  rw [given_index_some t h I F G S, ← mul_assoc, ← ENNReal.ofReal_mul F.e1_pos.le]
  refine ⟨mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _, le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)⟩
  · exact (div_le_iff₀ b).2 (cosetReal_ratio F G (F.above_lowered S I) (F.above_broad S I) _ _ _ _)
  · rw [← mul_div_assoc, one_le_div b]
    exact cosetReal_ratio F G (F.above_broad S I) (F.above_lowered S I) _ _ _ _
/-- **Given the index, the outcome is nearly the ideal one.** -/
theorem given_index_within (k : ρ.Index) :
    Within (1 + 2 ^ 22 * (κ.e1 - 1)) ((·.2.2) <$> given (ρ.reading e N A t h I) (·.2.1 = k)) (idealFiner k I) :=
  within_of_some F.one_le_e1 F.e1_sub_le (given_index_ratio t h I F G S k) (idealFiner_none F I k)
/-- **Given the index and the refinement, the refined vector is Gaussian on its coset.** -/
theorem given_outcome {k : ρ.Index} {r : Vec 6 ℤ} (hr : idealFiner k I (some r) ≠ 0) :
    (fun v => (v.1.1, v.1.2 + r)) <$> given (ρ.reading e N A t h I) (·.2 = (k, some r)) = onCoset e A h I (point k + modq r + t) := by
  have s := gridSum_pos t h F G S I
  refine PMF.ext fun y => ?_
  obtain ⟨y, rfl⟩ := (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight r)).surjective y
  change _ = onCoset e A h I _ (y.1, y.2 + r)
  rw [map_given_apply ((event_eq_map _ _ _).trans_ne (outcome_ne_zero t h I F G S hr)), event_eq_map, outcome_some t h I F G S,
    mean_congr (g' := fun v => ind (v = (y, k, some r))) _ fun v _ => ind_congr (by simp [Prod.ext_iff, and_comm]), mean_ind_eq,
    reading_some t h I F G S, ENNReal.mul_div_mul_right _ _ hr (PMF.apply_ne_top _ _), onCoset_apply F G (F.share S).1 (F.share S).2]
  split_ifs
  · rw [← ENNReal.ofReal_div_of_pos (div_pos (cosetReal_pos F G (F.above_lowered S I) _ _) s), div_div_div_cancel_right₀ s.ne']
  · simp
end RimeCapped
