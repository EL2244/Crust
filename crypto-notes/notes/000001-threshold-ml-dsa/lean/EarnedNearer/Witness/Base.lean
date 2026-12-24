import EarnedNearer.Witness.BaseClaims
import EarnedNearer.Main
import RimeCapped.Proof.Prices.Prices
/-! # The masked sum on the draws and tests of Rime under two counts -/
noncomputable section
namespace EarnedNearer.Witness
open Classical Finset Real Common RimeCapped Row
open Smoothing (join barA Ix red)
open scoped ENNReal Matrix
variable {ρ : Row} {t : ℕ}

theorem sum_join (P : Fin t → PMF (Ix → ℤ)) : (fun y => ∑ i, y i) <$> each t (fun i => (P i).map join.symm) =
    ((fun y => ∑ i, y i) <$> each t P).map (join (S := ℤ)).symm := by
  rw [← Subgaussian.pi_eq_each, ← Subgaussian.pi_eq_each, Subgaussian.pi_map]
  show PMF.map _ _ = PMF.map _ (PMF.map _ _)
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext y
  apply join.injective
  rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply]
  funext j
  rcases j with j | j
  · simp only [Smoothing.join_inl, Prod.fst_sum, Finset.sum_apply]
    exact sum_congr rfl fun i _ => (Smoothing.join_inl _ j).symm.trans (congrFun (join.apply_symm_apply (y i)) _)
  · simp only [Smoothing.join_inr, Prod.snd_sum, Finset.sum_apply]
    exact sum_congr rfl fun i _ => (Smoothing.join_inr _ j).symm.trans (congrFun (join.apply_symm_apply (y i)) _)
theorem eq_map {P : PMF Pair} {Q : PMF (Ix → ℤ)} (h : ∀ y, P y = Q (join y)) : P = Q.map join.symm :=
  PMF.ext fun y => (h y).trans (Subgaussian.map_equiv_apply Q join.symm y).symm
theorem weight_join (A : Mat) (I : Places ρ.m) (w : Vec 6 Fq) (u : Centre) (y : Pair) :
    weight (barA A) (join (lowered 0 I)) (join u) (fun c => w (finProdFinEquiv c)) (join y) = RimeCapped.weight A I w u y := by
  rw [weight_eq, RimeCapped.weight_eq, bell_eq]
  have e : join (-u) = -join u := funext fun j => by rcases j with j | j <;> rfl
  simp only [image_iff, e]
theorem len_join (I : Places ρ.m) (c : Challenge) (x : Centre) : len (join (lowered 0 I)) (join (ρ.shift c x)) = nu I c x := by
  rw [len, nu, inner_eq]; simp only [sq]
theorem theta_join {κ : Choice} (F : RimeCapped.Fit ρ κ) (I : Places ρ.m) (c : Challenge) (x : Centre) (y : Pair) :
    theta (join (lowered 0 I)) ρ.M (join (ρ.shift c x)) (join y) = Row.theta I c x y := by
  have P := ((F.above_zero I).positive F).joined
  have e : ip (join (lowered 0 I)) (fun j => ((join y j : ℤ) : ℝ)) (join (ρ.shift c x)) = Row.inner I (cast y) (ρ.shift c x) := by
    rw [inner_eq]; exact sum_congr rfl fun j _ => by rcases j with j | j <;> rfl
  rw [theta_eq P (zero_lt_one.trans F.orders.1), ip_add _ (fun j => ((join y j : ℤ) : ℝ)), ← len_sq P, len_join, e, Row.theta]
  ring

theorem atBase : AtBase := by
  intro ρ κ h0 g t F F' A G accept acc I c x w hc run
  have P := ((F.above_zero I).positive F).joined
  have M0 := zero_lt_one.trans F.orders.1
  have G' : Good κ (barA A) (join (lowered 0 I)) := by
    unfold Good
    convert G I using 2
    funext i
    rcases i with i | i <;> simp [Smoothing.join_inl, Smoothing.join_inr, lowered]
  let p (i : Fin t) (z : Ix → ℤ) : ℝ := (accept (theta (join (lowered 0 I)) ρ.M (join (ρ.shift c (x i))) z) true).toReal
  have hp (i z) : InBand κ.d0 (theta (join (lowered 0 I)) ρ.M (join (ρ.shift c (x i))) z) (p i z) :=
    ⟨ENNReal.toReal_nonneg, (acc _).1, (acc _).2.1⟩
  have hc' (i) : κ.clip ρ.M (len (join (lowered 0 I)) (join (ρ.shift c (x i)))) ≤ 1 / 2 := by rw [len_join]; exact hc i
  have key := Main.maskedSum _ _ (barA A) _ κ h0 ρ.M g t F' P G' (fun i c => w i (finProdFinEquiv c)) (fun i => join (ρ.shift c (x i))) p hc' hp
  simp only [len_join] at key
  have H := F'.half P G'
  have tsum_join (i) (u : Centre) : ∑' z, weight (barA A) (join (lowered 0 I)) (join u) (fun c => w i (finProdFinEquiv c)) z =
      ∑' y, RimeCapped.weight A I (w i) u y := by
    rw [← (join (S := ℤ)).tsum_eq]; simp only [weight_join]
  have ideal (i) : onCoset 0 A (-ρ.shift c (x i)) I (w i) = (weighted (weight (barA A) (join (lowered 0 I)) (join (ρ.shift c (x i)))
      fun c => w i (finProdFinEquiv c))).map join.symm := eq_map fun y => by
    rw [onCoset_weight I _ _ F G, H.ideal_apply, weight_join, tsum_join]
  have real (i) : Prod.fst <$> given (run i) (·.2) = (weighted fun z : Ix → ℤ => if barA A *ᵥ red z = fun c => w i (finProdFinEquiv c) then
      phi (join (lowered 0 I)) (fun j => z j) * p i z else 0).map join.symm := eq_map fun y => by
    have Z0 := tsum_weight_pos I (w i) 0 F G
    obtain ⟨s0, s1⟩ := Main.masses _ _ (barA A) _ κ h0 ρ.M g t F' P G' (fun c => w i (finProdFinEquiv c)) _ (p i) (hc' i) (hp i) _
      List.mem_cons_self
    have mass (y : Pair) : onCoset 0 A 0 I (w i) y * accept (Row.theta I c (x i) y) true = .ofReal (if barA A *ᵥ red (join y) =
        fun c => w i (finProdFinEquiv c) then phi (join (lowered 0 I)) (fun j => ((join y j : ℤ) : ℝ)) * p i (join y) else 0) *
          (ENNReal.ofReal (∑' y, RimeCapped.weight A I (w i) 0 y))⁻¹ := by
      have a := onCoset_weight I (w i) 0 F G y
      rw [neg_zero, ENNReal.ofReal_div_of_pos Z0, ← weight_join, weight] at a
      have z : join (0 : Centre) = 0 := funext fun j => by rcases j with j | j <;> rfl
      rw [a, z, div_eq_mul_inv, mul_right_comm]
      congr 1
      split_ifs
      · simp only [p, theta_join F, Pi.zero_apply, add_zero]
        rw [ENNReal.ofReal_mul (phi_nonneg _ _), ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
      · simp
    have K0 : (ENNReal.ofReal (∑' y, RimeCapped.weight A I (w i) 0 y))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
    have K1 : (ENNReal.ofReal (∑' y, RimeCapped.weight A I (w i) 0 y))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 Z0).ne'
    have total := (tsum_congr mass).trans ENNReal.tsum_mul_right
    rw [(join (S := ℤ)).tsum_eq fun z => ENNReal.ofReal (if barA A *ᵥ red z = fun c => w i (finProdFinEquiv c) then
      phi (join (lowered 0 I)) (fun j => z j) * p i z else 0)] at total
    rw [run_given _ _ (total.trans_ne (mul_ne_zero s0 K0)), total, mass, ENNReal.mul_div_mul_right _ _ K0 K1, weighted, dif_pos ⟨s0, s1⟩,
      PMF.normalize_apply, div_eq_mul_inv]
  simp only [ideal, real, sum_join]
  exact (renyi_map (by linarith [F'.orders.2.1]) _ _ _).trans key
end EarnedNearer.Witness
