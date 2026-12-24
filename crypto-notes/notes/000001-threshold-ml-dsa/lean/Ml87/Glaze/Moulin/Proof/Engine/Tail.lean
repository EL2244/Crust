import Ml87.Glaze.Moulin.Proof.Engine.BaseEach
import Ml87.Glaze.Moulin.Proof.Engine.BaseSampler
import Ml87.Glaze.Moulin.Proof.Engine.TailForm
import Ml87.Glaze.Moulin.Proof.Engine.TailRes
import Ml87.Glaze.Moulin.Proof.Engine.TailUnit
-- A copy of `Moulin.Proof.Engine.Tail`, cut to what is used here, with no constant changed.
open Common Common.Subgaussian Shared.Circuit.Stock Moulin.Base
noncomputable section
namespace Moulin.Engine.Tail
open Classical Finset Real
open scoped ENNReal
open _root_.Common (gauss)
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto Under)
variable {ι Q' : Type} [Fintype ι] {R : Q' → Type} {G : Setup}
attribute [local irreducible] elems len2

theorem lawOf_elems (a : (x : Q') → PMF (R x)) (p : Coin.Prog Q' R ℤ) :
    lawOf a (family fun _ : ι => elt 1 p) = (Subgaussian.pi fun _ : ι × Fin 16384 => lawOf a p).map elems := by
  ext v
  let e : (ι × Fin 16384 → ℤ) ≃ (ι → O) :=
    ⟨elems, fun v j => co (v j.1) j.2, fun x => funext fun j => co_elems x j.1 j.2, elems_co⟩
  refine Eq.trans ?_ (map_equiv_apply _ e v).symm
  rw [lawOf_family]
  refine Eq.trans ?_ (pi_apply _ _).symm
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [lawOf_elt _ one_pos, if_pos ((In_iff (one_dvd _)).2 fun i h => absurd (one_dvd i) h)]
  exact Fintype.prod_equiv (finCongr (Nat.div_one _)) _ _ fun j => by rw [one_mul]; rfl
theorem lawD_elems (exact : Bool) (l : Dist) : lawD (G := G) exact (family fun _ : ι => elt 1 (draw l)) =
    (Subgaussian.pi fun _ : ι × Fin 16384 => l.pmf exact).map elems := by
  rw [lawD_eq, lawOf_elems, ← lawD_eq, lawD_draw]
theorem mean_string (f : (Fin 176 → O) → ℝ≥0∞) : mean (lawH 0 (crs (G := G))) (fun s => f s.a) =
    mean (Subgaussian.pi fun _ : Fin 176 × Fin 16384 => upto Q) fun a => f (elems a) := by
  simp only [crs, lawH_eq, lawOf_bind, lawOf_pure, Base.mean_bind, Base.mean_pure, Base.mean_const]
  rw [lawOf_elems, Base.mean_map]
  rfl

def lost (a : Fin 176 → O) (x : Fin 4 × Fin 16384 → ℤ) (z : Fin 176 × Fin 16384 → ℤ) : ℝ≥0∞ :=
  if (len2 (fun k => elems z k - cen π0 (pos Q (a k * elems x 0 + elems z k))) : ℝ) ≤ (2 ^ (59.05 : ℝ)) ^ 2 ∧
    len2 (elems x) ≤ 1120 ^ 2 then 0 else 1
theorem long_eq (exact : Bool) (s : Crs G) : long exact s = mean (Subgaussian.pi fun _ => Dist.small.pmf exact) fun x =>
    mean (Subgaussian.pi fun _ => (Dist.wide 16 9062201101803).pmf exact) (lost s.a x) := by
  simp only [long, lawD_bind, lawD_pure, lawD_elems, Base.mean_bind, Base.mean_map, Base.mean_pure]
  rfl
theorem long_true : mean (lawH 0 (crs (G := G))) (long true) ≤ 3 * pow2 (-140) := by
  rw [funext (long_eq (G := G) true), mean_string fun a => mean _ fun x => mean _ (lost a x), Base.mean_comm]
  refine (Base.mean_mono _ (g' := fun x => (if len2 (elems x) ≤ 1120 ^ 2 then 0 else 1) +
    ((if Unit0 (elems x 0) then 0 else 1) + pow2 (-140))) fun x _ => ?_).trans ?_
  · by_cases h1 : len2 (elems x) ≤ 1120 ^ 2
    · by_cases h2 : Unit0 (elems x 0)
      · rw [if_pos h1, if_pos h2, zero_add, zero_add]
        refine le_trans (le_of_eq ?_) (ph_tail h2)
        unfold lost
        simp only [h1, and_true]
        rfl
      · rw [if_neg h2]
        exact (Base.mean_le_one _ fun a => Base.mean_le_one _ fun z => by unfold lost; split_ifs <;> simp).trans
          (le_add_left le_self_add)
    · rw [if_neg h1]
      exact (Base.mean_le_one _ fun a => Base.mean_le_one _ fun z => by unfold lost; split_ifs <;> simp).trans le_self_add
  · rw [Base.mean_add, Base.mean_add, Base.mean_const, show (3 : ℝ≥0∞) = 1 + (1 + 1) by norm_num, add_mul, add_mul, one_mul]
    exact add_le_add v_tail (add_le_add (unit_tail 0) le_rfl)

theorem two_rpow_le {e : ℝ} (he : 100 ≤ e) : (2 : ℝ) ^ (-e) ≤ 1 / 2 ^ 100 := by
  calc (2 : ℝ) ^ (-e) ≤ 2 ^ (-((100 : ℕ) : ℝ)) := rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
    _ = _ := by rw [rpow_neg two_pos.le, rpow_natCast, one_div]
theorem under_small : Under (.ofReal (exp (1 / 2 ^ 94))) (Dist.small.pmf false) (Dist.small.pmf true) :=
  (Dist.ratio_of_near rfl Dist.near_small).mono <| by
    have := two_rpow_le (e := 100.48) (by norm_num)
    linarith [add_one_le_exp (1 / 2 ^ 94 : ℝ), show (1 / 2 ^ 100 : ℝ) ≤ 1 / 2 ^ 94 by norm_num]
theorem under_wide : Under (.ofReal (exp (1 / 2 ^ 94))) ((Dist.wide 16 9062201101803).pmf false)
    ((Dist.wide 16 9062201101803).pmf true) :=
  (Dist.ratio_of_near rfl (Dist.near_wide (by norm_num) (by decide +kernel))).mono <| by
    have h (e : ℝ) (he : 100 ≤ e) : 1 + (2 : ℝ) ^ (-e) ≤ exp (1 / 2 ^ 100) := by
      linarith [add_one_le_exp (1 / 2 ^ 100 : ℝ), two_rpow_le he]
    rw [show (Sampler.weights 16 9062201101803).length = 17 from rfl]
    calc _ ≤ exp (1 / 2 ^ 100) ^ 17 * exp (1 / 2 ^ 100) ^ (17 - 1) := by
          gcongr <;> exact h _ (by norm_num)
      _ ≤ _ := by rw [← pow_add, ← exp_nat_mul]; exact exp_le_exp.2 (by norm_num)
theorem long_false (s : Crs G) : long false s ≤ 2 * long true s := by
  rw [long_eq, long_eq]
  refine (Base.mean_mono _ fun x _ => (Under.pi fun _ => under_wide).mean _).trans ?_
  rw [Base.mean_mul]
  refine (mul_le_mul_right ((Under.pi fun _ => under_small).mean _) _).trans ?_
  rw [← mul_assoc, ← pow_add, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul, Nat.cast_add, card_grid, card_grid,
    ← ENNReal.ofReal_ofNat 2]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  exact (exp_le_exp.2 (by linarith [log_two_gt_d9])).trans_eq (exp_log two_pos)
theorem pow2_double : 2 * pow2 (-140) ≤ pow2 (-138) := by
  rw [pow2, pow2, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show (-138 : ℝ) = 2 + -140 by norm_num, rpow_add two_pos]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem tails : Tails := fun G => by
  have h : mean (lawH 0 (crs (G := G))) (fun s => 2 * long true s) ≤ 3 * pow2 (-138) := by
    rw [Base.mean_mul]
    refine (mul_le_mul_right long_true _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right pow2_double _
  refine ⟨fun exact => (Base.mean_mono _ fun s _ => ?_).trans h, fun c => ?_⟩
  · cases exact
    · exact long_false s
    · exact le_mul_of_one_le_left' one_le_two
  · rw [spill, lawD_elems, Base.mean_map]
    exact spill_tail c
end Moulin.Engine.Tail
