import Common.Tools.LatticeImage
import Common.Tools.Prog
import Graupel.LockHides.Proof.Each
import Graupel.Proof.RowsOne
import Graupel.Statement.Reductions.Rows
/-! # Graupel: the seed values as a part that the reduction draws and an error of width 3.2 -/
noncomputable section
namespace Graupel.Seed
open Classical Finset Function Common Common.Lattice Matrix Real
open Graupel.Proof.Rows (times_TP parts_swap each_le)
open Graupel.Lock (each_bind each_pmf_map)
open scoped ENNReal
variable {α β γ : Type} {k : ℝ≥0∞}

theorem each_zip {n : ℕ} (P : PMF α) (U : PMF β) (f : α → β → γ) :
    (each n fun _ => P.bind fun a => U.map (f a)) =
      (each n fun _ => P).bind fun x => (each n fun _ => U).map fun y i => f (x i) (y i) :=
  (each_bind _ fun _ a => U.map (f a)).trans (congrArg _ (funext fun x => each_pmf_map _ fun i => f (x i)))
theorem ratio_map {p p' : PMF α} (h : RatioLe k p p') (f : α → β) : RatioLe k (p.map f) (p'.map f) := fun y => by
  rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  split_ifs
  exacts [h a, zero_le]

/-! ## One place -/
def tpInt : Matrix (Fin 4) (Fin 4) ℤ := fun a i => zeta5Mul tp (Pi.single i 1) a
theorem tpInt_eq : tpInt = !![9, -25, 25, 0; 0, -16, 25, -25; 25, 0, 9, -25; 25, -25, 0, -16] := by decide
theorem tpInt_mulVec (e : Zeta5) : tpInt *ᵥ e = zeta5Mul tp e := by
  rw [tpInt_eq, show zeta5Mul tp e = _ from times_TP e]
  funext a; fin_cases a <;> simp [mulVec, dotProduct, Fin.sum_univ_four] <;> ring
/-- The product by tp stretches by at most 284.3 / 4.53, and so does its transpose. -/
theorem tp_norm (y : Fin 4 → ℝ) :
    (4.53 : ℝ) ^ 2 * ((real tpInt)ᵀ *ᵥ y ⬝ᵥ (real tpInt)ᵀ *ᵥ y) ≤ (284.3 : ℝ) ^ 2 * (y ⬝ᵥ y) := by
  simp only [tpInt_eq, real, mulVec, dotProduct, Fin.sum_univ_four, transpose_apply, map_apply, of_apply, cons_val',
    Matrix.cons_val, cons_val_fin_one, eq_intCast]
  push_cast
  generalize y 0 = a, y 1 = b, y 2 = c, y 3 = d
  nlinarith [sq_nonneg (a + c), sq_nonneg (b + d), sq_nonneg (a - c), sq_nonneg (b - d), sq_nonneg (1632 * (b + d) - 1875 * (a + c)),
    sq_nonneg (a - c - (b - d)), sq_nonneg (a - c + (b - d))]
/-- The factor of one place. -/
def placeLoss : ℝ := loss fun _ : Fin 4 => 2.2649
def placeSum : PMF Zeta5 := (gaussMat restCovariance⁻¹ 0).bind fun v => (each 4 fun _ => gauss 3.2).map fun e => v + zeta5Mul tp e
theorem place_ratio : RatioLe (.ofReal placeLoss) (each 4 fun _ => gauss 284.3) placeSum ∧
    RatioLe (.ofReal placeLoss) placeSum (each 4 fun _ => gauss 284.3) := by
  have h := image_split (N := tpInt) (σ := 284.3) (h := 3.2) (d := 4.53) (w := 2.2649) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) tp_norm (by norm_num) (by norm_num) 0
  have g (s : ℝ) (hs : 1 ≤ s) : gaussMat (diagP fun _ : Fin 4 => s) 0 = each 4 fun _ => gauss s :=
    gaussMat_diagP (fun _ => hs) fun z => each_apply ..
  simp only [g 284.3 (by norm_num), g 3.2 (by norm_num), plusImage, tpInt_mulVec] at h
  exact h

/-! ## All places -/
/-- The dealer's seed values, the errors of width 3.2, and the sums v + tp e. -/
abbrev dealt : PMF (Fin 3 → Parts) := each 3 fun _ => partsOf (gauss 284.3)
abbrev narrow : PMF (Fin 3 → Parts) := each 3 fun _ => partsOf (gauss 3.2)
def joined (v e : Fin 3 → Parts) : Fin 3 → Parts := fun b => v b + partsMul tp (e b)
def summed : PMF (Fin 3 → Parts) := seedRest.bind fun v => narrow.map (joined v)
theorem parts_eq (p : PMF ℤ) : partsOf p = (each 15360 fun _ => each 4 fun _ => p).map fun v a place => v place a := by
  rw [← parts_swap, PMF.map_comp]; exact (PMF.map_id _).symm
theorem summed_eq : summed = each 3 fun _ => (each 15360 fun _ => placeSum).map fun v a place => v place a := by
  refine Eq.trans (each_zip _ _ fun v e : Parts => v + partsMul tp e).symm (congrArg _ (funext fun _ => ?_))
  rw [placeSum, each_zip, parts_eq, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun v => ?_)
  rw [Function.comp_apply, PMF.map_comp, PMF.map_comp]; rfl
theorem loss_le : (placeLoss ^ 15360) ^ 3 ≤ 1 + 1 / 2 ^ 126 := by
  have d : Gauss.delta 2.2649 ≤ 2 ^ (-(145 : ℝ)) := by
    have := Gauss.pi_sq_gt
    have := log_two_lt_d9
    apply Gauss.delta_le_rpow (by norm_num) <;> nlinarith
  rw [rpow_neg zero_le_two, show (145 : ℝ) = (145 : ℕ) by norm_num, rpow_natCast] at d
  have d0 := Gauss.delta_nonneg 2.2649
  rw [placeLoss, loss, prod_const, card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]
  generalize Gauss.delta 2.2649 = x at d d0
  have one : (1 + x) / (1 - x) ≤ exp (2.001 * x) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [div_le_iff₀ (by linarith)]; nlinarith
  refine (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) one _).trans ?_
  rw [← exp_nat_mul]
  have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := (4 * (15360 * 3) : ℕ) * (2.001 * x))
    (by push_cast; rw [abs_of_nonneg (by positivity)]; linarith))).2
  push_cast at this ⊢
  nlinarith
theorem ratio_rows {m n : ℕ} {c : ℝ≥0∞} {p p' : PMF α} (le : (c ^ n) ^ m ≤ k) (h : RatioLe c p p') (f : (Fin n → α) → β) :
    RatioLe k (each m fun _ => (each n fun _ => p).map f) (each m fun _ => (each n fun _ => p').map f) :=
  fun w => (each_le (ratio_map (each_le h) f) w).trans (mul_le_mul_left le _)
/-- Either way, the ratio of masses is at most 1 + 2 ^ (-126). -/
theorem ratio : RatioLe (.ofReal (1 + 1 / 2 ^ 126)) dealt summed ∧ RatioLe (.ofReal (1 + 1 / 2 ^ 126)) summed dealt := by
  have pos : 0 ≤ placeLoss := (loss_pos fun _ => by norm_num).le
  have le : (ENNReal.ofReal placeLoss ^ 15360) ^ 3 ≤ .ofReal (1 + 1 / 2 ^ 126) := by
    rw [← ENNReal.ofReal_pow pos, ← ENNReal.ofReal_pow (pow_nonneg pos _)]
    exact ENNReal.ofReal_le_ofReal loss_le
  rw [summed_eq, dealt, parts_eq]
  exact ⟨ratio_rows le place_ratio.1 _, ratio_rows le place_ratio.2 _⟩
end Graupel.Seed
