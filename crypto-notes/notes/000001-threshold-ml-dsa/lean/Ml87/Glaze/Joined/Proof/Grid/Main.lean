import Ml87.Glaze.Centred.JointTest.Main
import Ml87.Glaze.Joined.Proof.Grid.Table
/-! # The ends: the theorems -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Gauss Common.Subgaussian Common.KeyOnly JointTest Classical Function
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} (U : PieceSet ρ)

theorem shown_full (row : ρ ∈ keys) (e : ρ.T = ρ.N) :
    shownDeal U = (do let o ← (shownDeal U).map (·.1); pure (o, (← gauss₂ ρ.width.1 ρ.width.2) + o.secret)) := by
  obtain ⟨a, a₀, gs, fx, wd⟩ := (keys_sizes _ row).2.2 e
  have w : wide ρ ρ.piece = gauss₂ ρ.width.1 ρ.width.2 := by
    simp only [wide, Row.piece, Row.variance, a, fx, one_mul, Bool.false_eq_true, if_false, Rat.cast_pow]
    rw [Real.sqrt_sq (Rat.cast_nonneg.2 wd.1), Real.sqrt_sq (Rat.cast_nonneg.2 wd.2)]
  have z (G) : ρ.noise G = none := by simp [Row.noise, a₀, gs]
  have shown : shownDeal U = (indep fun _ : PieceSet ρ => gauss₂ ρ.width.1 ρ.width.2).map fun s =>
      (⟨update s U 0, 0⟩, s U + (Deal.mk (update s U 0) 0).secret) := by
    simp only [shownDeal, seen, keyed, deal, z, w, Option.elim_none, PMF.map_comp]
    rw [show (indep fun _ : Finset (Party ρ) => (pure 0 : PMF Pair)) = PMF.pure 0 from indep_pure 0]
    change PMF.map _ (PMF.bind _ fun s => PMF.bind _ fun e => PMF.pure _) = _
    simp only [PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    exact congrArg _ (funext fun s => congrArg PMF.pure (Prod.ext rfl (Deal.secret_split _ U)))
  rw [shown, PMF.map_comp]
  conv_lhs => rw [indep_update _ U]
  change _ = PMF.bind _ fun o => PMF.bind _ fun x => PMF.pure _
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, update_idem, update_self]
  rfl

/-- The open values and the key that the map gives on a real instance. -/
def mappedDeal : PMF (Deal ρ × Pair) :=
  (onGrid ((onGridAt ρ).1, (onGridAt ρ).2)).bind fun x => (toOpen U x.1).map fun o => (o.1, x.2 + o.2)
theorem mappedDeal_eq (h₁ : 0 ≤ (onGridAt ρ).1) (h₂ : 0 ≤ (onGridAt ρ).2) : mappedDeal U =
    (((each _ fun _ => Grid.mapped (ρ.piece ρ.width.1) (noises U ρ.width.1) (ρ.width.1 ^ 2 / ρ.budget ρ.width.1)
        (ρ.width.1 ^ 2 / ρ.budget ρ.width.1 - (onGridAt ρ).1 ^ 2)).bind fun a =>
      (each _ fun _ => Grid.mapped (ρ.piece ρ.width.2) (noises U ρ.width.2) (ρ.width.2 ^ 2 / ρ.budget ρ.width.2)
        (ρ.width.2 ^ 2 / ρ.budget ρ.width.2 - (onGridAt ρ).2 ^ 2)).map (a, ·)).map pack).bind (assemble U) := by
  have one {m : ℕ} {x : ℚ} {σ : ℝ} (hσ : 0 ≤ σ) :
      each m (fun _ => Grid.mapped (ρ.piece x) (noises U x) (x ^ 2 / ρ.budget x) (x ^ 2 / ρ.budget x - σ ^ 2)) =
      (each m fun _ => gauss (64 * σ)).bind fun e => (each m fun c => kept U x σ (e c % 64)).map
        fun a c => ((a c).1, e c / 64 + (a c).2) := by
    have r : √(4096 : ℝ) = 64 := by rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have k (r) : Grid.kept (ρ.piece x) (noises U x) (x ^ 2 / ρ.budget x) (x ^ 2 / ρ.budget x - σ ^ 2) r = kept U x σ r := by
      rw [Grid.kept, ← trial_eq U]; rfl
    simp only [← pi_eq_each, Grid.mapped, k, sub_sub_cancel, root _ hσ, r, pi_bind, pi_map]
  have t (r : Pair) : toOpen U r = (each _ fun i => kept U ρ.width.1 (onGridAt ρ).1 (r.1 i)).bind fun a =>
    (each _ fun i => kept U ρ.width.2 (onGridAt ρ).2 (r.2 i)).bind fun b => assemble U (pack (a, b)) := rfl
  have g (a b : ℝ) : gauss₂ a b = (each _ fun _ => gauss a).bind fun x => (each _ fun _ => gauss b).map (x, ·) := rfl
  rw [one (x := ρ.width.1) (by exact_mod_cast h₁), one (x := ρ.width.2) (by exact_mod_cast h₂)]
  simp only [mappedDeal, onGrid, t, g, PMF.bind_bind, PMF.bind_map, PMF.map_bind, comp_def]
  refine congrArg _ (funext fun e₁ => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun a => congrArg _ (funext fun e₂ => congrArg _ (funext fun b => ?_)))
  simp only [assemble, PMF.map_comp, comp_def, ← add_assoc]
  rfl

theorem renyi_deal {b r₁ r₂ : ℚ} (row : ρ ∈ keys) (small : ρ.N ≤ 25) (f₁ : Sharp ρ ρ.width.1 (onGridAt ρ).1 b r₁) (f₂ : Sharp ρ ρ.width.2 (onGridAt ρ).2 b r₂) (o : (1 : ℝ) < b + 1) :
    renyi (b + 1) (shownDeal U) (mappedDeal U) ≤ .ofReal (Real.exp (1792 * r₁ + 2048 * r₂)) := by
  have all {α : Type} {p p' : PMF α} {r : ℝ} (m : ℕ) (h : renyi (b + 1) p p' ≤ .ofReal (Real.exp r)) :
      renyi (b + 1) (each m fun _ => p) (each m fun _ => p') ≤ .ofReal (Real.exp (m * r)) := (renyi_each o ..).trans (by
    rw [Fin.prod_const, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]; exact pow_le_pow_left' h m)
  have shown := seen_deal U
  simp only [wide] at shown
  rw [Game.columns] at shown
  rw [mappedDeal_eq U f₁.2.1 f₂.2.1, shownDeal, keyed, PMF.map_comp]
  refine shown ▸ (renyi_bind_left o ..).trans ((renyi_map o ..).trans ((renyi_bind_le_mul o _ _ fun _ _ =>
    (renyi_map o ..).trans (all _ (f₂.holds U row (by simp) small).2)).trans ((mul_le_mul_left (all _ (f₁.holds U row (by simp) small).2) _).trans ?_)))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq (by push_cast; ring)))
theorem keyOnly_le {a d : ℝ} (o : 1 < a) (R : renyi a (shownDeal U) (mappedDeal U) ≤ .ofReal (Real.exp (d * (a - 1)))) (B : Deal ρ → Public → P (Bytes × Sig)) :
    keyOnly (shownDeal U) B ≤ (Real.exp d * keyOnly (mappedDeal U) B) ^ (1 - a⁻¹) := by
  have key (δ : PMF (Deal ρ × Pair)) : keyOnly δ B = (mean δ fun d => mean (Common.unif (Rho × Mat)) fun a =>
    law (accepting B d.1 a (image a.2 d.2)) (fun _ => none) True).toReal := by rw [mean_comm]; rfl
  have one (d : Deal ρ × Pair) := mean_le_one (Common.unif (Rho × Mat)) fun a => (law (accepting B d.1 a (image a.2 d.2)) fun _ => none).coe_le_one True
  have a0 : 0 < a := by linarith
  have i1 : 0 ≤ 1 - a⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ o.le)
  have h := (mean_le_renyi o (ne_top_of_le_ne_top ENNReal.ofReal_ne_top R) one).trans (mul_le_mul_left (ENNReal.rpow_le_rpow R (by positivity)) _)
  rw [key, key, Real.mul_rpow (Real.exp_pos _).le ENNReal.toReal_nonneg, ← Real.exp_mul]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg i1 (mean_ne_top _ one))) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc, sub_mul, mul_inv_cancel₀ a0.ne', one_mul]
theorem keyOnly_step (row : ρ ∈ keys) (lt : ρ.T < ρ.N) (B : Deal ρ → Public → P (Bytes × Sig)) : keyOnly (shownDeal U) B ≤ gridStep ρ (keyOnly (mappedDeal U) B) := by
  obtain ⟨small, f⟩ := keys_sharp ρ row lt
  rw [gridStep]
  split_ifs at f ⊢ with n
  · have := renyi_deal U row small (by rw [onGridAt, if_pos n]; exact f.1) (by rw [onGridAt, if_pos n]; exact f.2) (by norm_num)
    rw [inv_pow]
    refine keyOnly_le U (by norm_num) (le_of_eq_of_le (by norm_num) (this.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by norm_num))))) B
  · have := renyi_deal U row small (by rw [onGridAt, if_neg n]; exact f.1) (by rw [onGridAt, if_neg n]; exact f.2) (by norm_num)
    have b : (0.00552 : ℝ) ≤ 2 ^ (-7.5 : ℝ) := le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (by
      rw [← Real.rpow_natCast (2 ^ (-7.5 : ℝ)), ← Real.rpow_mul zero_le_two, show (-7.5 * (2 : ℕ) : ℝ) = -(15 : ℕ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]
      norm_num)
    rw [inv_pow]
    refine keyOnly_le U (by norm_num) (le_of_eq_of_le (by norm_num) (this.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by push_cast; linarith))))) B
theorem gridStep_mono (ρ : Row) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : gridStep ρ x ≤ gridStep ρ y := by
  unfold gridStep; split_ifs <;> exact Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)

theorem ends : Ends := fun ρ row U B => by
  obtain ⟨split, shift⟩ := JointTest.ends _ B
  rw [hardness]
  split_ifs with e
  · refine (split _).trans_eq ?_
    dsimp only
    rw [← shift _ _ Deal.secret, ← shown_full U row e]
  · refine (keyOnly_step U row ((keys_sizes ρ row).2.1.lt_of_ne e) B).trans (gridStep_mono _ (keyOnly_nonneg ..) ((split _).trans_eq ?_))
    refine congrArg₂ (· + ·) (decides_shift ..) (congrArg (fun known => World.rom.stmsis87 (solving known B)) ?_)
    rw [mappedDeal, PMF.map_bind]; simp only [PMF.map_comp]; rfl
theorem budget : Budget := keys_budget
theorem keeps_trials : Keeps := fun ρ row lt U r => by
  obtain ⟨small, f⟩ := keys_sharp ρ row lt
  rw [trial_eq U, trial_eq U, onGridAt]
  split_ifs at f ⊢ <;> exact ⟨Grid.Narrow.keeps_one (f.1.facts U row (by simp) small) (f.1.holds U row (by simp) small).1 r,
    Grid.Narrow.keeps_one (f.2.facts U row (by simp) small) (f.2.holds U row (by simp) small).1 r⟩
theorem gridCost : GridCost := fun ρ x hx => by
  by_cases n : Narrow ρ
  swap
  · simpa only [gridStep, Game.gridStep, if_neg n] using gridStep_cost ρ x hx
  refine (gridStep_mono ρ hx (le_max_right (2⁻¹ ^ 192) x)).trans ?_
  have lo := le_max_left (2⁻¹ ^ 192 : ℝ) x
  generalize max (2⁻¹ ^ 192 : ℝ) x = m at lo
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) lo
  have l := Real.log_le_log (by positivity) lo
  rw [Real.log_pow, Real.log_inv] at l
  rw [gridStep, if_pos n, if_pos n, Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos two_pos 0.5, Real.log_mul (Real.exp_pos _).ne' m0.ne', Real.log_exp,
    ← Real.exp_log m0, ← Real.exp_add, Real.log_exp]
  refine Real.exp_le_exp.2 ?_
  push_cast at l
  nlinarith [Real.log_two_gt_d9]

end Glaze.Game.Joined
