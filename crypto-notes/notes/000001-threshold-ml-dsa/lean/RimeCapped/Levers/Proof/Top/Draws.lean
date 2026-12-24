import RimeCapped.Levers.Statement.Bound
import RimeCapped.Levers.Proof.Top.Exact
import RimeCapped.Levers.Proof.Top.Even
import RimeCapped.Levers.Proof.BasicsGrid
import RimeCapped.Proof.Top.Draws
/-! # The guard on the matrix and the table, and the step to exact draws -/
noncomputable section
namespace RimeCapped.Levers.Outer
open Classical Finset Function Real Common Levers.Row RimeCapped.Outer
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {D : Draws ρ} {β : Type}

variable (D) (Λ : Laws ρ) (w : Win) (B : Core.Caller ρ)
/-- The chance of the core on a given matrix and table. -/
def onTable (a : Rho × Mat) (T : Bytes → Option Out) : ℝ≥0∞ :=
  mean Λ.piece fun x => mean D.samples fun s => ind (ρ.check x s) * law (Core.run Λ w a x (B (a, s))) T True
theorem onTable_le_one (a T) : onTable D Λ w B a T ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => mul_le_one' (ind_le_one _) (law_le_one ..)
theorem chance_eq : Core.chance D Λ w B =
    (mean (unif (Rho × Mat)) fun a => mean (unif (Seed → Out)) fun g => onTable D Λ w B a (preload g)).toReal := by
  unfold Core.chance Pr onTable
  rw [law_draw_true]
  refine congrArg _ (congrArg _ (funext fun a => (law_preload _).trans (congrArg _ (funext fun g => ?_))))
  simp only [law_draw_true, law_and]

/-- The chance with exact draws, on good matrices and even tables. -/
def guarded (κ : Choice) : ℝ≥0∞ := mean (unif (Rho × Mat)) fun a => mean (unif (Seed → Out)) fun g =>
  ind (Good ρ κ a.2 ∧ Even ρ g) * onTable D D.exact w B a (preload g)
variable {D}

theorem onTable_exact (hm : ρ.m ≤ 256) (hk : (ρ.k : ℕ) ≤ 2 ^ 12) (hD : D.Near κ) {a : Rho × Mat} (ha : Good ρ κ a.2) (T) :
    onTable D D.laws w B a T ≤ .ofReal (exp (drawLoss κ ρ)) * onTable D D.exact w B a T ^ (1 - 1 / 2 ^ 14 : ℝ) := by
  have h1 : (1 : ℝ) < 2 ^ 14 := by norm_num
  let L (Λ : Laws ρ) : PMF Prop := Λ.piece.bind fun x => D.samples.bind fun s =>
    (lawWith (ro fun _ => unif Out) (Core.run Λ w a x (B (a, s))) T).map fun r => ρ.check x s ∧ r.1
  have e (Λ : Laws ρ) : onTable D Λ w B a T = mean (L Λ) ind := by
    simp only [onTable, L, mean_bind, mean_map, law_true, ind_and, mean_mul]
  obtain ⟨y, hy⟩ := (D.laws.nonce a.2).support_nonempty
  obtain ⟨I⟩ := places_nonempty hm
  have p0 := hD.piece.1; have n0 := (hD.nonce _ ha).1; have f0 := (hD.finer _ ha y hy I).1
  have one {l : ℝ} (h : 0 ≤ l) : 1 ≤ ENNReal.ofReal (exp ((2 ^ 14 - 1) * l)) :=
    ENNReal.one_le_ofReal.2 (one_le_exp (by positivity))
  have rank : renyi (2 ^ 14) D.laws.rank D.exact.rank ≤ .ofReal (exp ((2 ^ 14 - 1) * (1 / 2 ^ 500))) :=
    ((residue_le hk).renyi_le h1).trans_eq (by rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, mul_comm])
  have hR : renyi (2 ^ 14) (L D.laws) (L D.exact) ≤ .ofReal (exp ((2 ^ 14 - 1) * drawLoss κ ρ)) := by
    refine (renyi_bind_le_mul h1 _ _ fun x _ => renyi_bind_right h1 _ fun s _ => (renyi_map h1 ..).trans
      (run_renyi x h1 (one n0) (one f0) (one (by positivity)) (hD.nonce _ ha).2 (fun y hy I => (hD.finer _ ha y hy I).2) rank rfl w _ T)).trans ?_
    refine (mul_le_mul_left hD.piece.2 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
      ← exp_nat_mul, ← exp_add, drawLoss]
    congr 2; ring
  rw [e, e, one_div]
  refine (mean_le_renyi h1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR) ind_le_one).trans (mul_le_mul_left ?_ _)
  refine (ENNReal.rpow_le_rpow hR (by positivity)).trans ?_
  rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]
  have : 0 ≤ drawLoss κ ρ := by unfold drawLoss; positivity
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by linarith))

theorem few_bad (hρ : Fit ρ κ) : mean (unif (Rho × Mat)) (fun a => ind ¬ Good ρ κ a.2) ≤ .ofReal κ.δ := by
  rw [mean_unif_prod]; exact mean_le _ fun _ _ => hρ.smoothing.2.2.2.2.2

/-- Games 4 and 6 of proofs/rime-capped.md. -/
theorem chance_le_guarded (hρ : Fit ρ κ) (hD : D.Near κ) :
    (mean (unif (Rho × Mat)) fun a => mean (unif (Seed → Out)) fun g => onTable D D.laws w B a (preload g)) ≤
      .ofReal κ.δ + .ofReal (1 / 2 ^ 249) + .ofReal (exp (drawLoss κ ρ)) * guarded D w B κ ^ (1 - 1 / 2 ^ 14 : ℝ) := by
  have h0 : (0 : ℝ) < 1 - 1 / 2 ^ 14 := by norm_num
  have h1 : (1 - 1 / 2 ^ 14 : ℝ) ≤ 1 := by norm_num
  calc _ ≤ mean (unif (Rho × Mat)) fun a => mean (unif (Seed → Out)) fun g => ind (¬ Good ρ κ a.2) + ind (¬ Even ρ g) +
        .ofReal (exp (drawLoss κ ρ)) * (ind (Good ρ κ a.2 ∧ Even ρ g) * onTable D D.exact w B a (preload g)) ^ (1 - 1 / 2 ^ 14 : ℝ) := by
        refine mean_mono _ fun a _ => mean_mono _ fun g _ => ?_
        by_cases ha : Good ρ κ a.2
        · by_cases hg : Even ρ g
          · rw [ind_pos (And.intro ha hg), one_mul]; exact (onTable_exact w B hρ.sizes.2.2.1 ((PNat.coe_le_coe ..).2 hρ.pick.1 |>.trans hρ.pick.2.1) hD ha _).trans le_add_self
          · rw [ind_pos hg]; exact (onTable_le_one ..).trans (le_add_self.trans le_self_add)
        · rw [ind_pos ha]; exact (onTable_le_one ..).trans (le_self_add.trans le_self_add)
    _ ≤ _ := by
        simp only [mean_add, mean_mul, mean_const]
        exact add_le_add (add_le_add (few_bad hρ) (few_uneven hρ.pick.2.2.2.2)) (mul_le_mul_right
          (mean_le_rpow _ h0 h1 fun a _ => mean_le_rpow _ h0 h1 fun g _ => le_rfl) _)
end RimeCapped.Levers.Outer
