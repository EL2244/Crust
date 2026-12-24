import MirroredPick.Proof.Residue
/-! # Openings of steps and of exp kits, and a control -/
noncomputable section
namespace MirroredPick.Witness
open Classical Finset Common
open scoped ENNReal

theorem interval_spread {w : ℕ} (hw : w < P) (c z : ZMod P) :
    mean (interval 0 w) (fun a => ind ((a : ZMod P) + c = z)) ≤ ((w + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := mean_unif_set {i : Fin (w + 1) | ((i.val : ℕ) : ZMod P) + c = z} 1 (Set.encard_le_one_iff.2 fun a b ha hb => by
    have e := congrArg ZMod.val (add_right_cancel (ha.trans hb.symm))
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at e
    exact Fin.ext e)
  rw [Fintype.card_fin, Nat.cast_one, one_div] at h
  rw [interval, mean_map']
  simpa only [zero_add, Int.cast_natCast, Set.mem_ofPred_eq] using h

/-- The opening of a step: `a` is uniform below `2^34`. -/
def step (D : ZMod P) : Opening ((↑) : ℤ → ZMod P) (2 ^ 34) where
  value := D
  law := interval 0 (2 ^ 34 - 1)
  spread z := by
    have := interval_spread (w := 2 ^ 34 - 1) (by decide +kernel) 0 z
    rw [← mean_ind_eq, mean_map]
    simp only [add_zero] at this
    exact this

/-- The opening of an exp kit: five further values, each uniform below `(P - 1)/2^9`. -/
def weight (D : ZMod P) : Opening (fun a : Fin 5 → ℤ => ((∑ i, a i : ℤ) : ZMod P)) ((P - 1) / 2 ^ 9) where
  value := D
  law := each 5 fun _ => interval 0 ((P - 1) / 2 ^ 9 - 1)
  spread z := by
    rw [← mean_ind_eq, mean_map, each]
    simp only [mean_bind', mean_pure', Fin.sum_cons, Int.cast_add]
    rw [mean_comm]
    exact mean_le _ fun v _ => interval_spread (w := (P - 1) / 2 ^ 9 - 1) (by decide +kernel) _ z

theorem new_fst {B : Type} (val : B → ZMod P) (D : ZMod P) (μ : PMF B) (v : ZMod P) :
    (new val D μ).map Prod.fst v = (P : ℝ≥0∞)⁻¹ := by
  rw [← mean_ind_eq, mean_map, new_eq, mean_bind]
  simp only [mean_map, mean_const]
  rw [mean_ind_eq, unif_apply, ZMod.card]

/-- Both kinds of masks give requests at `A ≥ 2^34`, and on a step the two games differ. -/
theorem openings_met (D : ZMod P) : 2 ^ 34 ≤ (P - 1) / 2 ^ 9 ∧ (step D).value = D ∧ (weight D).value = D ∧
    old (↑) D (step D).law ≠ new (↑) D (step D).law := by
  refine ⟨by decide +kernel, rfl, rfl, fun h => ?_⟩
  have e := congrArg (fun p => (p.map Prod.fst (D + 2 ^ 34 - 1)).toReal) h
  have none : (step D).law.map (↑) (D + 2 ^ 34 - 1 - D + 1 : ZMod P) = 0 := by
    rw [← mean_ind_eq, mean_map, show (step D).law = interval 0 (2 ^ 34 - 1) from rfl, interval, mean_map', mean_ind_eq_zero]
    intro i _ hi
    have e : ((i.val : ℕ) : ZMod P) = (2 ^ 34 : ℕ) := by push_cast at hi ⊢; linear_combination hi
    have lt : 2 ^ 34 < P := by decide +kernel
    have := congrArg ZMod.val e
    have i2 := i.2
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt lt] at this
    omega
  simp only [old_fst, new_fst] at e
  rw [ENNReal.toReal_mul, passes_toReal, none, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.toReal_zero, sub_zero, mul_one, inv_inj, Nat.cast_inj] at e
  exact absurd e (by decide +kernel)

/-- A request with no further value. -/
def bare : Opening (fun _ : Unit => (0 : ZMod P)) 1 := ⟨0, pure (), fun _ => by rw [Nat.cast_one, inv_one]; exact PMF.coe_le_one _ _⟩

/-- The game that asks for `n` openings of zero and returns whether none is the residue `P - 1`. -/
def avoid : ℕ → Prog (Opening (fun _ : Unit => (0 : ZMod P)) 1) (fun _ => ZMod P × Unit) Prop
  | 0 => .ret True
  | n + 1 => .ask bare fun r => if r.1 = -1 then .ret False else avoid n

theorem avoid_calls : ∀ n, (avoid n).Calls (fun _ => true) n
  | 0 => trivial
  | n + 1 => ⟨Nat.le_add_left 1 n, fun r => by
    dsimp only
    split_ifs
    · trivial
    · exact avoid_calls n⟩

theorem avoid_chance (answer : ZMod P → PMF Unit → PMF (ZMod P × Unit)) (n : ℕ) :
    (play _ answer (avoid n)).toOuterMeasure {p | p} = (1 - (answer 0 (pure ())).map Prod.fst (-1)) ^ n := by
  have q : mean (answer 0 (pure ())) (fun r => ind (¬ r.1 = -1)) = 1 - (answer 0 (pure ())).map Prod.fst (-1) := by
    rw [← mean_ind_eq, mean_map]
    exact ENNReal.eq_sub_of_add_eq (mean_ind_ne_top _ _) ((add_comm _ _).trans (mean_ind_add_not _ _))
  rw [← mean_ind, play, mean_map, ← q]
  induction n with
  | zero => rw [avoid, lawWith_ret, mean_pure, ind_pos trivial, pow_zero]
  | succ n ih =>
    rw [avoid, lawWith_ask, mean_bind, mean_map, pow_succ', ← mean_mul_const]
    refine mean_congr _ fun r _ => ?_
    by_cases h : r.1 = -1
    · rw [if_pos h, lawWith_ret, mean_pure, ind_neg not_false, ind_neg (not_not.2 h), zero_mul]
    · rw [if_neg h, ind_pos h, one_mul]; exact ih

/-- Control: with no further value (`A = 1`) the bound fails, since the old game never shows the residue `P - 1`. -/
theorem spread_needed : ¬ Hop 1 := fun h => by
  have b := h _ _ _ (avoid (2 ^ 74)) (avoid_calls _) {p | p}
  have N0 : (0 : ℝ) < P := by rw [P_real]; norm_num
  have z : passes (fun _ : Unit => (0 : ZMod P)) 0 (pure ()) (-1) = 0 := by simp [passes]
  have small : (1 - (P : ℝ≥0∞)⁻¹) ^ (2 ^ 74) ≤ .ofReal (Real.exp (-4)) := by
    have big : (4 : ℝ) ≤ (2 ^ 74 : ℕ) * (P : ℝ)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ N0, P_real]; norm_num
    generalize 2 ^ 74 = n at big ⊢
    have nn : 0 ≤ 1 - (P : ℝ)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (by rw [P_real]; norm_num))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos N0, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (inv_nonneg.2 N0.le), ← ENNReal.ofReal_pow nn]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ nn (Real.one_sub_le_exp_neg _) n).trans ?_)
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  rw [avoid_chance, avoid_chance, old_fst, new_fst, z, mul_zero, tsub_zero, one_pow] at b
  have c := b.trans (mul_le_mul_right (ENNReal.rpow_le_rpow small (by norm_num)) _)
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_add,
    ENNReal.one_le_ofReal, Real.one_le_exp_iff] at c
  norm_num at c

end MirroredPick.Witness
