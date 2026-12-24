import Ml87.Glaze.Game.Proof.Untested.TwiceFront
import Ml87.Glaze.Game.Proof.Untested.PoolHear
import Ml87.Glaze.Game.Proof.Untested.Copies
import Ml87.Glaze.Game.Proof.Figures.All
import Ml87.Glaze.Game.Proof.Figures.HaarExists
-- A copy of `Glaze.Game.Proof.Untested.StrictNearSums` at the constants of ML-DSA-87.
/-! # All rules: the masses of the window for one honest score -/
noncomputable section
namespace Glaze.Game.Untested.Proof.StrictNear
open Common hiding Vec
open Common.KeyOnly MeasureTheory Function Classical JointTest Glaze.Game.Run Glaze.Game.Prem Glaze.Game.Run.Passing Real
open Finset hiding image
open scoped ENNReal
variable {ρ : Row}

/-- The total of the cheaters is the negative of this number. -/
def owed (ρ : Row) : ℤ := (ρ.T' - 1) * ρ.half
/-- A test on the sum modulo the prime, with the integers that it stands for. One slack takes each value that passes into the window. -/
structure Gate (ρ : Row) where
  test : Score → Prop
  span : ℤ → Prop
  sound : ∀ v, span v → test v
  safe : ∀ v, span v → ρ.start - slack ≤ v ∧ v < ρ.start + Row.window
  reach : ∀ v, test v → ∃ s : ℤ, |s| ≤ slack ∧ ρ.InWindow (v + s)
  lift : ∀ v : ℤ, test v → ρ.start - 19 * slack ≤ v → v < ρ.start + Row.window + 19 * slack → span v
  alone : ρ.T' = ρ.T
/-- The window. -/
def full (r : ρ ∈ rows) (e : ρ.T' = ρ.T) : Gate ρ where
  test := ρ.InWindow
  span := Spans ρ
  sound _ := inWindow r
  safe v h := ⟨by have := h.1; unfold slack; omega, h.2⟩
  reach v h := ⟨0, by simp [slack], by simpa using h⟩
  lift v win a b := by
    have := Qty.Honest.window_mem; have := Qty.Honest.start_mem r
    rw [Row.InWindow, ZMod.val_intCast, Qty.Honest.prime_eq] at win
    unfold slack at a b
    rw [Spans]; omega
  alone := e
variable (G : Gate ρ)
/-- The coin is not in its last case, and the sum passes on the integers. -/
def Plain (v : ℤ × Bool) : Prop := v.2 = true ∧ G.span (v.1 - owed ρ)
/-- The test passes modulo the prime in another way. -/
def Odd (v : ℤ × Bool) : Prop := G.test (v.1 - owed ρ : ℤ) ∧ ¬ Plain G v
/-- The ideal mass of a pass. -/
def ideal : ℝ≥0∞ := ∑' v, top ρ 1 v * ind (G.span (v - owed ρ))

theorem sumMass_one (f : ℤ → ℝ≥0∞) : sumMass (fun _ : Fin 1 => f) = f := funext fun v => by
  rw [sumMass, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  simp
omit G in
theorem mean_total (G : ℤ × Bool → ℝ≥0∞) :
    mean (total ρ 1) G = ∑' n, freeMass ρ.B shells n * mean ρ.coin fun E => G (E.1 + n, E.2) := by
  have := shells_prob
  have e (n : ℤ) : (freeSum ρ shells 1).map (·.1) n = freeMass ρ.B shells n :=
    (freeSum_fst (ι := Fin 1) ρ shells n).trans (congrFun (sumMass_one _) n)
  simp only [← e, total, mean_bind', mean_pure']
  exact (mean_map (freeSum ρ shells 1) Prod.fst fun n : ℤ => mean ρ.coin fun E => G (E.1 + n, E.2)).symm
theorem figures (r : ρ ∈ rows) : mean (total ρ 1) (fun v => ind (Odd G v)) ≤ .ofReal (2⁻¹ ^ 212) ∧
    ideal G ≤ mean (total ρ 1) (fun v => ind (G.span (v.1 - owed ρ))) + .ofReal (0.23 / 2 ^ 72) := by
  obtain ⟨R, haar⟩ := Qty.haarExists
  obtain ⟨c, fit⟩ := exists_fit
  obtain ⟨t1, t2⟩ := (rowFacts r).t
  obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Party ρ))) (n := ρ.T' - 1) (by simp; omega)
  have ch := Qty.figured R haar ρ r
  have m : 1 ≤ ρ.m := by unfold Row.m; omega
  have few : ρ.fewest ≤ 1 := by rw [Row.fewest, G.alone]; omega
  have size : 1 + #C = ρ.T' := by omega
  have cast : (#C : ℤ) = ρ.T' - 1 := by omega
  let e (_ : Party ρ) : Option Entry := some OnePool.blank
  have tp (w : Twist R) : OnePool.blank.top ρ w c = 0 := by simp [Entry.top, OnePool.blank]
  have hi (ω : Party ρ → Twist R) : most C e ω c = -owed ρ + (ρ.T' - 1) * slack := by
    simp only [most, scoreAt, e, Option.elim_some, tp, mul_zero, sub_zero, max_self, sum_const, nsmul_eq_mul, cast, owed]; ring
  have lo (ω : Party ρ → Twist R) : least C e ω c = -owed ρ - (ρ.T' - 1) * slack := by
    simp only [least, scoreAt, e, Option.elim_some, tp, mul_zero, sub_zero, min_self, sum_const, nsmul_eq_mul, cast, owed]; ring
  have able (ω : Party ρ → Twist R) : Provable C e ω c := fun l _ => ⟨_, rfl, (OnePool.blank_proves ρ (ω l) c).1⟩
  have two : 2 ≤ ρ.T' := (Copies.rows_small ρ r).1
  have s : slack ≤ ((ρ.T' : ℤ) - 1) * slack ∧ ((ρ.T' : ℤ) - 1) * slack ≤ 19 * slack ∧ 0 ≤ slack := by
    have := G.alone ▸ (by decide +kernel : ∀ ρ ∈ rows, ρ.T ≤ 17) ρ r
    unfold slack; omega
  obtain ⟨j, hj⟩ : C.Nonempty := card_pos.1 (by omega)
  constructor
  · refine le_trans (le_mean _ fun ω _ => mean_ind_mono _ fun v _ ⟨win, no⟩ => ?_) (ch.tail C 1 e c few m size fit)
    obtain ⟨u, small, into⟩ := G.reach _ win
    refine ⟨⟨fun l => (-(ρ.half : Score) + if l = j then (u : Score) else 0, lowEnd (shell (ω l).shift (ω l).shift')),
      fun l _ => ⟨_, rfl, OnePool.blank_proves' ρ (ω l) c ?_⟩, ?_⟩, fun ⟨b, _, a₁, a₂⟩ => no ⟨b, ?_⟩⟩
    · dsimp only
      split_ifs
      exacts [⟨u, small, by ring⟩, ⟨0, by simpa using s.2.2, by simp⟩]
    · convert into using 1
      rw [sum_add_distrib, sum_ite_eq', if_pos hj, sum_const, nsmul_eq_mul, owed, ← cast]; push_cast; ring
    · rw [hi] at a₁; rw [lo] at a₂
      exact G.lift _ win (by omega) (by omega)
  · have l := ch.lack C 1 e c few m size fit
    simp only [weight, able, if_true, hi, lo, add_sub_cancel_left] at l
    rw [ENNReal.tsum_prod'] at l
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at l
    refine le_trans ?_ (add_le_add (mean_map (total ρ 1) Prod.fst fun v : ℤ => ind (G.span (v - owed ρ))).le l)
    rw [mean, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun v => ?_
    by_cases a : G.span (v - owed ρ)
    · rw [ind_pos a, mul_one, mul_one]
      have := G.safe _ a
      exact top_le 1 (by omega) (by omega)
    · rw [ind_neg a, mul_zero]; exact zero_le
/-- The ideal mass of a pass and the true mass of no pass sum to little more than one. -/
theorem ideal_add (r : ρ ∈ rows) : ideal G + mean (total ρ 1) (fun v => ind ¬ Plain G v) ≤ .ofReal (1 + 2⁻¹ ^ 73) := by
  obtain ⟨a, b⟩ := figures G r
  have c : mean (total ρ 1) (fun v => ind (G.span (v.1 - owed ρ))) ≤ mean (total ρ 1) (fun v => ind (Plain G v)) + .ofReal (2⁻¹ ^ 212) := by
    refine le_trans ?_ (add_le_add le_rfl a)
    rw [← mean_add]
    exact mean_mono _ fun v _ => (ind_mono fun w => (Classical.em _).imp id (⟨G.sound _ w, ·⟩)).trans (ind_or_le ..)
  refine (add_le_add (b.trans (add_le_add c le_rfl)) le_rfl).trans ?_
  rw [add_assoc (mean _ _), add_right_comm, mean_ind_add_not, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem plain_le : mean (total ρ 1) (fun v => ind (Plain G v)) ≤ .ofReal 1.0001 * ideal G := by
  simp only [Plain, ind_and]
  rw [mean_ind_snd _ true fun v => ind (G.span (v - owed ρ)), ideal, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun v => (mul_le_mul_left ?_ _).trans_eq (mul_assoc ..)
  rw [show total ρ 1 (v, true) = _ from total_apply (ι := Fin 1) ρ v true, coin_terms, top, show uncut ρ 1 = _ from uncut_eq (ι := Fin 1) ρ,
    sumMass_one, sumMass_one]
  exact (terms_subset (Set.subset_univ _) _ v).trans (terms_le (Qty.Honest.freeMass_shells_le ρ.B) v)
omit G in
theorem le_ideal (r : ρ ∈ rows) (e : ρ.T' = ρ.T) : .ofReal 0.0006 ≤ ideal (full r e) := by
  have := shells_prob
  have up := plain_le (full r e)
  set z := mean ρ.coin fun E => ind (TwiceRate.Zone ρ E.1)
  have low : z ≤ mean (total ρ 1) (fun v => ind (Plain (full r e) v)) + .ofReal (2⁻¹ ^ 212) + z * .ofReal 0.0136 := by
    refine le_trans ?_ (add_le_add (add_le_add le_rfl (figures (full r e) r).1) (mul_le_mul_right (TwiceRate.far_le r) z))
    rw [← mean_add, mean_total, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine (mean_const ((freeScore ρ shells).map (·.1)) z).ge.trans (ENNReal.tsum_le_tsum fun n => ?_)
    rw [freeScore_fst, mul_left_comm, ← mul_add, ← mean_mul_const, ← mean_add]
    refine mul_le_mul_right (mean_mono _ fun E _ => ?_) _
    by_cases zone : TwiceRate.Zone ρ E.1; swap
    · rw [ind_neg zone]; exact zero_le
    by_cases f : TwiceRate.Far n
    · rw [ind_pos zone, ind_pos f, mul_one]; exact le_add_self
    · exact le_add_right ((ind_mono fun _ => (Classical.em _).imp id (⟨zone n f, ·⟩)).trans (ind_or_le ..))
  have z0 : .ofReal 0.00074 ≤ z := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (TwiceRate.le_zone r)
    have a : exp (-5.52) ≤ exp (-(ρ.level / 1000)) := exp_le_exp.2 (by linarith [(level_mem r).2])
    have b : exp 5.52 ≤ 253 := by
      rw [show (5.52 : ℝ) = (6 : ℕ) + -0.48 by norm_num, exp_add]
      have := exp_nat_le 6
      have : exp (-0.48) * (1 + 0.48 + 0.48 ^ 2 / 2 + 0.48 ^ 3 / 6) ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le).trans_eq (by rw [← exp_add, neg_add_cancel, exp_zero] : exp (-0.48) * exp 0.48 = 1)
        simpa [sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.48 by norm_num) 4
      nlinarith [exp_pos (-0.48 : ℝ), exp_pos ((6 : ℕ) : ℝ)]
    have c : exp (-5.52) * exp 5.52 = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    nlinarith [exp_pos (-5.52 : ℝ)]
  by_cases t : ideal (full r e) = ⊤; · simp [t]
  replace low := low.trans (add_le_add (add_le_add up le_rfl) le_rfl)
  generalize ideal (full r e) = x at *
  lift x to NNReal using t
  generalize hz : z = y at *
  lift y to NNReal using hz ▸ mean_ind_ne_top _ _
  simp (disch := positivity) only [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, ENNReal.ofReal_le_ofReal_iff] at z0 low ⊢
  linarith [show (2⁻¹ : ℝ) ^ 212 ≤ 0.00001 by norm_num]

end Glaze.Game.Untested.Proof.StrictNear
