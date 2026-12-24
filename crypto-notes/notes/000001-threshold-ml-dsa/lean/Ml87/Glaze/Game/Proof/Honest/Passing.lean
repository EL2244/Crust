import Ml87.Glaze.Game.Proof.Honest.PassingSplit
import Ml87.Glaze.Game.Proof.Honest.PassingWindow
-- A copy of `Glaze.Game.Proof.Honest.Passing` at the constants of ML-DSA-87.
/-! # How often an attempt passes the window -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian MeasureTheory Function Classical JointTest Prem Real
open Finset hiding image pi
open scoped ENNReal
namespace Passing
variable {Γ : Setting} {r : ℝ} {S : Finset (Party Γ.ρ)} {k : Public} {d : Deal Γ.ρ} (g : Table Γ) (mu : Bytes)

/-- The share of the sums of cells for which steering finds a challenge. -/
def steers (t : ℕ) (k : Public) : ℝ≥0∞ := mean (Common.unif (Pad 11)) fun x => ind (pickAt g.H (Γ.rules t) k mu x ≠ none)
theorem pr_steers (t : ℕ) (k : Public) : (Env.fixed g).Pr (do pure ((← steered (Γ.rules t) (world Γ).hash k mu (← sample (Common.unif (Pad 11)))) ≠ none)) =
    (steers g mu t k).toReal := by
  rw [Env.Pr, Env.law_fixed, ← mean_ind_true]
  refine congrArg _ ((mean_bind ..).trans (congrArg _ (funext fun x => ?_)))
  exact (congrArg (mean · ind) ((reads_fixed g).bind (f := fun o => pure (o ≠ none))
    ((reads_fixed g).steered (H := g.H) (hash := (world Γ).hash) (fun _ => rfl) (Γ.rules t) k mu x) rfl)).trans (mean_pure ..)
theorem passMass_eq (size : #S = (Γ.row #S).T') (δ : ℤ) : passMass (Γ.row #S) (Γ.row #S).T' δ = mean (Γ.row #S).coin fun E =>
    ∑' v, sumMass (fun _ : S => freeMass (Γ.row #S).B shells) v * ind ((Γ.row #S).InWindow ((E.1 + δ : ℤ) + v)) := by
  have := shells_prob
  simp only [passMass, total, mean_bind', mean_pure', ← freeSum_fst, Fintype.card_coe, ← show #S = (Γ.Δ.size #S).T' from size]
  rw [mean_comm]
  refine congrArg _ (funext fun E => .trans ?_ (mean_map _ _ fun v : ℤ => ind ((Γ.row #S).InWindow ((E.1 + δ : ℤ) + v))).symm)
  simp only [← Int.cast_add, add_right_comm E.1 δ]
/-- **An attempt passes as often as steering and the window do apart**, within the smoothing factor for each member. -/
theorem attempt_within (row : Γ.row #S ∈ rows) (sound : Γ.Δ.Sound r) (size : #S = (Γ.row #S).T') (ls : Γ.Δ.listed S)
    (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2) (pass : Γ.Δ.pass d) (δ : ℤ) :
    Within (.ofReal 1.001) (mean (fixed g (plainAttempt S k d mu δ)) fun x => ind (x.2 ≠ none)) (steers g mu #S k * passMass (Γ.row #S) (Γ.row #S).T' δ) := by
  obtain ⟨⟨t1, t2⟩, -⟩ := rows_rate _ row
  have : Nonempty S := (card_pos.1 (by omega)).to_subtype
  have one (ω : Party Γ.ρ → Twist Γ.R) (E : Score) := split_within
    (fun i : S => front (Γ.row #S) k.1.2 (Γ.Δ.rest d S i) (Γ.Δ.shape #S (Γ.Δ.rest d S i)) (ω i)) (fun z => image k.1.2 z.2.2)
    (fun w => pickAt g.H (Γ.rules #S) k mu (∑ i, cells (w i))) (fun i z p => scored (Γ.row #S) (Γ.Δ.rest d S i) z.1.1.κ z.2.1.2 p.c) inside
    (freeMass (Γ.row #S).B shells) (fun v => ind ((Γ.row #S).InWindow (E + v))) fun w p e i n =>
      front_within (signer row even (sound.check d pass S size ls i i.2).2 (fit_of_pick e)) (ω i) (w i) n
  have all := within_mean (tossed Γ.ρ Γ.R) fun ω => within_mean (Γ.row #S).coin fun E => one ω (E.1 + δ : ℤ)
  rw [mean_const, mean_mul, ← passMass_eq size, mean_cells fun x => ind (pickAt g.H (Γ.rules #S) k mu x ≠ none), ← steers] at all
  refine Within.mono ?_ (show ENNReal.ofReal Numbers.es ^ Fintype.card S ≤ _ from ?_)
  · convert all using 1
    rw [fixed_plainAttempt]
    simp only [mean_bind, mean_map, front, pi_bind, pi_map, attemptWith]
    rw [mean_comm]
    refine congrArg _ (funext fun ω => (mean_comm ..).trans (congrArg _ (funext fun E => congrArg _ (funext fun e => congrArg _ (funext fun y => ?_)))))
    cases pickAt g.H (Γ.rules #S) k mu (∑ i, cells (image k.1.2 (y i).2)) with
    | none => simp
    | some p =>
      simp only [Option.elim_some, mean_map]
      exact congrArg _ (funext fun θ => ind_congr (by simp))
  · have a : 0 ≤ Numbers.es ∧ Numbers.es ≤ 1.00001 := by
      unfold Numbers.es smoothFactor
      exact ⟨by norm_num, by norm_num⟩
    rw [Fintype.card_coe, size, ← ENNReal.ofReal_pow a.1]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ a.1 a.2 _).trans ((pow_le_pow_right₀ (by norm_num) t2).trans (by norm_num)))
theorem pr_attempt (δ : ℤ) : (Env.fixed g).Pr ((·.2 ≠ none) <$> plainAttempt S k d mu δ) =
    (mean (fixed g (plainAttempt S k d mu δ)) fun x => ind (x.2 ≠ none)).toReal := by
  rw [Env.Pr, Env.law_fixed, ← mean_ind_true]
  exact congrArg _ ((congrArg (mean · ind) (Witness.fixed_map g _ _)).trans (mean_map ..))
/-- The same in real numbers. -/
theorem pr_mem (row : Γ.row #S ∈ rows) (sound : Γ.Δ.Sound r) (size : #S = (Γ.row #S).T') (ls : Γ.Δ.listed S)
    (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2) (pass : Γ.Δ.pass d) (δ : ℤ) {x : ℝ} (x0 : 0 ≤ x) :
    let p := (mean (fixed g (plainAttempt S k d mu δ)) fun x => ind (x.2 ≠ none)).toReal
    (.ofReal x ≤ passMass (Γ.row #S) (Γ.row #S).T' δ → x * (steers g mu #S k).toReal ≤ 1.001 * p) ∧
    (passMass (Γ.row #S) (Γ.row #S).T' δ ≤ .ofReal x → p ≤ 1.001 * (x * (steers g mu #S k).toReal)) := by
  obtain ⟨a, b⟩ := attempt_within g mu row sound size ls even pass δ
  have u : steers g mu #S k ≠ ⊤ := mean_ind_ne_top _ _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mean_ind_ne_top _ _)) ((mul_le_mul_right h _).trans b)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal x0, ENNReal.toReal_ofReal (by norm_num), mul_comm] at this
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top u ENNReal.ofReal_ne_top))
      (a.trans (mul_le_mul_right (mul_le_mul_right h _) _))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal x0, ENNReal.toReal_ofReal (by norm_num), mul_comm _ x] at this
end Passing
open Passing

theorem passRate : PassRate := by
  intro Γ r S a d mu g _ sized sound size ls even pass k u p
  have row := sized #S
  have e := exp_pos (-((Γ.row #S).level / 1000 : ℝ))
  have lo := (pr_mem (k := k) g mu row sound size ls even pass 0 (by positivity)).1 (le_passMass row)
  have hi := (pr_mem (k := k) g mu row sound size ls even pass 0 (by positivity)).2 (passMass_le row)
  rw [← show u = _ from pr_steers g mu #S k, ← show p = _ from pr_attempt g mu 0] at lo hi
  have := mul_nonneg e.le (Env.pr_nonneg .. : 0 ≤ u)
  constructor <;> linarith
theorem shiftPasses : ShiftPasses := by
  intro Γ r S a d mu g _ sized sound size ls even pass k
  have row := sized #S
  have lo := (pr_mem (k := k) g mu row sound size ls even pass _ (by norm_num)).1 (le_shifted row)
  refine ⟨(congrArg _ (pr_steers g mu #S k)).trans_le (le_of_le_of_eq ?_ (pr_attempt g mu _).symm), ?_⟩
  · linarith [(ENNReal.toReal_nonneg : 0 ≤ (steers g mu #S k).toReal)]
  · have a := exp_le_rel (x := -((Γ.row #S).level / 1000)) (y := 0.144) 1 (by push_cast; linarith [(level_mem row).1])
    have b : exp 0.018 ≤ 1.0184 := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    have c : exp 0.144 ≤ 1.16 := by
      rw [show (0.144 : ℝ) = (8 : ℕ) * 0.018 by norm_num, exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le b 8).trans (by norm_num)
    linarith

end Glaze.Game.Run
