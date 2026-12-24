import HelpedWhiteout.Statement.Rounded
import HelpedWhiteout.Proof.NonceHidden
/-! # The bridge from the leak machine to MLWE with a rounded secret -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Classical Function
open scoped ENNReal
namespace HelpedWhiteout.Rounded
open Common Common.Gauss Flurry Flurry.Bridged

/-- The premise of the machine, for any positive widths. -/
def Loose (M : Machine) : Prop := (∀ T, 2 < (M.row T).σ1 ∧ 2 < (M.row T).σ2) ∧ (0 < M.a1 ∧ 0 < M.a2 ∧ 0 < M.π1 ∧ 0 < M.π2) ∧
  4 ≤ M.π1 ^ 2 - M.a1 ^ 2 ∧ 4 ≤ M.π2 ^ 2 - M.a2 ^ 2
/-- Both cases of the sampler lie within the cost of rounding of the machine. -/
theorem sides {M : Machine} (F : Loose M) (D : Hinted Prop) {v : ℕ} (hv : ∀ A t, Law.Calls Sum.isRight (D A t) v) (real : Prop) :
    whole M D real ≤ .ofReal (rounding v) * run M D real ∧ run M D real ≤ .ofReal (rounding v) * whole M D real := by
  obtain ⟨hσ, ⟨ha1, ha2, hp1, hp2⟩, w1, w2⟩ := F
  have ha : ∀ i, 0 < perBlock M.a1 M.a2 i := by rintro (i | i); exacts [ha1, ha2]
  have hp : ∀ i, 0 < perBlock M.π1 M.π2 i := by rintro (i | i); exacts [hp1, hp2]
  have hw : ∀ i, 4 ≤ perBlock M.π1 M.π2 i ^ 2 - perBlock M.a1 M.a2 i ^ 2 := by rintro (i | i); exacts [w1, w2]
  have hP : ∀ i, 0 < Bridged.first M i := fun i =>
    sub_pos.2 (one_div_lt_one_div_of_lt (pow_pos (ha i) 2) (by linarith [hw i]))
  let sg : Place → ℝ := fun i => (√(Bridged.first M i))⁻¹
  have hsg : ∀ i, Bridged.first M i * sg i ^ 2 = 1 := fun i => by
    simp only [sg]; rw [inv_pow, Real.sq_sqrt (hP i).le, mul_inv_cancel₀ (hP i).ne']
  have hsm : ∀ i, (2 : ℝ) ≤ √(perBlock M.π1 M.π2 i ^ 2 - perBlock M.a1 M.a2 i ^ 2) :=
    fun i => Real.le_sqrt_of_sq_le (by linarith [hw i])
  have W : ∀ i, OneHint.Widths (perBlock M.π1 M.π2 i) (sg i) (perBlock M.a1 M.a2 i)
      √(perBlock M.π1 M.π2 i ^ 2 - perBlock M.a1 M.a2 i ^ 2) := fun i =>
    ⟨hp i, inv_pos.2 (Real.sqrt_pos.2 (hP i)), ha i, by linarith [hsm i], by
      simp only [sg]; rw [inv_pow, Real.sq_sqrt (hP i).le, one_div (_⁻¹), inv_inv, Bridged.first]; ring,
      Real.sq_sqrt (by linarith [hw i])⟩
  have H := OneHint.real_near_sim (α := 2) W (by norm_num) hsm
  rw [card_place] at H
  have h1 := (lintegral_mono' H.1 (le_refl (start M D real))).trans_eq (lintegral_smul_measure _ _)
  have h2 := (lintegral_mono' H.2 (le_refl (start M D real))).trans_eq (lintegral_smul_measure _ _)
  rw [real_side M D real hsg hp1.ne' hp2.ne', sim_side M D real hsg fun i => by linarith [hsm i], smul_eq_mul] at h1 h2
  have hc : cost v * ENNReal.ofReal (Real.exp (logBand 2 2816)) ≤ .ofReal (rounding v) := by
    rw [mul_comm, cost_step, cost]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_right r0_small (by positivity : (0 : ℝ) ≤ v + 1)
    push_cast
    exact this.trans_eq (by ring)
  have key := fun s A t => Bridged.within M hσ s (D A t) v (fun _ => none) _ (PosDef.diagonal hP) (hv A t)
  constructor
  · refine le_trans ?_ ((mul_le_mul_right h1 (cost v)).trans (by rw [← mul_assoc]; exact mul_le_mul_left hc _))
    simp only [← mean_mul]
    exact mean_mono _ fun s _ => mean_mono _ fun A _ => mean_mono _ fun t _ => (key s A t).1
  · refine h2.trans (le_trans ?_ (mul_le_mul_left hc _))
    rw [mul_comm (cost v), mul_assoc]
    refine mul_le_mul_right ?_ _
    simp only [Bridged.whole, ← mean_mul]
    exact mean_mono _ fun s _ => mean_mono _ fun A _ => mean_mono _ fun t _ => (key s A t).2
open Ladder in
theorem measurable_lift {M : Machine} (F : Loose M) (D A b) : Measurable fun f : Reals => M.lift D A f b := by
  have hs : ∀ i, √(perBlock M.π1 M.π2 i ^ 2 - perBlock M.a1 M.a2 i ^ 2) ≠ 0 := by
    obtain ⟨-, -, w1, w2⟩ := F
    rintro (i | i) <;> exact (Real.sqrt_pos.2 (by simp only [perBlock, Sum.elim_inl, Sum.elim_inr]; linarith)).ne'
  have me : ∀ i, Measurable fun f : Reals => Sum.elim f.1 f.2 i := by
    rintro (i | i); exacts [(measurable_pi_apply i).comp measurable_fst, (measurable_pi_apply i).comp measurable_snd]
  simp only [Machine.lift, mean_around hs, lintegral_countable', D_singleton]
  refine Measurable.tsum fun z => Measurable.mul ((measurable_bridged M _ _ _).comp ?_) ?_
  · exact (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => (measurable_const.sub (me i)).div_const _)
  · exact ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => (measurable_dpm _ _).comp (me i))
theorem bridge {M : Machine} (F : Loose M) (D : Hinted Prop) {v : ℕ} (hv : ∀ A t, Law.Calls Sum.isRight (D A t) v) :
    M.chance True D ≤ rounding v * (mlweR M.a1 M.a2 (M.lift D) + rounding v * M.chance False D) := by
  have top : ∀ real, whole M D real ≠ ⊤ := fun _ => ne_top_of_le_ne_top ENNReal.one_ne_top (whole_le_one ..)
  have hc : 0 ≤ rounding v := (Real.exp_pos _).le
  have fin : run M D True ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (top _)) (sides F D hv True).2
  have c1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) (sides F D hv True).1
  have c2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (top _)) (sides F D hv False).2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at c1 c2
  have e : mlweR M.a1 M.a2 (M.lift D) = |(run M D True).toReal - (run M D False).toReal| := by
    simp only [mlweR, Bridged.run, Bridged.shown, if_true, if_false]
  rw [Bridged.chance_eq M F.1, Bridged.chance_eq M F.1, e]
  exact c1.trans (mul_le_mul_of_nonneg_left (by linarith [le_abs_self ((run M D True).toReal - (run M D False).toReal)]) hc)
open Nonces in
theorem hidden : Hidden := by
  rintro I ρ π1 π2 a1 a2 η ⟨wide, pos, room, keeps⟩ ⟨h0, s1, s2, ev, l1, l2, w1, w2⟩ D n calls
  have F : Loose (machine ρ π1 π2 a1 a2) := ⟨fun _ => wide, pos, room⟩
  refine ⟨?_, fun A b => measurable_lift F _ A b, fun A f b => lift_le_one ..⟩
  have one := Pool.smoothed I (fun _ => ρ) η s1 s2 h0 ev l1 l2
    (fun _ => ⟨⟨two_pos.trans wide.1, w1⟩, two_pos.trans wide.2, w2⟩) (toPool ρ π1 π2 D) n
  have two := bridge F (deferred ρ D) fun A t => deferred_calls ρ (calls A t)
  rw [← pool_machine calls ⟨wide, keeps⟩, machine_ideal calls ⟨wide, keeps⟩] at two
  rw [Nonces.chance_eq calls, nonceTerms, add_comm (n * η)]
  exact one.trans (mul_le_mul_of_nonneg_left (add_le_add two le_rfl) (Real.exp_pos _).le)
end HelpedWhiteout.Rounded
