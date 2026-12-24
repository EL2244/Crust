import Ml87.Glaze.Joined.Proof.Heavy.Scores
import Ml87.Glaze.Joined.Proof.Heavy.Masses
import Ml87.Glaze.Centred.Game.Proof.Heavy.Join
-- A copy of `Glaze.Joined.Proof.Heavy.Join` at the constants of ML-DSA-87.
/-! # A round lies under the weights -/
noncomputable section
namespace Glaze.Game.Joined.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
open Qty.Honest
open Game.Heavy (keep weighted Under stay flat andThen run_bind map_eq keep_apply pow_small)
set_option exponentiation.threshold 600

variable {L : Line}
theorem under_added (hL : L ∈ lines) {h : ℕ} (h7 : h ≤ 9) {s : ℝ} (hs : |s| ≤ 110) :
    Under ((Game.Heavy.every fun _ : Fin h => leaning L s).map (Option.map (∑ i, · i))) (leaningMass L s ^ h)
      (fun n => uncut L h n * weigh s n) (.ofReal 9.5 * 2⁻¹ ^ 215) := by
  have a := Under.all (fun _ : Fin h => leans hL hs) (δ := .ofReal 9.5 * 2⁻¹ ^ 215) (by
    rw [prod_const, card_univ, Fintype.card_fin]
    exact (pow_le_pow_right₀ le_self_add h7).trans (pow_small rfl (by norm_num) (by norm_num)))
  rw [map_eq]
  refine (a.last (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top) _).congr (by simp) fun n => ?_
  have u := Rip.uncut_eq (ι := Fin h) L
  rw [Fintype.card_fin] at u
  rw [u, Prem.sumMass, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [prod_mul_distrib, ← weigh_sum]
  by_cases e : ∑ i, x i = n
  · subst e
    rw [if_pos rfl]
    exact (congrArg _ (PMF.pure_apply_self _)).trans (mul_one _)
  · rw [if_neg e, zero_mul]
    exact (congrArg _ (PMF.pure_apply_of_ne _ _ fun c => e (Option.some_injective _ c).symm)).trans (mul_zero _)

variable {ι : Type} [Fintype ι] (C : Finset ι) (e : ι → Option Entry) (c : Chal)
theorem sum_utmost {x : ι → Entry} (hx : ∀ l ∈ C, e l = some (x l)) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (ω : ι → Twist .spec) :
    ∑ l ∈ C, utmost L c σ (x l) (ω l) = if σ = 1 then most L C e ω c else -least L C e ω c := by
  have s (l) (hl : l ∈ C) : scores L e ω c l = (x l).score L (ω l) c '' Set.Icc (lowEnd ((x l).shell (ω l))) (highEnd ((x l).shell (ω l))) := by
    ext y; simp only [scores, hx l hl, Option.mem_def, Option.some.injEq, exists_eq_left', Set.mem_setOf_eq, Set.mem_image, eq_comm (a := y)]
  rcases hσ with rfl | rfl
  · rw [if_pos rfl, most]
    exact sum_congr rfl fun l hl => by rw [utmost, if_pos rfl, s l hl]
  · rw [if_neg (by norm_num), least, ← sum_neg_distrib]
    exact sum_congr rfl fun l hl => by rw [utmost, if_neg (by norm_num), s l hl, neg_sub, sub_eq_neg_add]
theorem under_twists (hL : L ∈ lines) (hC : #C ≤ 19) (fit : ∀ l ∈ C, ∃ x ∈ e l, Sized L c x) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {t : ℝ}
    (t0 : 0 ≤ t) (t1 : t ≤ 110) :
    Under (Game.Heavy.every fun l => if l ∈ C then (e l).elim (pure none) (turned L c σ t) else some <$> twisting .spec)
      ((∏ l ∈ C, (e l).elim 1 (turnedMass L c σ t)) * stay⁻¹ ^ #C)
      (fun ω => tossed ι .spec ω * weigh t (if σ = 1 then most L C e ω c else -least L C e ω c)) (.ofReal 19.4 * 2⁻¹ ^ 215) := by
  have : Nonempty Entry := ⟨⟨0, 0, 0, 0, 0⟩⟩
  choose! x hx fits using fit
  have one (l : ι) : Under (if l ∈ C then (e l).elim (pure none) (turned L c σ t) else some <$> twisting .spec)
      (if l ∈ C then (e l).elim 1 (turnedMass L c σ t) * stay⁻¹ else 1)
      (fun w => twisting .spec w * if l ∈ C then weigh t (utmost L c σ (x l) w) else 1) (if l ∈ C then 2⁻¹ ^ 215 else 0) := by
    by_cases m : l ∈ C
    · simp only [if_pos m, Option.mem_def.1 (hx l m), Option.elim]
      exact turns hL hσ t0 t1 (fits l m)
    · simp only [if_neg m, mul_one]
      exact Under.plain _
  refine (Under.all one ?_).congr ?_ fun ω => ?_
  · simp only [apply_ite (1 + · : ℝ≥0∞ → ℝ≥0∞), add_zero, prod_ite_mem, univ_inter, prod_const]
    exact (pow_le_pow_right₀ le_self_add hC).trans (pow_small rfl (by norm_num) (by norm_num))
  · rw [prod_ite_mem, univ_inter, prod_mul_distrib, prod_const]
  · rw [prod_mul_distrib, prod_ite_mem, univ_inter, ← weigh_sum, sum_utmost C e c hx hσ, tossed, indep_apply]

/-- The weight of one part. -/
def partWeight (L : Line) (C : Finset ι) (e : ι → Option Entry) (c : Chal) (P : Proposal) (μ : ℤ → ℝ≥0∞) (x : (ι → Twist .spec) × ℤ) : ℝ≥0∞ := tossed ι .spec x.1 *
  if Provable L C e x.1 c ∧ 0 ≤ P.σ * (x.2 - P.edge L) + if P.σ = 1 then most L C e x.1 c else -least L C e x.1 c then terms L P.I μ x.2 else 0
theorem terms_points (I : Set ℤ) (μ : ℤ → ℝ≥0∞) (v : ℤ) : terms L I μ v = ∑' y, pointMass L I 0 y * μ (v - point y) := by
  rw [Rip.terms_eq, ENNReal.tsum_prod']
  refine tsum_congr fun K => ?_
  by_cases m : K ∈ I
  · simp only [Set.indicator_of_mem m, Rip.termAt, mean, pointMass, if_pos m, zero_mul, exp_zero, ENNReal.ofReal_one, mul_one, point,
      sub_add_eq_sub_sub, ← ENNReal.tsum_mul_left, mul_assoc]
  · simp only [Set.indicator_of_notMem m, pointMass, if_neg m, zero_mul, tsum_zero]
theorem under_draw (hL : L ∈ lines) (hC : #C ≤ 19) (fit : ∀ l ∈ C, ∃ x ∈ e l, Sized L c x) (P : Proposal) (hσ : P.σ = 1 ∨ P.σ = -1)
    (t0 : 0 ≤ P.s) (t1 : P.s ≤ 110) {μ : ℤ → ℝ≥0∞} (scores : Under P.scores P.scoresMass (fun n => μ n * weigh (P.σ * P.s) n) (.ofReal 9.5 * 2⁻¹ ^ 215))
    (a1 : ∑' y, pointMass L P.I (P.σ * P.s) y ≠ ⊤) (a0 : P.I.Nonempty) (s1 : P.scoresMass ≠ ⊤) (s0 : P.scoresMass ≠ 0) (top : P.mass L C e c ≠ ⊤) :
    Under (P.draw L C e c).run (P.mass L C e c * stay⁻¹ ^ #C) (partWeight L C e c P μ) (29 * 2⁻¹ ^ 215) := by
  have st : stay ≠ 0 := fun z => by simpa [z] using flat.1.trans_eq z |>.not_gt (by norm_num)
  have b0 : ∑' y, pointMass L P.I (P.σ * P.s) y ≠ 0 := fun z => by
    obtain ⟨K, hK⟩ := a0
    obtain ⟨J, hJ⟩ := L.tooth.support_nonempty
    have := ENNReal.tsum_eq_zero.1 z (K, J)
    rw [pointMass, if_pos hK] at this
    exact mul_ne_zero (mul_ne_zero (ENNReal.zpow_pos two_ne_zero ENNReal.ofNat_ne_top _).ne' hJ) (ENNReal.ofReal_pos.2 (exp_pos _)).ne' this
  have c1 : (∏ l ∈ C, (e l).elim 1 (turnedMass L c P.σ P.s)) * stay⁻¹ ^ #C ≠ ⊤ := by
    refine ENNReal.mul_ne_top (fun z => top ?_) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 st))
    rw [Proposal.mass, z, ENNReal.mul_top (mul_ne_zero b0 s0), ENNReal.top_mul (ENNReal.ofReal_pos.2 (exp_pos _)).ne']
  have tw := under_twists C e c hL hC fit hσ t0 t1
  let k (y : ℤ × ℕ) (n : ℤ) (ω : ι → Twist .spec) : PMF (Option ((ι → Twist .spec) × ℤ)) :=
    if Provable L C e ω c ∧ 0 ≤ P.σ * (point y + n - P.edge L) + if P.σ = 1 then most L C e ω c else -least L C e ω c then
      keep (P.s * ((P.σ * (point y + n - P.edge L) + if P.σ = 1 then most L C e ω c else -least L C e ω c : ℤ) * unit)) (ω, point y + n)
    else pure none
  have run : (P.draw L C e c).run = andThen (some <$> weighted (pointMass L P.I (P.σ * P.s))) fun y => andThen P.scores fun n =>
      andThen (Game.Heavy.every fun l => if l ∈ C then (e l).elim (pure none) (turned L c P.σ P.s) else some <$> twisting .spec) (k y n) := by
    simp only [Proposal.draw, run_bind]
    congr 1
  rw [run]
  refine ((((Under.whole a1).next a1 fun y => scores.next s1 fun n => tw.last c1 (k y n)).scale
    (.ofReal (exp (-(P.σ * P.s * (P.edge L * unit)))))).mono ?_).congr (by rw [Proposal.mass]; ring) fun ⟨ω, v⟩ => ?_
  · have e : (2⁻¹ ^ 215 : ℝ≥0∞) = .ofReal (2⁻¹ ^ 215) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [zero_add, zero_mul, add_zero, e, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 29, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · have z (y n ω') (ne : (ω', point y + n) ≠ (ω, v)) : k y n ω' (some (ω, v)) = 0 := by
      simp only [k]
      split_ifs
      all_goals first | rw [keep_apply, ind_neg ne, zero_mul] | exact PMF.pure_apply_of_ne _ _ (Option.some_ne_none _)
    simp only [partWeight, terms_points]
    rw [mul_ite, mul_zero, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    have step (y) : (pointMass L P.I (P.σ * P.s) y * ∑' n, μ n * weigh (P.σ * P.s) n * ∑' ω', tossed ι .spec ω' *
        weigh P.s (if P.σ = 1 then most L C e ω' c else -least L C e ω' c) * k y n ω' (some (ω, v))) *
        .ofReal (exp (-(P.σ * P.s * (P.edge L * unit)))) =
        if Provable L C e ω c ∧ 0 ≤ P.σ * (v - P.edge L) + if P.σ = 1 then most L C e ω c else -least L C e ω c then
          tossed ι .spec ω * (pointMass L P.I 0 y * μ (v - point y)) else 0 := by
      rw [tsum_eq_single (v - point y) fun n ne => by
        rw [ENNReal.tsum_eq_zero.2 fun ω' => by rw [z y n ω' fun q => ne (eq_sub_of_add_eq' (Prod.ext_iff.1 q).2), mul_zero], mul_zero],
        tsum_eq_single ω fun ω' ne => by rw [z y _ ω' fun q => ne (Prod.ext_iff.1 q).1, mul_zero]]
      simp only [k, add_sub_cancel]
      generalize (if P.σ = 1 then most L C e ω c else -least L C e ω c) = A
      split_ifs with q
      · have g : 0 ≤ P.s * ((P.σ * (v - P.edge L) + A : ℤ) * unit) := mul_nonneg t0 (mul_nonneg (Int.cast_nonneg q.2) Qty.unit_pos.le)
        rw [keep_apply, ind_pos rfl, one_mul, min_eq_left (ENNReal.ofReal_le_one.2 (exp_le_one_iff.2 (neg_nonpos.2 g)))]
        unfold pointMass weigh
        split_ifs
        · have r : ENNReal.ofReal (exp (P.σ * P.s * (point y * unit))) * .ofReal (exp (P.σ * P.s * ((v - point y : ℤ) * unit))) *
              .ofReal (exp (P.s * (A * unit))) * .ofReal (exp (-(P.s * ((P.σ * (v - P.edge L) + A : ℤ) * unit)))) *
              .ofReal (exp (-(P.σ * P.s * (P.edge L * unit)))) = .ofReal (exp (0 * (point y * unit))) := by
            simp only [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
            congr 2; push_cast; ring
          rw [← r]; ring
        · simp only [zero_mul, mul_zero]
      · rw [show (pure none : PMF (Option _)) (some (ω, v)) = 0 from PMF.pure_apply_of_ne _ _ (Option.some_ne_none _)]
        simp only [zero_mul, mul_zero]
    simp only [step]
    generalize (if P.σ = 1 then most L C e ω c else -least L C e ω c) = A
    split_ifs
    · rfl
    · exact tsum_zero

theorem under_round (hL : L ∈ lines) {h : ℕ} (crew : L.Crew C h) (fit : ∀ l ∈ C, ∃ x ∈ e l, Sized L c x) :
    ∃ M ≤ ENNReal.ofReal (2⁻¹ ^ 63), Under (oneRound L C e c h) M (weight L C e c h) (29 * 2⁻¹ ^ 215) := by
  obtain ⟨t1, ms⟩ := masses (C := C) (e := e) (c := c) hL
  obtain ⟨pts, sum⟩ := ms h crew fit
  obtain ⟨h0, hm, hT⟩ := crew
  have h7 := hm.trans (Rip.lineFacts hL).size.2.2.2
  have T : L.T' ≤ L.fewest + 19 ∧ 1 ≤ L.chain := (by decide +kernel : ∀ L ∈ lines, L.T' ≤ L.fewest + 19 ∧ 1 ≤ L.chain) L hL
  have h1 : 1 ≤ h := (Rip.lineFacts hL).size.2.2.1.trans h0
  have hC : #C ≤ 19 := by omega
  have top := ne_top_of_le_ne_top ENNReal.ofReal_ne_top sum
  have each (j) : (proposal L h j).mass L C e c ≠ ⊤ := ne_top_of_le_ne_top top (single_le_sum (f := fun j => (proposal L h j).mass L C e c)
    (fun _ _ => zero_le) (mem_univ j))
  have t0 : (0 : ℝ) ≤ tilt L := Nat.cast_nonneg _
  have l1 (s) : leaningMass L s ^ h ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have l0 (s) : leaningMass L s ^ h ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 (exp_pos _)).ne'
  have part (j : Fin 3) : Under ((proposal L h j).draw L C e c).run ((proposal L h j).mass L C e c * stay⁻¹ ^ #C)
      (partWeight L C e c (proposal L h j) (![uncut L h, uncut L h, beyond L h] j)) (29 * 2⁻¹ ^ 215) := by
    fin_cases j
    · refine under_draw C e c hL hC fit _ (.inl rfl) t0 t1 ?_ (pts 0) ⟨-1, by simp [proposal]⟩ (l1 _) (l0 _) (each 0)
      simpa [proposal] using under_added hL h7 (s := tilt L) (by rwa [abs_of_nonneg t0])
    · refine under_draw C e c hL hC fit _ (.inr rfl) t0 t1 ?_ (pts 1) ⟨L.chain, by simp [proposal]⟩ (l1 _) (l0 _) (each 1)
      simpa [proposal] using under_added hL h7 (s := -tilt L) (by rwa [abs_neg, abs_of_nonneg t0])
    · refine under_draw C e c hL hC fit _ (.inl rfl) le_rfl (by simp [proposal]) ?_ (pts 2) ⟨0, by simp [proposal]; omega⟩
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)) (mul_ne_zero (by simp; omega) (by simp)) (each 2)
      simpa [proposal, weigh] using (outsides (L := L) h1).mono zero_le
  refine ⟨_, ?_, (Under.pick part top).congr rfl fun ⟨ω, v⟩ => ?_⟩
  · have a : stay⁻¹ ^ #C ≤ .ofReal (0.9999⁻¹ ^ 19) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      exact (pow_le_pow_right₀ (ENNReal.one_le_inv.2 flat.2.1) hC).trans (pow_le_pow_left' (ENNReal.inv_le_inv.2 flat.1) _)
    refine (mul_le_mul' sum a).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · simp only [Fin.sum_univ_three, partWeight, weight, lack, ← mul_add]
    congr 1
    have p0 : (0 ≤ 1 * (v - L.start) + most L C e ω c) ↔ L.start - most L C e ω c ≤ v := by omega
    have p1 : (0 ≤ -1 * (v - (L.start + Row.window - 1)) + -least L C e ω c) ↔ v < L.start + Row.window - least L C e ω c := by omega
    by_cases q : Provable L C e ω c
    · simp only [proposal, Proposal.edge, Matrix.cons_val, q, true_and, if_true, show ¬ (-1 : ℤ) = 1 by norm_num, if_false, p0, p1]
      split_ifs <;> ring
    · simp [q]

end Glaze.Game.Joined.Heavy
