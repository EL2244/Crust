import Ml87.Glaze.Centred.Game.Proof.Heavy.Calculus
import Ml87.Glaze.Centred.Game.Proof.Heavy.Scores
import Ml87.Glaze.Centred.Game.Proof.Heavy.Turned
import Ml87.Glaze.Centred.Game.Proof.Heavy.Masses
import Ml87.Glaze.Centred.Game.Proof.Figures.All
-- A copy of `Glaze.Centred.Game.Proof.Heavy.Join` at the constants of ML-DSA-87.
/-! # A round lies under the weights -/
noncomputable section
namespace Glaze.Game.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
open Qty.Honest Prem
set_option exponentiation.threshold 600

theorem pow_small {k : ℕ} {n : ℝ≥0∞} {r : ℝ} (hn : n = .ofReal r) (r0 : 0 ≤ r) (c : (1 + 2⁻¹ ^ 215 : ℝ) ^ k ≤ 1 + r * 2⁻¹ ^ 215) :
    (1 + 2⁻¹ ^ 215 : ℝ≥0∞) ^ k ≤ 1 + n * 2⁻¹ ^ 215 := by
  have e : (2⁻¹ ^ 215 : ℝ≥0∞) = .ofReal (2⁻¹ ^ 215) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [e, hn, ← ENNReal.ofReal_mul r0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  exact ENNReal.ofReal_le_ofReal c

variable {ρ : Row}
theorem under_added (hρ : ρ ∈ rows) {h : ℕ} (h7 : h ≤ 9) {s : ℝ} (hs : |s| ≤ 100) :
    Under ((every fun _ : Fin h => leaning ρ s).map (Option.map (∑ i, · i))) (leaningMass ρ s ^ h)
      (fun n => uncut ρ h n * weigh s n) (.ofReal 9.5 * 2⁻¹ ^ 215) := by
  have a := Under.all (fun _ : Fin h => leans ρ hρ s hs) (δ := .ofReal 9.5 * 2⁻¹ ^ 215) (by
    rw [prod_const, card_univ, Fintype.card_fin]
    exact (pow_le_pow_right₀ le_self_add h7).trans (pow_small rfl (by norm_num) (by norm_num)))
  rw [map_eq]
  refine (a.last (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top) _).congr (by simp) fun n => ?_
  have u := uncut_eq (ι := Fin h) ρ
  rw [Fintype.card_fin] at u
  rw [u, sumMass, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [prod_mul_distrib, ← weigh_sum]
  by_cases e : ∑ i, x i = n
  · subst e
    rw [if_pos rfl]
    exact (congrArg _ (PMF.pure_apply_self _)).trans (mul_one _)
  · rw [if_neg e, zero_mul]
    exact (congrArg _ (PMF.pure_apply_of_ne _ _ fun c => e (Option.some_injective _ c).symm)).trans (mul_zero _)

variable (C : Finset (Party ρ)) (e : Party ρ → Option Entry) (c : Chal)
theorem sum_utmost {x : Party ρ → Entry} (hx : ∀ l ∈ C, e l = some (x l)) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (ω : Party ρ → Twist .spec) :
    ∑ l ∈ C, utmost ρ c σ (x l) (ω l) = if σ = 1 then most C e ω c else -least C e ω c := by
  rcases hσ with rfl | rfl
  · rw [if_pos rfl, most]
    exact sum_congr rfl fun l hl => by simp only [utmost, scoreAt, hx l hl, Option.elim, one_mul]
  · rw [if_neg (by norm_num), least, ← sum_neg_distrib]
    exact sum_congr rfl fun l hl => by
      simp only [utmost, scoreAt, hx l hl, Option.elim, neg_one_mul]
      rw [max_neg_neg, neg_sub' _ slack, sub_neg_eq_add]
theorem under_twists (hρ : ρ ∈ rows) (hC : #C ≤ 19) (fit : ∀ l ∈ C, ∃ x ∈ e l, Sized ρ c x) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {t : ℝ}
    (t0 : 0 ≤ t) (t1 : t ≤ 100) :
    Under (every fun l => if l ∈ C then (e l).elim (pure none) (turned ρ c σ t) else some <$> Rotation.spec.twist)
      ((∏ l ∈ C, (e l).elim 1 (turnedMass ρ c σ t)) * stay⁻¹ ^ #C)
      (fun ω => tossed ρ .spec ω * weigh t (if σ = 1 then most C e ω c else -least C e ω c)) (.ofReal 19.4 * 2⁻¹ ^ 215) := by
  have : Nonempty Entry := ⟨⟨0, 0, 0, 0⟩⟩
  choose! x hx fits using fit
  have one (l : Party ρ) : Under (if l ∈ C then (e l).elim (pure none) (turned ρ c σ t) else some <$> Rotation.spec.twist)
      (if l ∈ C then (e l).elim 1 (turnedMass ρ c σ t) * stay⁻¹ else 1)
      (fun w => Rotation.spec.twist w * if l ∈ C then weigh t (utmost ρ c σ (x l) w) else 1) (if l ∈ C then 2⁻¹ ^ 215 else 0) := by
    by_cases m : l ∈ C
    · simp only [if_pos m, Option.mem_def.1 (hx l m), Option.elim]
      exact turns ρ hρ c σ t _ hσ t0 t1 (fits l m)
    · simp only [if_neg m, mul_one]
      exact Under.plain _
  refine (Under.all one ?_).congr ?_ fun ω => ?_
  · simp only [apply_ite (1 + · : ℝ≥0∞ → ℝ≥0∞), add_zero, prod_ite_mem, univ_inter, prod_const]
    exact (pow_le_pow_right₀ le_self_add hC).trans (pow_small rfl (by norm_num) (by norm_num))
  · rw [prod_ite_mem, univ_inter, prod_mul_distrib, prod_const]
  · rw [prod_mul_distrib, prod_ite_mem, univ_inter, ← weigh_sum, sum_utmost C e c hx hσ, tossed, indep_apply]

/-- The weight of one part. -/
def partWeight (P : Proposal) (μ : ℤ → ℝ≥0∞) (x : (Party ρ → Twist .spec) × ℤ) : ℝ≥0∞ := tossed ρ .spec x.1 *
  if Provable C e x.1 c ∧ 0 ≤ P.σ * (x.2 - P.edge ρ) + if P.σ = 1 then most C e x.1 c else -least C e x.1 c then terms P.I μ x.2 else 0
theorem terms_points (I : Set ℤ) (μ : ℤ → ℝ≥0∞) (v : ℤ) : terms I μ v = ∑' y, pointMass I 0 y * μ (v - point y) := by
  rw [terms_eq, ENNReal.tsum_prod']
  refine tsum_congr fun K => ?_
  by_cases m : K ∈ I
  · simp only [Set.indicator_of_mem m, termAt, tsum_fintype, pointMass, if_pos m, zero_mul, exp_zero, ENNReal.ofReal_one, mul_one, point,
      sub_add_eq_sub_sub]
  · simp only [Set.indicator_of_notMem m, pointMass, if_neg m, zero_mul, tsum_zero]
theorem under_draw (hρ : ρ ∈ rows) (hC : #C ≤ 19) (fit : ∀ l ∈ C, ∃ x ∈ e l, Sized ρ c x) (P : Proposal) (hσ : P.σ = 1 ∨ P.σ = -1)
    (t0 : 0 ≤ P.t) (t1 : P.t ≤ 100) {μ : ℤ → ℝ≥0∞} (scores : Under P.scores P.scoresMass (fun n => μ n * weigh (P.σ * P.t) n) (.ofReal 9.5 * 2⁻¹ ^ 215))
    (a1 : ∑' y, pointMass P.I (P.σ * P.t) y ≠ ⊤) (a0 : P.I.Nonempty) (s1 : P.scoresMass ≠ ⊤) (s0 : P.scoresMass ≠ 0) (top : P.mass C e c ≠ ⊤) :
    Under (P.draw C e c).run (P.mass C e c * stay⁻¹ ^ #C) (partWeight C e c P μ) (29 * 2⁻¹ ^ 215) := by
  have st : stay ≠ 0 := fun z => by simpa [z] using flat.1.trans_eq z |>.not_gt (by norm_num)
  have b0 : ∑' y, pointMass P.I (P.σ * P.t) y ≠ 0 := fun z => by
    obtain ⟨K, hK⟩ := a0
    have := ENNReal.tsum_eq_zero.1 z (K, 0)
    rw [pointMass, if_pos hK] at this
    exact mul_ne_zero (ENNReal.div_ne_zero.2 ⟨(ENNReal.zpow_pos two_ne_zero ENNReal.ofNat_ne_top _).ne', ENNReal.ofNat_ne_top⟩)
      (ENNReal.ofReal_pos.2 (exp_pos _)).ne' this
  have c1 : (∏ l ∈ C, (e l).elim 1 (turnedMass ρ c P.σ P.t)) * stay⁻¹ ^ #C ≠ ⊤ := by
    refine ENNReal.mul_ne_top (fun z => top ?_) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 st))
    rw [Proposal.mass, z, ENNReal.mul_top (mul_ne_zero b0 s0), ENNReal.top_mul (ENNReal.ofReal_pos.2 (exp_pos _)).ne']
  have tw := under_twists C e c hρ hC fit hσ t0 t1
  let k (y : ℤ × Fin 128) (n : ℤ) (ω : Party ρ → Twist .spec) : PMF (Option ((Party ρ → Twist .spec) × ℤ)) :=
    if Provable C e ω c ∧ 0 ≤ P.σ * (point y + n - P.edge ρ) + if P.σ = 1 then most C e ω c else -least C e ω c then
      keep (P.t * ((P.σ * (point y + n - P.edge ρ) + if P.σ = 1 then most C e ω c else -least C e ω c : ℤ) * unit)) (ω, point y + n)
    else pure none
  have run : (P.draw C e c).run = andThen (some <$> weighted (pointMass P.I (P.σ * P.t))) fun y => andThen P.scores fun n =>
      andThen (every fun l => if l ∈ C then (e l).elim (pure none) (turned ρ c P.σ P.t) else some <$> Rotation.spec.twist) (k y n) := by
    simp only [Proposal.draw, run_bind]
    congr 1
  rw [run]
  refine ((((Under.whole a1).next a1 fun y => scores.next s1 fun n => tw.last c1 (k y n)).scale
    (.ofReal (exp (-(P.σ * P.t * (P.edge ρ * unit)))))).mono ?_).congr (by rw [Proposal.mass]; ring) fun ⟨ω, v⟩ => ?_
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
    have step (y) : (pointMass P.I (P.σ * P.t) y * ∑' n, μ n * weigh (P.σ * P.t) n * ∑' ω', tossed ρ .spec ω' *
        weigh P.t (if P.σ = 1 then most C e ω' c else -least C e ω' c) * k y n ω' (some (ω, v))) *
        .ofReal (exp (-(P.σ * P.t * (P.edge ρ * unit)))) =
        if Provable C e ω c ∧ 0 ≤ P.σ * (v - P.edge ρ) + if P.σ = 1 then most C e ω c else -least C e ω c then
          tossed ρ .spec ω * (pointMass P.I 0 y * μ (v - point y)) else 0 := by
      rw [tsum_eq_single (v - point y) fun n ne => by
        rw [ENNReal.tsum_eq_zero.2 fun ω' => by rw [z y n ω' fun q => ne (eq_sub_of_add_eq' (Prod.ext_iff.1 q).2), mul_zero], mul_zero],
        tsum_eq_single ω fun ω' ne => by rw [z y _ ω' fun q => ne (Prod.ext_iff.1 q).1, mul_zero]]
      simp only [k, add_sub_cancel]
      generalize (if P.σ = 1 then most C e ω c else -least C e ω c) = A
      split_ifs with q
      · have g : 0 ≤ P.t * ((P.σ * (v - P.edge ρ) + A : ℤ) * unit) := mul_nonneg t0 (mul_nonneg (Int.cast_nonneg q.2) Grid.unit_mem.1.le)
        rw [keep_apply, ind_pos rfl, one_mul, min_eq_left (ENNReal.ofReal_le_one.2 (exp_le_one_iff.2 (neg_nonpos.2 g)))]
        unfold pointMass weigh
        split_ifs
        · have r : ENNReal.ofReal (exp (P.σ * P.t * (point y * unit))) * .ofReal (exp (P.σ * P.t * ((v - point y : ℤ) * unit))) *
              .ofReal (exp (P.t * (A * unit))) * .ofReal (exp (-(P.t * ((P.σ * (v - P.edge ρ) + A : ℤ) * unit)))) *
              .ofReal (exp (-(P.σ * P.t * (P.edge ρ * unit)))) = .ofReal (exp (0 * (point y * unit))) := by
            simp only [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
            congr 2; push_cast; ring
          rw [← r]; ring
        · simp only [zero_mul, mul_zero]
      · rw [show (pure none : PMF (Option _)) (some (ω, v)) = 0 from PMF.pure_apply_of_ne _ _ (Option.some_ne_none _)]
        simp only [zero_mul, mul_zero]
    simp only [step]
    generalize (if P.σ = 1 then most C e ω c else -least C e ω c) = A
    split_ifs
    · rfl
    · exact tsum_zero

theorem under_round (hρ : ρ ∈ rows) {h : ℕ} (h0 : ρ.fewest ≤ h) (hm : h ≤ ρ.m) (hT : h + #C = ρ.T') (fit : ∀ l ∈ C, ∃ x ∈ e l, Sized ρ c x) :
    ∃ M ≤ ENNReal.ofReal (2 ^ 11 * (0.23 / 2 ^ 72)), Under (oneRound C e c h) M (weight C e c h) (29 * 2⁻¹ ^ 215) := by
  obtain ⟨t1, ms⟩ := masses ρ hρ
  obtain ⟨pts, sum⟩ := ms C h e c h0 hm hT fit
  have h7 := hm.trans (rowFacts hρ).m
  have T : ρ.T' ≤ ρ.fewest + 19 ∧ 1 ≤ ρ.chain := (by decide +kernel : ∀ ρ ∈ rows, ρ.T' ≤ ρ.fewest + 19 ∧ 1 ≤ ρ.chain) ρ hρ
  have h1 : 1 ≤ h := (Nat.le_add_left ..).trans h0
  have hC : #C ≤ 19 := by omega
  have top := ne_top_of_le_ne_top ENNReal.ofReal_ne_top sum
  have each (j) : (proposal ρ h j).mass C e c ≠ ⊤ := ne_top_of_le_ne_top top (single_le_sum (f := fun j => (proposal ρ h j).mass C e c)
    (fun _ _ => zero_le) (mem_univ j))
  have t0 : (0 : ℝ) ≤ tilt ρ := Nat.cast_nonneg _
  have l1 (s) : leaningMass ρ s ^ h ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have l0 (s) : leaningMass ρ s ^ h ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 (exp_pos _)).ne'
  have part (j : Fin 3) : Under ((proposal ρ h j).draw C e c).run ((proposal ρ h j).mass C e c * stay⁻¹ ^ #C)
      (partWeight C e c (proposal ρ h j) (![uncut ρ h, uncut ρ h, beyond ρ h] j)) (29 * 2⁻¹ ^ 215) := by
    fin_cases j
    · refine under_draw C e c hρ hC fit _ (.inl rfl) t0 t1 ?_ (pts 0) ⟨-1, by simp [proposal]⟩ (l1 _) (l0 _) (each 0)
      simpa [proposal] using under_added hρ h7 (s := tilt ρ) (by rwa [abs_of_nonneg t0])
    · refine under_draw C e c hρ hC fit _ (.inr rfl) t0 t1 ?_ (pts 1) ⟨ρ.chain, by simp [proposal]⟩ (l1 _) (l0 _) (each 1)
      simpa [proposal] using under_added hρ h7 (s := -tilt ρ) (by rwa [abs_neg, abs_of_nonneg t0])
    · refine under_draw C e c hρ hC fit _ (.inl rfl) le_rfl (by simp [proposal]) ?_ (pts 2) ⟨0, by simp [proposal]; omega⟩
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)) (mul_ne_zero (by simp; omega) (by simp)) (each 2)
      simpa [proposal, weigh] using (outsides ρ h h1).mono zero_le
  refine ⟨_, ?_, (Under.pick part top).congr rfl fun ⟨ω, v⟩ => ?_⟩
  · have a : stay⁻¹ ^ #C ≤ .ofReal (0.9999⁻¹ ^ 19) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      exact (pow_le_pow_right₀ (ENNReal.one_le_inv.2 flat.2.1) hC).trans (pow_le_pow_left' (ENNReal.inv_le_inv.2 flat.1) _)
    refine (mul_le_mul' sum a).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · simp only [Fin.sum_univ_three, partWeight, weight, lack, ← mul_add]
    congr 1
    have p0 : (0 ≤ 1 * (v - ρ.start) + most C e ω c) ↔ ρ.start - most C e ω c ≤ v := by omega
    have p1 : (0 ≤ -1 * (v - (ρ.start + Row.window - 1)) + -least C e ω c) ↔ v < ρ.start + Row.window - least C e ω c := by omega
    by_cases q : Provable C e ω c
    · simp only [proposal, Proposal.edge, Matrix.cons_val, q, true_and, if_true, show ¬ (-1 : ℤ) = 1 by norm_num, if_false, p0, p1]
      split_ifs <;> ring
    · simp [q]

end Glaze.Game.Heavy
