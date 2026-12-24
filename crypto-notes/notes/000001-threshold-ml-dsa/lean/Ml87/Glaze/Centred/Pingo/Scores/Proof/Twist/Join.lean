import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Pair
import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Laws
import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Stewart
import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Mirror
import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Tails
import Ml87.Glaze.Pingo.Scores.Proof.CheatersSpec
import Common.Threshold
import Ml87.Glaze.Common.Hardness
import Common.Oracle
import Ml87.Common.Dist
import Pingo.Coin.Statement.Rows
import Ml87.Glaze.Pingo.Relation.Proof.EquationsSpec
import Ml87.Glaze.Pingo.Relation.Proof.SoundSpec
import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Pingo.Folding.Prime
import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Pingo.Squares.Proof.ScanSpec
import Glaze.Statement.KeyCheck
import Ml87.Glaze.JointTest.Statement.Nonce
import Ml87.Glaze.Centred.JointTest.Statement.Steer
import Ml87.Glaze.Pingo.Scores.Proof.ShellsSpec
import Glaze.Statement.Latent
import Ml87.Glaze.JointTest.Statement.Mix
import Glaze.Statement.Attempt
import Ml87.Glaze.JointTest.Statement.Held
import Ml87.Glaze.Centred.JointTest.Statement.Core
import Ml87.Glaze.Pingo.Scores.Proof.Cheaters
import Ml87.Glaze.JointTest.Proof.Looks
import Ml87.Glaze.JointTest.Proof.NonceMatrix
import Ml87.Glaze.Centred.JointTest.Proof.SteerFit
import Ml87.Glaze.Common.Tools.RingConj
import Pingo.Coin.Proof.Log
import Ml87.Glaze.Centred.JointTest.Proof.Steering
import Ml87.Glaze.Common.Smoothing.Proof.Image
import Ml87.Glaze.Centred.Pingo.Scores.Proof.TwistSpec
import Ml87.Glaze.Centred.JointTest.Statement.Redraw
import Ml87.Glaze.Rime.Model.Functions
import Ml87.Glaze.Pingo.Squares.Proof.Rotation
import Ml87.Glaze.Pingo.Squares.Proof.Sizes
import Ml87.Glaze.Pingo.Squares.Proof.Tail
import Ml87.Glaze.Steps.Proof.Spectrum
import Ml87.Glaze.Pingo.Squares.Proof.Walk
import Pingo.Squares.Proof.Short
import Pingo.Squares.Proof.Long0
import Pingo.Squares.Proof.Long1
import Pingo.Squares.Proof.Long2
import Pingo.Squares.Proof.Long3
import Pingo.Squares.Proof.Long4
import Pingo.Squares.Proof.Long5
import Ml87.Glaze.JointTest.Proof.NonceMix
import Glaze.Proof.LatentAlgebra
import Ml87.Glaze.Centred.Pingo.Squares.Proof.Roots
-- A copy of `Glaze.Centred.Pingo.Scores.Proof.Twist.Join` at the constants of ML-DSA-87.
/-! # Lemma R from its parts -/
noncomputable section
namespace Pingo.Scores.Twist
open MeasureTheory ProbabilityTheory Real Finset Classical Glaze Glaze.Game.Spec Pingo.Scores.Proof
open Common hiding Vec
open scoped ENNReal RealInnerProductSpace

theorem indep_toMeasure {ι β : Type} [Fintype ι] [Countable β] [MeasurableSpace β] [DiscreteMeasurableSpace β] (p : ι → PMF β) :
    (indep p).toMeasure = Measure.pi fun i => (p i).toMeasure := Measure.ext_of_singleton fun x => by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), ← Set.univ_pi_singleton, Measure.pi_pi, indep_apply]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

theorem price : Factor := factor_of wordLaw idealLaw (rule_of pairErr)

/-- The reals behind kept words. -/
def behind : Measure (Fin 257 → Reals) := Measure.pi fun t => (base t)[|keptSet t]
/-- The reals under which the rotation is exact. -/
def free' : Measure (Fin 257 → Reals) := Measure.pi fun t => (base t)[|wide t]
def stream (ω : Fin 257 → Reals) : Stream := fun t => words (ω t)

instance (t : Fin 257) : IsProbabilityMeasure (base t)[|keptSet t] := cond_isProbabilityMeasure (price.1 t)
instance : IsProbabilityMeasure behind := by unfold behind; infer_instance

theorem measurable_stream : Measurable stream := Measurable.of_eval fun t => measurable_words.comp (measurable_pi_apply t)

theorem map_stream : behind.map stream = (indep kept).toMeasure := by
  rw [indep_toMeasure, ← funext fun t => keptLaw t (price.1 t)]
  haveI := fun t => (Measure.isProbabilityMeasure_map_iff (μ := (base t)[|keptSet t]) measurable_words.aemeasurable).2 inferInstance
  exact Measure.pi_map_pi fun _ => measurable_words.aemeasurable

theorem ae_kept : ∀ᵐ ω ∂behind, ∀ t, InUnit (ω t) ∧ ω t ∈ keptSet t := ae_all_iff.2 fun t =>
  (measurePreserving_eval (fun t => (base t)[|keptSet t]) t).quasiMeasurePreserving.ae
    (Filter.Eventually.and (cond_absolutelyContinuous.ae_le (ae_inUnit t)) (ae_cond_mem (measurable_words (MeasurableSet.of_discrete (s := {w | Kept t w})))))

theorem behind_le {s t : Set (Fin 257 → Reals)} {n : ℕ} (h : ∀ ω, (∀ t, InUnit (ω t) ∧ ω t ∈ keptSet t) → ω ∈ s → ω ∈ t)
    (ht : Measure.pi base t ≤ 2⁻¹ ^ (n + 3)) : behind s ≤ 2⁻¹ ^ n := by
  refine (measure_mono_ae (ae_kept.mono h)).trans ((price.2.2 t).trans ?_)
  rw [Measure.smul_apply, smul_eq_mul]
  refine (mul_le_mul_right ht _).trans_eq ?_
  rw [pow_add, mul_left_comm, show (8 : ℝ≥0∞) = 2 ^ 3 by norm_num, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_pow, mul_one]

theorem foldr_near {n : ℕ} {ι : Type} (A B : ι → Vec n ≃ₗᵢ[ℝ] Vec n) (D : Vec n ≃ₗᵢ[ℝ] Vec n) (e : ι → ℝ)
    (h : ∀ t v, ‖A t v - B t v‖ ≤ e t * ‖v‖) (v : Vec n) : ∀ l : List ι,
    ‖l.foldr (fun t O => O.trans (A t)) D v - l.foldr (fun t O => O.trans (B t)) D v‖ ≤ (l.map e).sum * ‖v‖
  | [] => by simp
  | t :: l => by
    rw [List.foldr_cons, List.foldr_cons, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, List.map_cons,
      List.sum_cons, add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (B t (l.foldr (fun t O => O.trans (A t)) D v)) _).trans (add_le_add ?_ ?_)
    · exact (h t _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    · rw [← map_sub, LinearIsometryEquiv.norm_map]; exact foldr_near A B D e h v l

theorem sum_inv_sqrt : ∀ n : ℕ, ∑ k ∈ range n, 1 / √(k + 1 : ℕ) ≤ 2 * √n
  | 0 => by simp
  | n + 1 => by
    have p : 0 < √(n + 1 : ℕ) := sqrt_pos.2 (by positivity)
    have a := sq_sqrt (show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity)
    have b := sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    rw [sum_range_succ]
    refine (add_le_add_left (sum_inv_sqrt n) _).trans ?_
    rw [← le_sub_iff_add_le', div_le_iff₀ p]
    push_cast at *
    nlinarith [sq_nonneg (√(n + 1) - √n)]

theorem sum_fixed : ∑ t : Fin 257, (6.05 + 2.83 / √(len t)) / 2 ^ 29 ≤ 3.1 / 10 ^ 6 := by
  have s : ∑ t : Fin 257, 1 / √(len t) ≤ 32.1 := by
    rw [show ∑ t : Fin 257, 1 / √(len t) = ∑ k ∈ range 257, 1 / √(k + 1 : ℕ) by
      rw [← sum_range_reflect, ← Fin.sum_univ_eq_sum_range fun k => 1 / √(257 - 1 - k + 1 : ℕ)]
      exact sum_congr rfl fun t _ => by rw [len, show 257 - 1 - t.val + 1 = 257 - t.val by omega]]
    have : √(257 : ℕ) ≤ 16.05 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith [sum_inv_sqrt 257]
  simp only [← mul_one_div (2.83 : ℝ)]
  rw [← sum_div, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_le_iff₀ (by positivity)]
  push_cast; linarith

theorem computed_eq (ω : Fin 257 → Reals) : computed ω = vectors (stream ω) := rfl

theorem turn_near : behind {ω | ∃ v, 2⁻¹ ^ 17 * ‖v‖ < ‖(vectors (stream ω)).turn v - rot ω v‖} ≤ 2⁻¹ ^ 170 := by
  refine behind_le (fun ω h ⟨v, hv⟩ => ?_) (nearZero_of wordLaw)
  by_contra c
  rw [← computed_eq, Squares.Vectors.turn, rot] at hv
  have a := foldr_near _ _ (.piLpCongrRight 2 fun t => if (computed ω).sign t = 1 then .neg ℝ else .refl ℝ ℝ) _
    (fun t => mirrorErr_of pairErr ω t (h t).1 (h t).2) v (List.finRange 257)
  rw [← Fin.sum_univ_def, sum_add_distrib] at a
  have b : ∑ t, weight t (ω t) ≤ 4.5 / 10 ^ 6 := not_lt.1 c
  have z : ∑ t, weight t (ω t) + ∑ t : Fin 257, (6.05 + 2.83 / √(len t)) / 2 ^ 29 ≤ 2⁻¹ ^ 17 :=
    (add_le_add b sum_fixed).trans (by norm_num)
  generalize List.finRange 257 = l at a hv
  exact hv.not_ge (a.trans (mul_le_mul_of_nonneg_right z (norm_nonneg v)))

theorem square_le {ω : Fin 257 → Reals} (h : ∀ t, InUnit (ω t) ∧ ω t ∈ keptSet t) :
    ((∑ t, (computed ω).square t : ℤ) : ℝ) / 2 ^ 56 ≤ ∑ t, ∑ j with 2 * j.val < len t, ray (ω t j) ^ 2 + 1 := by
  have a : ∀ t, ((computed ω).square t : ℝ) / 2 ^ 56 ≤ ∑ j with 2 * j.val < len t, ray (ω t j) ^ 2 + 1 / 300 := fun t => by
    have := (rule_of pairErr t _ (h t).1).2.2 (h t).2.1
    simpa only [Squares.Vectors.square, part_eq, Int.cast_sum, Int.cast_pow] using this
  rw [Int.cast_sum, sum_div]
  refine (sum_le_sum fun t _ => a t).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem void_le : behind {ω | (computed ω).Void} ≤ 2⁻¹ ^ 180 := by
  refine behind_le (fun ω h v => ?_) (largeSum_of wordLaw)
  have a := square_le h
  have b : (37600 * 2 ^ 56 : ℝ) ≤ (∑ t, (computed ω).square t : ℤ) := by exact_mod_cast v
  rw [div_le_iff₀ (by positivity)] at a
  show (37599 : ℝ) ≤ _
  nlinarith

theorem exact_rot : Exact _ free' rot := rotExact_of wordLaw idealLaw

theorem law_eq (s : Set Stream) : (indep kept).toOuterMeasure s = behind (stream ⁻¹' s) := by
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete, ← map_stream,
    Measure.map_apply measurable_stream MeasurableSet.of_discrete]

theorem rareVoid : VoidIsRare := (law_eq _).trans_le void_le

/-! ## The printed strings -/

theorem some_kept : Nonempty KeptWords := by
  obtain ⟨ω, h⟩ := ae_kept.exists
  exact ⟨stream ω, fun t => (h t).2⟩

theorem long_of {ω : Stream} (h : ∀ t, Kept t (ω t)) : (vectors ω).Long := fun t => (h t).2.trans_eq (by
  refine congrArg (4 * ·) (sum_congr rfl fun i _ => congrArg (· ^ 2) ?_)
  rw [Squares.Vectors.part]
  split_ifs with c
  exacts [rfl, if_neg c])

theorem given_flat {α : Type} {p : PMF α} {A B : α → Prop} {c : ℝ≥0∞} (h : ∀ x, p x = if A x then c else 0) {x₀ : α} (a : A x₀)
    (b : B x₀) : ∃ c', ∀ x, given p B x = if A x ∧ B x then c' else 0 := by
  have c0 : c ≠ 0 := fun z => by
    obtain ⟨x, hx⟩ := p.support_nonempty
    exact hx (by rw [h, z, ite_self])
  have e : p.toOuterMeasure {x | B x} ≠ 0 := fun z =>
    Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 z) (show p x₀ ≠ 0 by rwa [h, if_pos a]) b
  refine ⟨c * (p.toOuterMeasure {x | B x})⁻¹, fun x => ?_⟩
  rw [given_apply e, h]
  by_cases a : A x <;> by_cases b : B x <;> simp [a, b]

theorem kept_flat (t : Fin 257) : ∃ c, ∀ w, kept t w = if Kept t w then c else 0 := by
  obtain ⟨ω, h⟩ := some_kept
  obtain ⟨c, hc⟩ := given_flat (p := Common.unif Words) (A := fun _ => True) (B := fun x => 2 ^ 28 ≤ x.1.val)
    (fun x => (unif_apply x).trans (if_pos trivial).symm) trivial ((h t).1 0)
  obtain ⟨c', hc'⟩ := given_flat (p := each 129 fun _ => given (Common.unif Words) fun x => 2 ^ 28 ≤ x.1.val)
    (A := fun w => ∀ j, 2 ^ 28 ≤ (w j).1.val) (B := fun w => (257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, vector t w i ^ 2)
    (c := c ^ 129) (fun w => by
      rw [each_apply]
      split_ifs with a
      · rw [prod_congr rfl fun j _ => (hc _).trans (if_pos ⟨trivial, a j⟩), prod_const, card_univ, Fintype.card_fin]
      · obtain ⟨j, hj⟩ := not_forall.1 a
        exact prod_eq_zero (mem_univ j) ((hc _).trans (if_neg fun b => hj b.2))) (h t).1 (h t).2
  exact ⟨c', fun w => (hc' w).trans (by by_cases k : Kept t w; exacts [(if_pos k).trans (if_pos k).symm, (if_neg k).trans (if_neg k).symm])⟩

theorem indep_flat : ∃ c, ∀ ω : Stream, indep kept ω = if ∀ t, Kept t (ω t) then c else 0 := by
  choose c hc using kept_flat
  refine ⟨∏ t, c t, fun ω => ?_⟩
  rw [indep_apply]
  split_ifs with a
  · exact prod_congr rfl fun t _ => (hc t _).trans (if_pos (a t))
  · obtain ⟨t, ht⟩ := not_forall.1 a
    exact prod_eq_zero (mem_univ t) ((hc t _).trans (if_neg ht))

theorem two_rpow : (2⁻¹ : ℝ≥0∞) ^ 170 + 2⁻¹ ^ 180 ≤ .ofReal (2 ^ (-169.9 : ℝ)) := by
  have a : (2⁻¹ : ℝ) ^ 170 + 2⁻¹ ^ 180 ≤ 2 ^ (-169.9 : ℝ) := by
    have b : (1.05 : ℝ) ≤ 2 ^ (0.1 : ℝ) := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (by
      rw [← rpow_natCast ((2 : ℝ) ^ (0.1 : ℝ)), ← rpow_mul zero_le_two]; norm_num)
    rw [show (-169.9 : ℝ) = 0.1 + -(170 : ℕ) by norm_num, rpow_add two_pos, rpow_neg zero_le_two, rpow_natCast, ← inv_pow,
      show (180 : ℕ) = 10 + 170 from rfl, pow_add]
    nlinarith [pow_pos (show (0 : ℝ) < 2⁻¹ by norm_num) 170]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal a)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem squares_le {ω : Stream} (h : ∀ t, Kept t (ω t)) : ∑ t, (vectors ω).square t ≤ 2 ^ 20 * 2 ^ 56 := by
  let u : Fin 257 → Reals := fun t j => ((ω t j).1.val / 2 ^ 64, (ω t j).2.val / 2 ^ 64)
  have d : ∀ x : Fin (2 ^ 64), (x.val / 2 ^ 64 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ Fin.ofNat (2 ^ 64) ⌊2 ^ 64 * (x.val / 2 ^ 64 : ℝ)⌋₊ = x :=
    fun x => ⟨⟨by positivity, by rw [div_lt_one (by positivity), two_pow_cast]; exact Nat.cast_lt.2 x.2⟩, by
      rw [mul_div_cancel₀ _ (by positivity), Nat.floor_natCast]; exact Fin.ext (Nat.mod_eq_of_lt x.2)⟩
  have e : stream u = ω := funext fun t => funext fun j => Prod.ext (d _).2 (d _).2
  have a := square_le (ω := u) fun t => ⟨fun j => ⟨(d _).1, (d _).1⟩, show Kept t (stream u t) from e ▸ h t⟩
  have r : ∀ t j, ray (u t j) ^ 2 ≤ 50 := fun t j => by
    have x : (2 ^ 28 : ℝ) ≤ (ω t j).1.val := by exact_mod_cast (h t).1 j
    have l : log (2⁻¹ ^ 36) ≤ log (u t j).1 := log_le_log (by positivity) (by
      show _ ≤ _ / _
      rw [le_div_iff₀ (by positivity)]; linarith [show (2⁻¹ : ℝ) ^ 36 * 2 ^ 64 = 2 ^ 28 by norm_num])
    rw [log_pow, log_inv] at l
    rw [ray, sq_sqrt', max_le_iff]
    exact ⟨by push_cast at l; linarith [log_two_lt_d9], by norm_num⟩
  have s : ∑ t, ∑ j with 2 * j.val < len t, ray (u t j) ^ 2 ≤ 16641 * 50 := by
    refine (sum_le_sum fun t _ => sum_le_card_nsmul _ _ _ fun j _ => r t j).trans_eq ?_
    simp only [nsmul_eq_mul, card_read_chernoff]
    rw [← sum_mul, ← Nat.cast_sum, pairs_sum]; norm_num
  rw [show computed u = vectors ω from congrArg vectors e, div_le_iff₀ (by positivity)] at a
  have : ((∑ t, (vectors ω).square t : ℤ) : ℝ) ≤ 2 ^ 20 * 2 ^ 56 := a.trans (by nlinarith)
  exact_mod_cast this

/-! ## Glaze's form of the lemma -/

theorem mean_eq (ω : Stream) (y : Vec 257) : Game.Rotation.spec.mean ω y = Squares.Vectors.act (vectors ω).column y := by
  have p : ∀ t i, (vectors ω).part t i = vector t (ω t) i := fun t i => by
    rw [Squares.Vectors.part]
    split_ifs with c
    exacts [rfl, (if_neg c).symm]
  have m : ∀ t i, (vectors ω).mirror t i = mirror ω t i := fun t i => by
    simp only [Squares.Vectors.mirror, Squares.Vectors.square, p]; rfl
  have r : ∀ t col, (vectors ω).reflect t col = reflect ω t col := fun t col => funext fun i => by
    simp only [Squares.Vectors.reflect, Squares.Vectors.eighth, reflect, m]
    congr 4; ring
  have c : (vectors ω).column = column ω := funext fun j => by
    rw [Squares.Vectors.column, column]; simp only [r]; rfl
  rw [← Squares.Vectors.act_eq, c]; rfl

theorem exact_eq (ω : Stream) : Game.Rotation.spec.exact ω = (vectors ω).turn := by
  have p : ∀ t i, (vectors ω).part t i = vector t (ω t) i := fun t i => by
    rw [Squares.Vectors.part]
    split_ifs with c
    exacts [rfl, (if_neg c).symm]
  have m : ∀ t, (vectors ω).mirror t = mirror ω t := fun t => funext fun i => by
    simp only [Squares.Vectors.mirror, Squares.Vectors.square, p]; rfl
  show Game.Spec.exact ω = _
  rw [Squares.Vectors.turn, Game.Spec.exact]; simp only [m]; rfl

theorem cosine_of {T : Type} [MeasurableSpace T] {τ : Measure T} {O : T → Vec 257 ≃ₗᵢ[ℝ] Vec 257} (h : Exact T τ O) {k a : Vec 257}
    (hk : ‖k‖ = 1) (ha : ‖a‖ = 1) : MeasurePreserving (fun t => -⟪k, O t a⟫) τ (projLaw 256 1) :=
  haveI := h.1
  preserving_cosine (n := 256) h.2.1 h.2.2 hk ha

theorem specNearHaar : Game.SpecNearHaar := by
  have sup : ∀ ω ∈ (indep kept).support, ∀ t, Kept t (ω t) := fun ω h => by
    obtain ⟨c, hc⟩ := indep_flat
    by_contra n; exact h ((hc ω).trans (if_neg n))
  have near : ∀ ω, (∀ t, Kept t (ω t)) → ¬ (vectors ω).Void → ∀ y,
      ‖Game.Rotation.spec.mean ω y - (vectors ω).turn y‖ ≤ 2 ^ (-16.2 : ℝ) * ‖y‖ := fun ω h v y => by
    rw [mean_eq, ← Squares.Vectors.act_eq]; exact Squares.matrixNear _ (long_of h) v y
  have cast : ∀ x : ℝ, ENNReal.ofReal (2 ^ x) = 2 ^ x := fun x => by
    rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  refine ⟨fun ω h y => ?_, ?_, fun k a hk ha x => ?_⟩
  · have b := (vectors ω).column_near (S := 2 ^ 20 * 2 ^ 56) (c := 0.1778 / 2 ^ 28) (by exact_mod_cast squares_le (sup ω h))
      (by positivity) y
    refine (congrArg norm (mean_eq ω y)).trans_le ?_
    refine (norm_le_norm_add_norm_sub' _ ((vectors ω).along (vectors ω).eighth (List.finRange 257) y)).trans ?_
    rw [LinearIsometryEquiv.norm_map, add_mul, one_mul]
    exact add_le_add_right (b.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg y))) _
  · refine le_trans ?_ (rareVoid.trans (le_add_self.trans (two_rpow.trans_eq (cast _))))
    refine PMF.toOuterMeasure_mono (indep kept) (t := {ω | (vectors ω).Void}) fun ω hω => ?_
    obtain ⟨⟨y, hy⟩, h⟩ := hω
    by_contra v
    rw [show Game.Rotation.spec.exact ω = _ from exact_eq ω] at hy
    exact hy.not_ge (near ω (sup ω h) v y)
  · have pc := cosine_of exact_rot (k := -k) (by rwa [norm_neg]) ha
    set z := x - 2.1 / 10 ^ 5
    have sub : ∀ ω, (∀ t, InUnit (ω t) ∧ ω t ∈ keptSet t) → x ≤ ⟪k, Game.Rotation.spec.mean (stream ω) a⟫ →
        ω ∈ ((fun t => -⟪-k, rot t a⟫) ⁻¹' Set.Ici z) ∪ ({ω | ∃ v, 2⁻¹ ^ 17 * ‖v‖ < ‖(vectors (stream ω)).turn v - rot ω v‖} ∪
          {ω | (vectors (stream ω)).Void}) := fun ω h hx => by
      by_contra n
      have n1 : ¬ z ≤ -⟪-k, rot ω a⟫ := fun c => n (.inl c)
      have d1 := near (stream ω) (fun t => (h t).2) (fun c => n (.inr (.inr c))) a
      have d2 : ‖(vectors (stream ω)).turn a - rot ω a‖ ≤ 2⁻¹ ^ 17 * ‖a‖ := not_lt.1 fun c => n (.inr (.inl ⟨a, c⟩))
      rw [inner_neg_left, neg_neg, not_le] at n1
      have d := (norm_sub_le_norm_sub_add_norm_sub (Game.Rotation.spec.mean (stream ω) a) ((vectors (stream ω)).turn a)
        (rot ω a)).trans (add_le_add d1 d2)
      have i := (le_abs_self _).trans (abs_real_inner_le_norm k (Game.Rotation.spec.mean (stream ω) a - rot ω a))
      have e : (2 : ℝ) ^ (-16.2 : ℝ) ≤ 1.33 / 10 ^ 5 := le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) (by
        rw [← rpow_natCast ((2 : ℝ) ^ (-16.2 : ℝ)), ← rpow_mul zero_le_two, show (-16.2 * (5 : ℕ) : ℝ) = -(81 : ℕ) by norm_num,
          rpow_neg zero_le_two, rpow_natCast]; norm_num)
      rw [inner_sub_right, hk, one_mul] at i
      rw [ha] at d
      simp only [z] at n1
      norm_num at n1 d e; linarith
    refine (law_eq _).trans_le ((measure_mono_ae (ae_kept.mono sub)).trans ((measure_union_le _ _).trans (add_le_add ?_
      ((measure_union_le _ _).trans ((add_le_add turn_near void_le).trans (two_rpow.trans_eq (cast _)))))))
    refine (price.2.1 _).trans_eq ?_
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, cast]
    exact congrArg _ (pc.measure_preimage measurableSet_Ici.nullMeasurableSet)

end Pingo.Scores.Twist
