import Pingo.Scores.Statement
import Pingo.Relation.Main
import Glaze.Witness.Haar
import Common.Tools.Mean

/-! # Pingo: the premise on computed rotations can be met with no void string

The group of rotations is compact, so finitely many small cells cover it. Each cell of positive mass gets a number of strings
near its mass, a member near all its points, and the rounded matrix of this member. A uniform shift is added. -/
noncomputable section
namespace Pingo.Scores.Witness
open MeasureTheory ProbabilityTheory Finset Classical Glaze.Witness Pingo.Relation
open Common
open scoped ENNReal
variable {T W : Type} [MeasurableSpace T] {τ : Measure T}

/-- A uniform string names a value of a simple function, with nearly its due chance. -/
theorem strings {Y : Type} [IsProbabilityMeasure τ] (f : SimpleFunc T Y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (g : V → Y) (κ : V → Measure T), (∀ v, IsProbabilityMeasure (κ v)) ∧
      (∀ v, κ v (f ⁻¹' {g v})ᶜ = 0) ∧
      ∀ s, MeasurableSet s → mean (unif V) (fun v => κ v s) ≤ .ofReal (1 + δ) * τ s := by
  let J := {y ∈ f.range | τ (f ⁻¹' {y}) ≠ 0}
  let m (j : J) : ℝ := τ.real (f ⁻¹' {j.1})
  have ne (j : J) : τ (f ⁻¹' {j.1}) ≠ 0 := (mem_filter.1 j.2).2
  have m0 (j : J) : 0 < m j := ENNReal.toReal_pos (ne j) (measure_ne_top _ _)
  have part (s : Set T) (hs : MeasurableSet s) : ∑ j : J, τ (f ⁻¹' {j.1} ∩ s) = τ s := by
    have a := f.sum_range_measure_preimage_singleton (τ.restrict s)
    simp only [Measure.restrict_apply (f.measurableSet_fiber _), Measure.restrict_apply_univ] at a
    rw [sum_coe_sort J fun y => τ (f ⁻¹' {y} ∩ s), ← a]
    exact sum_filter_of_ne fun y _ h z => h (measure_mono_null Set.inter_subset_left z)
  have one : ∑ j, m j = 1 := by
    have := congrArg ENNReal.toReal (part _ MeasurableSet.univ)
    rwa [ENNReal.toReal_sum fun _ _ => measure_ne_top _ _, measure_univ, ENNReal.toReal_one, sum_congr rfl fun j _ => by
      rw [Set.inter_univ]] at this
  obtain ⟨M, hM⟩ := exists_nat_ge (∑ j, 1 / (δ * m j))
  have big (j : J) : 1 ≤ M * m j * δ := by
    have := (single_le_sum (f := fun j => 1 / (δ * m j)) (fun j _ => (one_div_pos.2 (mul_pos hδ (m0 j))).le) (mem_univ j)).trans hM
    rw [div_le_iff₀ (mul_pos hδ (m0 j))] at this
    linarith
  let n (j : J) : ℕ := ⌈M * m j⌉₊
  have N1 : (M : ℝ) ≤ (∑ j, n j : ℕ) := by
    rw [Nat.cast_sum, ← mul_one (M : ℝ), ← one, mul_sum]; exact sum_le_sum fun j _ => Nat.le_ceil _
  obtain ⟨j₀⟩ : Nonempty J := by
    by_contra c
    rw [not_nonempty_iff] at c
    simp at one
  have M0 : (0 : ℝ) < M := by
    by_contra c
    have := big j₀
    rw [le_antisymm (not_lt.1 c) M.cast_nonneg] at this
    norm_num at this
  have N0 : (0 : ℝ) < (∑ j, n j : ℕ) := M0.trans_le N1
  haveI : Nonempty (Σ j : J, Fin (n j)) := ⟨⟨j₀, ⟨0, Nat.ceil_pos.2 (mul_pos M0 (m0 j₀))⟩⟩⟩
  refine ⟨Σ j : J, Fin (n j), inferInstance, inferInstance, fun v => v.1.1, fun v => τ[|f ⁻¹' {v.1.1}],
    fun v => cond_isProbabilityMeasure (ne _), fun v => ?_, fun s hs => ?_⟩
  · rw [cond_apply (f.measurableSet_fiber _), Set.inter_compl_self, measure_empty, mul_zero]
  · rw [mean_unif, Fintype.sum_sigma, Fintype.card_sigma, ← part s hs, mul_sum, ENNReal.div_eq_inv_mul, mul_sum]
    refine sum_le_sum fun j _ => ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, cond_apply (f.measurableSet_fiber _), ← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [← ofReal_measureReal (μ := τ) (s := f ⁻¹' {j.1}), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (n j),
      ← ENNReal.ofReal_inv_of_pos N0, ← ENNReal.ofReal_inv_of_pos (m0 j), ← ENNReal.ofReal_mul (inv_pos.2 N0).le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a : (n j : ℝ) ≤ M * m j + 1 := (Nat.ceil_lt_add_one (mul_pos M0 (m0 j)).le).le
    have b := mul_le_mul_of_nonneg_right N1 (mul_pos (m0 j) (show 0 < 1 + δ by linarith)).le
    rw [inv_mul_eq_div, ← div_eq_mul_inv, div_div, div_le_iff₀ (mul_pos N0 (m0 j))]
    nlinarith [big j]

theorem lintegral_toMeasure {α : Type} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α)
    (g : α → ℝ≥0∞) : ∫⁻ a, g a ∂p.toMeasure = mean p g := by
  rw [lintegral_countable', mean]
  exact tsum_congr fun a => by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), mul_comm]

/-- The joint distribution of a uniform string and the reals behind it. -/
theorem joint [Fintype W] [Nonempty W] [MeasurableSpace W] [DiscreteMeasurableSpace W] (κ : W → Measure T)
    [∀ w, IsProbabilityMeasure (κ w)] :
    ∃ p : Measure (T × W), IsProbabilityMeasure p ∧ p.map Prod.snd = (unif W).toMeasure ∧
      ∀ s, MeasurableSet s → p s = mean (unif W) fun w => κ w {t | (t, w) ∈ s} := by
  have ap : ∀ s, MeasurableSet s → (Measure.sum fun w => unif W w • (κ w).map (·, w)) s =
      mean (unif W) fun w => κ w {t | (t, w) ∈ s} := fun s hs => by
    rw [Measure.sum_apply _ hs]
    exact tsum_congr fun w => by rw [Measure.smul_apply, Measure.map_apply measurable_prodMk_right hs]; rfl
  refine ⟨_, ⟨by rw [ap _ MeasurableSet.univ]; simp⟩, Measure.ext fun s hs => ?_, ap⟩
  rw [Measure.map_apply measurable_snd hs, ap _ (measurable_snd hs), PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hs]
  refine Eq.trans (mean_congr _ fun w _ => ?_) (mean_ind (unif W) (· ∈ s))
  by_cases h : w ∈ s <;> simp [ind, h]

theorem near_mono {a b : ℝ} {M O} (h : Near a M O) (hab : a ≤ b) : Near b M O := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg v))

theorem apply_eq {n : ℕ} (A : Glaze.Vec n →L[ℝ] Glaze.Vec n) (v : Glaze.Vec n) :
    (WithLp.toLp 2 fun i => ∑ t, A (EuclideanSpace.single t 1) i * v t) = A v := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  ext i
  simp [mul_comm]

/-- The rounded matrix of a rotation. -/
def matrixOf (A : Rot 257) (i t : Fin 257) : ℤ := round (2 ^ 24 * A.1 (EuclideanSpace.single t 1) i)

theorem near_matrixOf {A O : Rot 257} (h : dist A O ≤ 1 / 10 ^ 5) : Near near (matrixOf A) (Unitary.linearIsometryEquiv O) := by
  refine near_mono (Relation.rounded (1 / 2) (1 / 10 ^ 5) _ (fun i t => A.1 (EuclideanSpace.single t 1) i) _
    (fun i t => by rw [abs_sub_comm]; exact abs_sub_round _) fun v => ?_) (by norm_num [near])
  rw [apply_eq]
  exact ((A.1 - O.1).le_opNorm v).trans (mul_le_mul_of_nonneg_right ((dist_eq_norm A.1 O.1).symm.trans_le h) (norm_nonneg v))

theorem small_cells {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] {ε : ℝ}
    (hε : 0 < ε) : ∃ f : SimpleFunc X X, ∀ x, dist (f x) x ≤ ε := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun k => Metric.ball (TopologicalSpace.denseSeq X k) ε)
    (fun _ => Metric.isOpen_ball) fun x _ => by
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x hε
      exact Set.mem_iUnion.2 ⟨k, hk⟩
  refine ⟨SimpleFunc.nearestPt (TopologicalSpace.denseSeq X) (s.sup id), fun x => ?_⟩
  obtain ⟨k, hk, hx⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
  have := SimpleFunc.edist_nearestPt_le (TopologicalSpace.denseSeq X) x (le_sup (f := id) hk)
  rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at this
  exact this.trans (Metric.mem_ball'.1 hx).le

theorem met_of (S : Type) [Fintype S] [Nonempty S] (sh : S → ℤ) (hS : (unif S).map sh = shift) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ∃ tw : Twists, (∀ w, ¬ tw.void w) ∧ (∀ w, ∃ s, tw.shift w = sh s) ∧ Rotations tw (1 + δ) x := by
  obtain ⟨f, hf⟩ := small_cells (X := Rot 257) (show (0 : ℝ) < 1 / 10 ^ 5 by norm_num)
  obtain ⟨V, _, _, g, κ, _, on, le⟩ := strings (τ := haarRot 257) f hδ
  letI : MeasurableSpace (V × S) := ⊤
  haveI : DiscreteMeasurableSpace (V × S) := ⟨fun _ => trivial⟩
  obtain ⟨p, p1, p2, p3⟩ := joint fun w : V × S => κ w.1
  refine ⟨⟨V × S, fun w => sh w.2, fun w => Unitary.linearIsometryEquiv (g w.1), fun w => matrixOf (g w.1), fun _ => False⟩,
    fun _ => id, fun w => ⟨w.2, rfl⟩, fun w _ => near_matrixOf (by rw [dist_self]; norm_num), Rot 257, inferInstance,
    haarRot 257, fun t => Unitary.linearIsometryEquiv t, p,
    ⟨inferInstance, Glaze.forcedDirection 257 _ _ _ (haar_exists 257).2.1 (haar_exists 257).2.2, (haar_exists 257).2.2⟩, p1, p2, Measure.le_iff.2 fun s hs => ?_, ?_⟩
  · have m : Measurable (Prod.map id fun w : V × S => sh w.2 : Rot 257 × V × S → Rot 257 × ℤ) :=
      measurable_id.prodMap Measurable.of_discrete
    refine (Measure.map_apply m hs).trans_le ?_
    rw [p3 _ (m hs), Measure.smul_apply, Measure.prod_apply_symm hs, lintegral_toMeasure, ← hS, mean_map, smul_eq_mul,
      ← mean_mul, mean_unif_prod, mean_comm]
    exact mean_mono _ fun a _ => le_of_eq_of_le (by rfl) (le _ (measurable_prodMk_right hs))
  · have ms : MeasurableSet (⋃ w : V × S, (f ⁻¹' {g w.1})ᶜ ×ˢ {w}) :=
      .iUnion fun w => (f.measurableSet_fiber _).compl.prod (measurableSet_singleton w)
    refine (measure_mono fun y hy => ?_).trans (((p3 _ ms).trans ?_).trans_le zero_le)
    · refine Set.mem_iUnion.2 ⟨y.2, fun e => hy.2 (near_matrixOf ?_), rfl⟩
      exact (show f y.1 = g y.2.1 from e) ▸ hf y.1
    · refine ENNReal.tsum_eq_zero.2 fun w => mul_eq_zero_of_right _ (measure_mono_null (fun t ht => ?_) (on w.1))
      obtain ⟨w', a, b⟩ := Set.mem_iUnion.1 ht
      exact (show w = w' from b) ▸ a

/-- Some finite set of strings, none of them void and each with a shift in `[0, 2³²)`, meets the premise at the figures of Lemma R of proofs/glaze.md. -/
theorem rotations_met : ∃ tw : Twists, (∀ w, ¬ tw.void w) ∧ (∀ w, 0 ≤ tw.shift w ∧ tw.shift w < 2 ^ 32) ∧
    Rotations tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) := by
  obtain ⟨tw, a, b, c⟩ := met_of (Fin (ranks - 1 + 1)) (fun v => 0 + (v.val : ℤ)) rfl (Real.rpow_pos_of_pos two_pos (-21.5)) _
  refine ⟨tw, a, fun w => ?_, c⟩
  obtain ⟨s, e⟩ := b w
  have : s.val < 2 ^ 32 := s.2
  rw [e]; omega

end Pingo.Scores.Witness
