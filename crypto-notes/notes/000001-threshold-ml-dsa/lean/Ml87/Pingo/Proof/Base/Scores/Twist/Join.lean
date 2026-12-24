import Ml87.Glaze.Pingo.Scores.Proof.Twist.Join
import Ml87.Pingo.Proof.Base.Scores.Rotations
import Ml87.Pingo.Statement.Base.Family
-- A copy of `Pingo.Scores.Proof.Twist.Join`, cut to what is used here.
/-! # Lemma R of proofs/glaze.md from its parts -/
noncomputable section
namespace Pingo.Scores.Twist
open MeasureTheory ProbabilityTheory Real Finset Classical Glaze Glaze.Game.Spec Pingo.Scores.Proof
open Common hiding Vec
open scoped ENNReal RealInnerProductSpace

theorem map_flat {α : Type} {P : α → Prop} [Fintype {a // P a}] [Nonempty {a // P a}] {p : PMF α} {c : ℝ≥0∞}
    (h : ∀ a, p a = if P a then c else 0) :
    p.map (fun a => if k : P a then ⟨a, k⟩ else Classical.arbitrary {a // P a}) = Common.unif {a // P a} := by
  have e : ∀ b : {a // P a}, p.map (fun a => if k : P a then ⟨a, k⟩ else Classical.arbitrary {a // P a}) b = c := fun b => by
    rw [PMF.map_apply, tsum_eq_single b.1 fun a ne => ?_, dif_pos b.2, if_pos rfl, h, if_pos b.2]
    by_cases k : P a
    · exact if_neg fun e => ne (by rw [e, dif_pos k])
    · rw [h, if_neg k, ite_self]
  have one := (p.map fun a => if k : P a then ⟨a, k⟩ else Classical.arbitrary {a // P a}).tsum_coe
  simp only [e, tsum_fintype, sum_const, card_univ, nsmul_eq_mul] at one
  ext b; rw [e, unif_apply, ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans one)]

theorem low_bits : (Common.unif (Fin (2 ^ 64))).map (fun a => ((a.val % 2 ^ 32 : ℕ) : ℤ)) = shift := ext_mean fun g => by
  let e : Fin (2 ^ 32) × Fin (2 ^ 32) ≃ Fin (2 ^ 64) := finProdFinEquiv.trans (finCongr (by norm_num))
  rw [mean_map, ← mean_unif_congr e, mean_unif_prod, shift, interval, mean_map']
  refine (mean_congr _ fun a _ => ?_).trans (mean_const _ _)
  refine Eq.trans (mean_congr _ fun b _ => ?_) (mean_unif_congr (finCongr (show 2 ^ 32 = ranks - 1 + 1 by norm_num [ranks])) _)
  have : (e (a, b)).val % 2 ^ 32 = b.val := by
    show (b.val + 2 ^ 32 * a.val) % 2 ^ 32 = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
  rw [this, zero_add]; rfl

/-- The distance of the integer matrix from the exact rotation. -/
def close : ℝ := 21 / 10 ^ 6
theorem rounded_near (η ε : ℝ) (M : Fin 257 → Fin 257 → ℤ) (A : Fin 257 → Fin 257 → ℝ) (O : Vec 257 ≃ₗᵢ[ℝ] Vec 257)
    (hM : ∀ i t, |M i t - 2 ^ 24 * A i t| ≤ η) (hA : ∀ v : Vec 257, ‖(WithLp.toLp 2 fun i => ∑ t, A i t * v t) - O v‖ ≤ ε * ‖v‖) :
    Relation.Near (257 * η / 2 ^ 24 + ε) M O := fun v => by
  have η0 : 0 ≤ η := (abs_nonneg _).trans (hM 0 0)
  let d : Vec 257 := WithLp.toLp 2 fun i => ∑ t, ((M i t : ℝ) / 2 ^ 24 - A i t) * v t
  have hd : ‖d‖ ≤ 257 * η / 2 ^ 24 * ‖v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
    have row (i) : d i ^ 2 ≤ 257 * (η / 2 ^ 24) ^ 2 * ∑ t, v t ^ 2 := by
      refine (sum_mul_sq_le_sq_mul_sq univ (fun t => (M i t : ℝ) / 2 ^ 24 - A i t) fun t => v t).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      refine (sum_le_card_nsmul _ _ ((η / 2 ^ 24) ^ 2) fun t _ => sq_le_sq' ?_ ?_).trans (by simp)
      · linarith [(abs_le.1 (hM i t)).1]
      · linarith [(abs_le.1 (hM i t)).2]
    refine (sum_le_card_nsmul _ _ _ fun i _ => row i).trans_eq ?_
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have e : (WithLp.toLp 2 fun i => ∑ t, (M i t : ℝ) / 2 ^ 24 * v t : Vec 257) - O v =
      d + ((WithLp.toLp 2 fun i => ∑ t, A i t * v t) - O v) := by
    ext i
    simp only [d, PiLp.sub_apply, PiLp.add_apply, sub_mul, sum_sub_distrib]
    ring
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hd (hA v))
theorem matrix_close (T : Squares.Vectors) (hl : T.Long) (hv : ¬ T.Void) : Relation.Near close T.matrix T.turn := fun v => by
  have p : (2 : ℝ) ^ (-16.2 : ℝ) ≤ 133 / 10 ^ 7 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul (by norm_num), show (-16.2 : ℝ) * (5 : ℕ) = ((-81 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
    norm_num
  refine (rounded_near (1 / 2) _ T.matrix (fun i j => (T.column j i : ℝ) / 2 ^ 40) T.turn (fun i j => ?_) (Squares.matrixNear T hl hv) v).trans
    (mul_le_mul_of_nonneg_right (by unfold close; linarith) (norm_nonneg v))
  have h1 : ((2 ^ 16 * T.matrix i j : ℤ) : ℝ) ≤ (T.column j i + 2 ^ 15 : ℤ) := by
    exact_mod_cast (by unfold Squares.Vectors.matrix; omega : 2 ^ 16 * T.matrix i j ≤ T.column j i + 2 ^ 15)
  have h2 : ((T.column j i - 2 ^ 15 : ℤ) : ℝ) ≤ (2 ^ 16 * T.matrix i j : ℤ) := by
    exact_mod_cast (by unfold Squares.Vectors.matrix; omega : T.column j i - 2 ^ 15 ≤ 2 ^ 16 * T.matrix i j)
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith

theorem near_of {M : Fin 257 → Fin 257 → ℤ} {O O' : Vec 257 ≃ₗᵢ[ℝ] Vec 257} (h : Relation.Near close M O)
    (h' : ∀ v, ‖O v - O' v‖ ≤ 2⁻¹ ^ 17 * ‖v‖) : Relation.Near Relation.near M O' := fun v =>
  (norm_sub_le_norm_sub_add_norm_sub _ (O v) _).trans ((add_le_add (h v) (h' v)).trans (by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num [close, Relation.near]) (norm_nonneg v)))

theorem measurable_top {X A B : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B] [Countable A] [Countable B]
    [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B] {g : X → A × B} (h : Measurable g) : @Measurable X (A × B) _ ⊤ g :=
  fun _ _ => h MeasurableSet.of_discrete

theorem unif_inst {α : Type} [Nonempty α] (i j : Fintype α) : @Common.unif α i _ = @Common.unif α j _ := by
  rw [Subsingleton.elim i j]

theorem printed' : Printed := by
  refine ⟨some_kept, fun {_} => ?_⟩
  have fit (w : printed.W) (v : ¬ printed.void w) : Relation.Near close (printed.matrix w) (printed.turn w) := matrix_close _ (long_of w.2.2) v
  refine ⟨fun w v => near_of (fit w v) fun x => by rw [sub_self, norm_zero]; positivity, ?_⟩
  letI : Fintype KeptWords := .ofFinite _
  obtain ⟨c, hc⟩ := indep_flat
  obtain ⟨K, hK, hK'⟩ : ∃ K : Stream → KeptWords, (indep kept).map K = Common.unif KeptWords ∧
      ∀ ω, (∀ t, Kept t (ω t)) → (K ω).1 = ω := ⟨_, map_flat (P := fun ω : Stream => ∀ t, Kept t (ω t)) (c := c) fun ω => by
        rw [hc]; by_cases k : ∀ t, Kept t (ω t)
        exacts [(if_pos k).trans (if_pos k).symm, (if_neg k).trans (if_neg k).symm], fun ω k => by rw [dif_pos k]⟩
  let f (y : (Fin 257 → Reals) × Fin (2 ^ 64)) : printed.W := (y.2, K (stream y.1))
  have mK' : Measurable K := Measurable.of_discrete
  have mf' : Measurable fun y : (Fin 257 → Reals) × Fin (2 ^ 64) => (y.2, K (stream y.1)) :=
    measurable_snd.prodMk (mK'.comp (measurable_stream.comp measurable_fst))
  have mf : Measurable f := measurable_top mf'
  have m : Measurable fun y : (Fin 257 → Reals) × Fin (2 ^ 64) => (y.1, f y) := measurable_fst.prodMk mf
  set U := (Common.unif (Fin (2 ^ 64))).toMeasure
  have ms : Measurable (Prod.map id printed.shift : (Fin 257 → Reals) × printed.W → _ × ℤ) :=
    measurable_id.prodMap Measurable.of_discrete
  refine ⟨_, inferInstance, free', rot, (behind.prod U).map fun y => (y.1, f y), exact_rot,
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_snd m]
    refine Measure.ext_of_lintegral _ fun g _ => ?_
    have mg : Measurable fun y => g (f y) := (Measurable.of_discrete (f := g)).comp mf
    rw [lintegral_map Measurable.of_discrete (measurable_snd.comp m), lintegral_toMeasure]
    refine (lintegral_prod_symm (fun y => g (f y)) mg.aemeasurable).trans ?_
    rw [lintegral_toMeasure]
    refine Eq.trans (mean_congr _ fun a _ => ?_) ((mean_unif_prod (α := Fin (2 ^ 64)) (β := KeptWords) g).symm.trans
      (congrArg (mean · g) (unif_inst _ _)))
    rw [← hK, mean_map, ← lintegral_toMeasure, ← map_stream, lintegral_map Measurable.of_discrete measurable_stream]
  · rw [Measure.map_map ms m]
    have e : (behind.prod U).map (Prod.map id fun a : Fin (2 ^ 64) => ((a.val % 2 ^ 32 : ℕ) : ℤ)) = behind.prod shift.toMeasure := by
      rw [← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
        PMF.toMeasure_map _ _ Measurable.of_discrete, low_bits]
    refine e.trans_le (Measure.le_iff.2 fun s hs => ?_)
    haveI := exact_rot.1
    rw [Measure.smul_apply, Measure.prod_apply hs, Measure.prod_apply hs, smul_eq_mul, ← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono' price.2.1 le_rfl
  · set S := toMeasurable behind {ω | ¬ (∀ t, InUnit (ω t) ∧ ω t ∈ keptSet t) ∨
      ∃ v, 2⁻¹ ^ 17 * ‖v‖ < ‖(vectors (stream ω)).turn v - rot ω v‖}
    have mS : MeasurableSet ({y : (Fin 257 → Reals) × printed.W | stream y.1 = y.2.2.1}ᶜ ∪ Prod.fst ⁻¹' S) :=
      (measurableSet_eq_fun (measurable_stream.comp measurable_fst) ((Measurable.of_discrete
        (f := fun w : printed.W => w.2.1)).comp measurable_snd)).compl.union (measurable_fst (measurableSet_toMeasurable _ _))
    refine (measure_mono fun y hy => ?_).trans ((Measure.map_apply m mS).trans_le ((measure_mono (t := Prod.fst ⁻¹' S)
      fun y hy => ?_).trans ?_))
    · by_cases e : stream y.1 = y.2.2.1
      swap; · exact .inl e
      refine .inr (subset_toMeasurable _ _ (.inr ?_))
      by_contra n
      refine hy.2 (near_of (fit y.2 hy.1) fun v => ?_)
      show ‖(vectors y.2.2.1).turn v - _‖ ≤ _
      rw [← e]; exact not_lt.1 fun l => n ⟨v, l⟩
    · refine hy.elim (fun n => subset_toMeasurable _ _ (.inl fun k => n ?_)) id
      exact (hK' _ fun t => (k t).2).symm
    · rw [measurePreserving_fst.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet, measure_toMeasurable]
      exact (measure_union_le _ _).trans ((add_le_add (le_of_eq ae_kept) turn_near).trans
        ((zero_add _).trans_le (le_self_add.trans two_rpow)))

end Pingo.Scores.Twist
