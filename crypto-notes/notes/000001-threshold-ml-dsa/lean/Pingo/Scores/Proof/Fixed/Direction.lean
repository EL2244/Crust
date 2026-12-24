import Pingo.Scores.Proof.Fixed.Hat
import Pingo.Scores.Proof.Twist.Join

/-! # The direction, and the unit vector behind it -/
noncomputable section
namespace Pingo.Scores.Fixed
open MeasureTheory ProbabilityTheory Real Finset Classical Glaze Pingo.Scores.Proof
open Common hiding Vec
open scoped ENNReal

theorem behind_of {Ω Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [Countable Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure Ω) [IsProbabilityMeasure μ] {H : Ω → Y} (mH : Measurable H) {A : Ω → Z} (mA : Measurable A)
    {p : PMF Y} (law : μ.map H = p.toMeasure) {P : Y → Z → Prop} (mP : ∀ y, MeasurableSet {z | P y z}) (h : ∀ᵐ ω ∂μ, P (H ω) (A ω)) :
    ∃ behind : Y → Measure Z, (∀ y, IsProbabilityMeasure (behind y)) ∧
      (∀ t, MeasurableSet t → mean p (fun y => behind y t) ≤ μ.map A t) ∧ ∀ y ∈ p.support, ∀ᵐ z ∂(behind y), P y z := by
  have m : ∀ y, MeasurableSet (H ⁻¹' {y}) := fun y => mH (measurableSet_singleton y)
  have e : ∀ y, p y = μ (H ⁻¹' {y}) := fun y => by
    rw [← Measure.map_apply mH (measurableSet_singleton y), law, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
  refine ⟨fun y => if p y = 0 then μ.map A else (μ[|H ⁻¹' {y}]).map A, fun y => ?_, fun t ht => ?_, fun y hy => ?_⟩
  · beta_reduce
    split_ifs with z
    · exact (Measure.isProbabilityMeasure_map_iff mA.aemeasurable).2 inferInstance
    · haveI := cond_isProbabilityMeasure (μ := μ) (e y ▸ z); exact (Measure.isProbabilityMeasure_map_iff mA.aemeasurable).2 inferInstance
  · rw [Measure.map_apply mA ht, ← Set.univ_inter (A ⁻¹' t), ← show ⋃ y, H ⁻¹' {y} = Set.univ by ext; simp, Set.iUnion_inter,
      measure_iUnion (fun a b n => Set.disjoint_left.2 fun x h1 h2 => n (h1.1.symm.trans h2.1)) fun y => (m y).inter (mA ht)]
    refine ENNReal.tsum_le_tsum fun y => ?_
    beta_reduce
    split_ifs with z
    · rw [z, zero_mul]; exact zero_le
    · rw [Measure.map_apply mA ht, cond_apply (m y), ← e, ← mul_assoc, ENNReal.mul_inv_cancel z (PMF.apply_ne_top _ _), one_mul]
  · beta_reduce
    rw [if_neg hy, ae_map_iff mA.aemeasurable (mP y)]
    filter_upwards [cond_absolutelyContinuous.ae_le h, ae_cond_mem (m y)] with ω a b
    exact (show H ω = y from b) ▸ a

theorem map_cells {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Countable Y] [DiscreteMeasurableSpace Y] {vol : Measure X}
    {w : X → Y} (mw : Measurable w) {c c' : ℝ≥0∞} (hc : ∀ y, vol (w ⁻¹' {y}) = c) {P : Y → Prop} [IsProbabilityMeasure vol[|{x | P (w x)}]]
    {p : PMF Y} (hp : ∀ y, p y = if P y then c' else 0) : (vol[|{x | P (w x)}]).map w = p.toMeasure := by
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := vol[|{x | P (w x)}]) mw.aemeasurable).2 inferInstance
  refine Twist.ext_flat (P := P) (a := (vol {x | P (w x)})⁻¹ * c) (b := c') (fun y => ?_) fun y => by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), hp]
  rw [Measure.map_apply mw (measurableSet_singleton y), cond_apply (show MeasurableSet {x | P (w x)} from mw (MeasurableSet.of_discrete (s := {y | P y})))]
  split_ifs with k
  · rw [Set.inter_eq_right.2 (show w ⁻¹' {y} ⊆ {x | P (w x)} from fun x hx => show P (w x) by rwa [show w x = y from hx]), hc]
  · rw [show {x | P (w x)} ∩ w ⁻¹' {y} = ∅ from Set.eq_empty_of_forall_notMem fun x h => k ((show w x = y from h.2) ▸ h.1),
      measure_empty, mul_zero]

theorem volume_floor {c : ℝ} (hc : 0 < c) (k : ℤ) : volume ((fun x : ℝ => ⌊c * x⌋) ⁻¹' {k}) = .ofReal c⁻¹ := by
  rw [show (fun x : ℝ => ⌊c * x⌋) ⁻¹' {k} = Set.Ico (k / c) ((k + 1) / c) by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Int.floor_eq_iff, Set.mem_Ico, div_le_iff₀' hc, lt_div_iff₀' hc],
    Real.volume_Ico, ← sub_div, add_sub_cancel_left, one_div]

theorem bits_flat (n : ℕ) : ∃ c, ∀ x, bits n x = if 0 ≤ x ∧ x < 2 ^ n then c else 0 := by
  have p : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
  refine ⟨(Fintype.card (Fin (2 ^ n - 1 + 1)) : ℝ≥0∞)⁻¹, fun x => ?_⟩
  rw [bits, interval, PMF.monad_map_eq_map, PMF.map_apply]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h.1
    have l : m < 2 ^ n - 1 + 1 := by rw [p]; exact_mod_cast h.2
    refine (tsum_eq_single ⟨m, l⟩ fun b hb => if_neg fun e : (m : ℤ) = 0 + (b.val : ℤ) => hb (Fin.ext (by
      show b.val = m; omega))).trans ((if_pos (zero_add _).symm).trans (unif_apply _))
  · refine ENNReal.tsum_eq_zero.2 fun b => if_neg fun e => h ?_
    have : b.val < 2 ^ n := b.2.trans_eq p
    rw [e, zero_add]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast this⟩

/-- The words that line 1 keeps. -/
def High (v : Fin 128 → ℤ) : Prop := (∀ j, 0 ≤ v j ∧ v j < 2 ^ 192) ∧ ∃ j, 2 ^ 191 ≤ v j
def highLaw : PMF (Fin 128 → ℤ) := given (each 128 fun _ => bits 192) fun v => ∃ j, 2 ^ 191 ≤ v j
def pairLaw : PMF (ℤ × ℤ) := given (do pure ((← bits 105) - 2 ^ 104, (← bits 105) - 2 ^ 104) : PMF (ℤ × ℤ)) InRing

theorem high_flat : ∃ c, ∀ v, highLaw v = if High v then c else 0 := by
  obtain ⟨c, hc⟩ := bits_flat 192
  obtain ⟨c', hc'⟩ := Twist.given_flat (p := each 128 fun _ => bits 192) (A := fun v => ∀ j, 0 ≤ v j ∧ v j < 2 ^ 192)
    (B := fun v => ∃ j, 2 ^ 191 ≤ v j) (c := c ^ 128) (x₀ := fun _ => 2 ^ 191) (fun v => by
      rw [each_apply]
      split_ifs with a
      · rw [prod_congr rfl fun j _ => (hc _).trans (if_pos (a j)), prod_const, card_univ, Fintype.card_fin]
      · obtain ⟨j, hj⟩ := not_forall.1 a
        exact prod_eq_zero (mem_univ j) ((hc _).trans (if_neg hj))) (fun _ => by norm_num) ⟨0, le_rfl⟩
  exact ⟨c', fun v => (hc' v).trans (by by_cases k : High v; exacts [(if_pos k).trans (if_pos k).symm, (if_neg k).trans (if_neg k).symm])⟩

theorem pair_flat : ∃ c, ∀ x, pairLaw x = if InRing x then c else 0 := by
  obtain ⟨c, hc⟩ := bits_flat 105
  have sh : ∀ x, ((bits 105).map (Equiv.subRight (2 ^ 104))) x = bits 105 (x + 2 ^ 104) := fun x => map_equiv_apply _ _ x
  obtain ⟨c', hc'⟩ := Twist.given_flat (p := (do pure ((← bits 105) - 2 ^ 104, (← bits 105) - 2 ^ 104) : PMF (ℤ × ℤ)))
    (A := fun x => (0 ≤ x.1 + 2 ^ 104 ∧ x.1 + 2 ^ 104 < 2 ^ 105) ∧ 0 ≤ x.2 + 2 ^ 104 ∧ x.2 + 2 ^ 104 < 2 ^ 105) (B := InRing)
    (c := c * c) (x₀ := (2 ^ 103, 0)) (fun x => by
      have e : (do pure ((← bits 105) - 2 ^ 104, (← bits 105) - 2 ^ 104) : PMF (ℤ × ℤ)) =
          ((bits 105).map (Equiv.subRight (2 ^ 104))).bind fun a => ((bits 105).map (Equiv.subRight (2 ^ 104))).bind fun b =>
            PMF.pure (a, b) := by simp only [PMF.bind_map]; rfl
      rw [e, pair_apply _ (fun _ => _) x.1 x.2, sh, sh, hc, hc]
      by_cases a : 0 ≤ x.1 + 2 ^ 104 ∧ x.1 + 2 ^ 104 < 2 ^ 105 <;> by_cases b : 0 ≤ x.2 + 2 ^ 104 ∧ x.2 + 2 ^ 104 < 2 ^ 105 <;>
        simp only [a, b, if_true, if_false, and_self, and_false, false_and, mul_zero, zero_mul]) (by norm_num) (by norm_num [InRing])
  refine ⟨c', fun x => (hc' x).trans ?_⟩
  by_cases k : InRing x
  · have a := abs_lt.1 (abs_lt_of_sq_lt_sq (show x.1 ^ 2 < (2 ^ 104) ^ 2 by nlinarith [k.2, sq_nonneg x.2]) (by positivity))
    have b := abs_lt.1 (abs_lt_of_sq_lt_sq (show x.2 ^ 2 < (2 ^ 104) ^ 2 by nlinarith [k.2, sq_nonneg x.1]) (by positivity))
    rw [if_pos ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, k⟩, if_pos k]
  · rw [if_neg fun h => k h.2, if_neg k]

def floors (u : Fin 128 → ℝ) (j : Fin 128) : ℤ := ⌊2 ^ 192 * u j⌋

theorem high_iff (u : Fin 128 → ℝ) : High (floors u) ↔ u ∈ cube 128 ∧ ∃ j, 1 / 2 ≤ u j := by
  refine and_congr (forall_congr' fun j => ?_) (exists_congr fun j => ?_)
  · simp only [floors, Int.floor_nonneg, Int.floor_lt, Set.mem_univ, forall_true_left, Set.mem_Ico]
    push_cast
    exact and_congr (mul_nonneg_iff_of_pos_left (by norm_num)) ⟨fun h => by linarith, fun h => by linarith⟩
  · rw [floors, Int.le_floor]; push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem volume_high : ENNReal.ofReal (1 - 2⁻¹ ^ 128) ≤ volume {u | High (floors u)} := by
  have a : volume (cube 128) = 1 := by simp [cube, volume_pi_pi]
  have b : volume (Set.univ.pi fun _ : Fin 128 => Set.Ico (0 : ℝ) (1 / 2)) = .ofReal (2⁻¹ ^ 128) := by
    simp only [volume_pi_pi, Real.volume_Ico, sub_zero, prod_const, card_univ, Fintype.card_fin, one_div]
    rw [ENNReal.ofReal_pow (by norm_num)]
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ← a, ← b, tsub_le_iff_right]
  refine (measure_mono fun u hu => ?_).trans (measure_union_le _ _)
  by_cases k : ∃ j, 1 / 2 ≤ u j
  · exact .inl ((high_iff u).2 ⟨hu, k⟩)
  · exact .inr fun j _ => ⟨(hu j trivial).1, not_le.1 fun l => k ⟨j, l⟩⟩

theorem directionPart : DirectionPart := by
  have mf : Measurable floors := Measurable.of_eval fun j => Measurable.floor (by fun_prop)
  have mc : Measurable cell := (Measurable.floor (by fun_prop)).prodMk (Measurable.floor (by fun_prop))
  have sub : {u | High (floors u)} ⊆ cube 128 := fun u h => ((high_iff u).1 h).1
  have mh : MeasurableSet {u | High (floors u)} := mf (MeasurableSet.of_discrete (s := {v | High v}))
  have mr : MeasurableSet {p | InRing (cell p)} := mc (MeasurableSet.of_discrete (s := {v | InRing v}))
  haveI : IsProbabilityMeasure volume[|{u | High (floors u)}] := cond_isProbabilityMeasure_of_finite
    ((ENNReal.ofReal_pos.2 (by norm_num)).trans_le volume_high).ne'
    (ne_top_of_le_ne_top (by simp [cube, volume_pi_pi]) (measure_mono sub))
  haveI : IsProbabilityMeasure volume[|{p | InRing (cell p)}] := cond_isProbabilityMeasure_of_finite
    (lt_of_lt_of_le (by rw [volume_ring (by norm_num) (by norm_num)]; exact ENNReal.ofReal_pos.2 (mul_pos pi_pos (by norm_num)))
      (measure_mono ring_sub)).ne'
    (ne_top_of_le_ne_top (by rw [volume_ring (by norm_num) (by norm_num)]; exact ENNReal.ofReal_ne_top) (measure_mono sub_ring))
  obtain ⟨c1, h1⟩ := high_flat
  obtain ⟨c2, h2⟩ := pair_flat
  have l1 := map_cells (vol := volume) mf (c := .ofReal (2 ^ 192)⁻¹ ^ 128) (fun v => by
    rw [show floors ⁻¹' {v} = Set.univ.pi fun j => (fun x : ℝ => ⌊2 ^ 192 * x⌋) ⁻¹' {v j} by ext u; simp [funext_iff, floors],
      volume_pi_pi, prod_congr rfl fun j _ => volume_floor (by positivity) (v j), prod_const, card_univ, Fintype.card_fin]) h1
  have l2 := map_cells (vol := volume) mc (c := .ofReal (2 ^ 104)⁻¹ * .ofReal (2 ^ 104)⁻¹) (fun v => by
    rw [show cell ⁻¹' {v} = ((fun x : ℝ => ⌊2 ^ 104 * x⌋) ⁻¹' {v.1}) ×ˢ ((fun x : ℝ => ⌊2 ^ 104 * x⌋) ⁻¹' {v.2}) by
      ext u; simp [Prod.ext_iff, cell], Measure.volume_eq_prod, Measure.prod_prod, volume_floor (by positivity),
      volume_floor (by positivity)]) h2
  set μ₁ := volume[|{u | High (floors u)}]
  set ν := volume[|{p | InRing (cell p)}]
  have p2 : MeasurePreserving (fun (p : Fin 129 → ℝ × ℝ) j => cell (p j)) (Measure.pi fun _ => ν)
      (each 129 fun _ => pairLaw).toMeasure := by
    have e : (each 129 fun _ => pairLaw).toMeasure = Measure.pi fun _ => pairLaw.toMeasure := Measure.ext_of_singleton fun x => by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), ← Set.univ_pi_singleton, Measure.pi_pi, each_apply]
      simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rw [e]; exact measurePreserving_pi _ _ fun _ => ⟨mc, l2⟩
  have mW : Measurable fun y : (Fin 128 → ℤ) × (Fin 129 → ℤ × ℤ) => (wordsOf y.1 y.2).hat := Measurable.of_discrete
  have pw := (show MeasurePreserving floors μ₁ highLaw.toMeasure from ⟨mf, l1⟩).prod p2
  have mA : Measurable fun ω : (Fin 128 → ℝ) × (Fin 129 → ℝ × ℝ) => dirOf (gaps (sorted ω.1)) fun j => unitDir (ω.2 j) :=
    measurable_dir (measurable_gaps.comp (measurable_sorted.comp measurable_fst))
      (Measurable.of_eval fun j => measurable_unitDir.comp ((measurable_pi_apply j).comp measurable_snd))
  obtain ⟨b, b1, b2, b3⟩ := behind_of (μ₁.prod (Measure.pi fun _ : Fin 129 => ν)) (mW.comp pw.measurable) mA (p := hatLaw)
    (P := fun h a => ‖a‖ = 1 ∧ ‖at80 h - a‖ ≤ 2⁻¹ ^ 72) (by
      rw [← Measure.map_map mW pw.measurable, pw.map_eq]
      refine Measure.ext_of_lintegral _ fun g hg => ?_
      rw [lintegral_map hg mW, lintegral_prod _ (Measurable.of_discrete).aemeasurable]
      simp only [lintegral_toMeasure, hatLaw, mean_bind', mean_pure']
      rfl)
    (fun h => (measurableSet_eq_fun measurable_norm measurable_const).inter
      (measurableSet_le (measurable_const.sub measurable_id).norm measurable_const)) (by
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (ae_cond_mem mh), measurePreserving_snd.quasiMeasurePreserving.ae
        (ae_all_iff.2 fun j => (measurePreserving_eval (fun _ : Fin 129 => ν) j).quasiMeasurePreserving.ae (ae_cond_mem mr))] with ω a1 a2
      exact hat_near ((high_iff _).1 a1).1 ((high_iff _).1 a1).2 a2)
  refine ⟨b, b1, fun t ht => (b2 t ht).trans ?_, b3⟩
  have mi := measurable_one.indicator (β := ℝ≥0∞) ht
  rw [← lintegral_indicator_one ht, ← lintegral_indicator_one ht, lintegral_map mi mA]
  refine (lintegral_prod_symm _ (mi.comp mA).aemeasurable).trans_le ?_
  have k : ENNReal.ofReal (1 - 2⁻¹ ^ 128)⁻¹ * .ofReal (1 + 2⁻¹ ^ 97) ^ 129 ≤ .ofReal (1 + 2 ^ (-86.8 : ℝ)) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_trans (show _ ≤ 1 + 2⁻¹ ^ 87 by norm_num) (add_le_add_right ?_ 1))
    rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  refine le_trans ?_ (mul_le_mul_left k _)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (lintegral_dirOf_le (map_unitDir_le ring_sub sub_ring) mi) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  rw [show μ₁ = (volume {u | High (floors u)})⁻¹ • volume.restrict {u | High (floors u)} from rfl, lintegral_smul_measure, smul_eq_mul,
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  exact mul_le_mul' (ENNReal.inv_le_inv.2 volume_high) (lintegral_mono_set sub)

end Pingo.Scores.Fixed
