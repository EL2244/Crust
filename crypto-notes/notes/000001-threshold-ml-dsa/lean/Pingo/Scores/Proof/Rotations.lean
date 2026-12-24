import Pingo.Scores.Proof.Meets

/-! # The mean lack and the tail, from the lemma on rotations -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory Finset Classical JointTest JointTest.Proof Pingo.Coin Pingo.Relation
open Common
open scoped ENNReal RealInnerProductSpace

instance (tw : Twists) : DiscreteMeasurableSpace tw.W := ⟨fun _ => trivial⟩

theorem sum_indep_congr {J J' : Type} [Fintype J] [Fintype J'] (p : PMF ℤ) (h : Fintype.card J = Fintype.card J') :
    ((indep fun _ : J => p).map fun m => ∑ j, m j) = (indep fun _ : J' => p).map fun m => ∑ j, m j := ext_mean fun g => by
  let e := Fintype.equivOfCardEq h
  rw [mean_map, mean_map, mean, mean, ← (e.arrowCongr (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  rw [indep_apply, indep_apply, ← e.symm.prod_comp, ← e.symm.sum_comp]; rfl

theorem unif_pi {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [Nonempty W] [MeasurableSpace W] [DiscreteMeasurableSpace W] :
    (unif (ι → W)).toMeasure = Measure.pi fun _ => (unif W).toMeasure := Measure.ext_of_singleton fun x => by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), ← Set.univ_pi_singleton, Measure.pi_pi]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), unif_apply, prod_const, card_univ, Fintype.card_fun,
    Nat.cast_pow, ENNReal.inv_pow]

theorem preserving_restrict {ι X : Type} [Fintype ι] [MeasurableSpace X] (p : Measure X) [IsProbabilityMeasure p] (s : Finset ι) :
    MeasurePreserving (fun (y : ι → X) (j : s) => y j) (Measure.pi fun _ => p) (Measure.pi fun _ => p) := by
  convert measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => p) (· ∈ s)) using 1
  · rfl
  · congr; exact Subsingleton.elim _ _

variable {Γ : Family} {C : Finset (Party Γ)} {A : Team Γ} {e : Party Γ → Option Early} {c : Challenge}

/-- A provable score lies between the free extremes at each rotation that is near the integer matrix. -/
theorem provable_mem {T : Type} [MeasurableSpace T] {rot : T → Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257} (hr : Tuned Γ.row)
    {ω : Party Γ → Γ.tw.W} {j : Party Γ} {t : T} (h : ¬ Γ.tw.void (ω j) → Near near (Γ.tw.matrix (ω j)) (rot t)) {n : ℤ}
    (hn : n ∈ provable e ω c j) : low' Γ.row (pair rot Γ.row c ((e j).getD ⟨0, 0⟩) (t, Γ.tw.shift (ω j))) ≤ n ∧
      n ≤ high Γ.row (pair rot Γ.row c ((e j).getD ⟨0, 0⟩) (t, Γ.tw.shift (ω j))) := by
  unfold provable at hn
  split_ifs at hn with v
  · exact hn.elim
  obtain ⟨a, b⟩ := between_extremes hr ends' (h v) hn
  obtain ⟨a', b'⟩ := plus_le (rot := rot) Γ.row c (e j) (t, Γ.tw.shift (ω j))
  exact ⟨WithTop.coe_le_coe.1 (b'.trans a), WithBot.coe_le_coe.1 (b.trans a')⟩

theorem mean_le_free {k x : ℝ} (hr : Tuned Γ.row) (R : Rotations Γ.tw k x) {F G : ℤ → ℝ≥0∞} (hF : Monotone F) (hG : Antitone G)
    {Φ : (Party Γ → Γ.tw.W) → ℝ≥0∞} {K : ℝ≥0∞} (h0 : ∀ ω, ¬ Open C A e ω c → Φ ω = 0)
    (h1 : ∀ ω, Open C A e ω c → Φ ω ≤ F (top C A e ω c) + G (bottom C A e ω c)) (hK : ∀ ω, Φ ω ≤ K) :
    mean (unif _) Φ ≤ .ofReal k ^ #(A.1 ∩ C) * (mean (tops ↥(A.1 ∩ C) Γ.row) F + mean (bottoms ↥(A.1 ∩ C) Γ.row) G) +
      #(A.1 ∩ C) * (.ofReal x * K) := by
  obtain ⟨T, _, τ, rot, p, ex, _, snd, le, bad⟩ := R.behind
  set S := toMeasurable p {y | ¬ Γ.tw.void y.2 ∧ ¬ Near near (Γ.tw.matrix y.2) (rot y.1)}
  have mS : MeasurableSet S := measurableSet_toMeasurable _ _
  have ms : Measurable (Prod.map id Γ.tw.shift : T × Γ.tw.W → T × ℤ) := measurable_id.prodMap Measurable.of_discrete
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := p) ms.aemeasurable).2 inferInstance
  let x' : ↥(A.1 ∩ C) → Early := fun j => (e j).getD ⟨0, 0⟩
  let H : (↥(A.1 ∩ C) → T × ℤ) → ℝ≥0∞ := fun t => F (∑ j, high Γ.row (pair rot Γ.row c (x' j) (t j))) +
    G (∑ j, low' Γ.row (pair rot Γ.row c (x' j) (t j)))
  have mH : Measurable H := ((measurable_sum_high Γ.row F).fun_add (measurable_sum_low' Γ.row G)).comp
    (preserving_pairs ex Γ.row c x').measurable
  have p1 : MeasurePreserving (fun (y : Party Γ → T × Γ.tw.W) j => (y j).2) (Measure.pi fun _ => p) (unif _).toMeasure :=
    unif_pi (ι := Party Γ) (W := Γ.tw.W) ▸ measurePreserving_pi _ _ fun _ => ⟨measurable_snd, snd⟩
  have p2 := (measurePreserving_pi (fun _ : ↥(A.1 ∩ C) => p) _ fun _ => ⟨ms, rfl⟩).comp (preserving_restrict p (A.1 ∩ C))
  rw [← lintegral_toMeasure, ← p1.lintegral_comp Measurable.of_discrete]
  calc _ ≤ ∫⁻ y, H (fun j => Prod.map id Γ.tw.shift (y j)) + ∑ j ∈ A.1 ∩ C, S.indicator (fun _ => K) (y j)
        ∂Measure.pi fun _ : Party Γ => p := by
        refine lintegral_mono fun y => ?_
        by_cases b : ∃ j ∈ A.1 ∩ C, y j ∈ S
        · obtain ⟨j, hj, b⟩ := b
          exact (hK _).trans (le_add_left ((Set.indicator_of_mem b fun _ => K).ge.trans
            (single_le_sum (f := fun j => S.indicator (fun _ => K) (y j)) (fun _ _ => zero_le) hj)))
        by_cases o : Open C A e (fun j => (y j).2) c
        swap; · rw [h0 _ o]; exact zero_le
        have near : ∀ j ∈ A.1 ∩ C, ¬ Γ.tw.void (y j).2 → Near near (Γ.tw.matrix (y j).2) (rot (y j).1) := fun j hj v => by
          by_contra n; exact b ⟨j, hj, subset_toMeasurable _ _ ⟨v, n⟩⟩
        refine (h1 _ o).trans (le_add_right (add_le_add (hF ?_) (hG ?_)))
        · rw [top, ← sum_coe_sort (A.1 ∩ C)]
          exact sum_le_sum fun j _ => (provable_mem hr (near j j.2) ((o j j.2).csSup_mem (provable_finite _))).2
        · rw [bottom, ← sum_coe_sort (A.1 ∩ C)]
          exact sum_le_sum fun (j : ↥(A.1 ∩ C)) _ => (provable_mem hr (near j j.2) ((o j j.2).csInf_mem (provable_finite _))).1
    _ ≤ _ := by
        rw [lintegral_add_left (f := fun y : Party Γ → T × Γ.tw.W => H fun j => Prod.map id Γ.tw.shift (y j))
          (mH.comp p2.measurable), lintegral_finset_sum _ (f := fun j (y : Party Γ → T × Γ.tw.W) => S.indicator (fun _ => K) (y j))
          fun j _ => (measurable_const.indicator mS).comp (measurable_pi_apply j)]
        refine add_le_add ((p2.lintegral_comp mH).trans_le ((lintegral_free ex _ c x' (fun _ => le) F G).trans_eq
          (by rw [Fintype.card_coe]))) ?_
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun j _ => ?_
        rw [(measurePreserving_eval (fun _ : Party Γ => p) j).lintegral_comp (measurable_const.indicator mS),
          lintegral_indicator_const mS, measure_toMeasurable, mul_comm]
        exact mul_le_mul_left bad _

theorem top_le {k x : ℝ} (hr : Tuned Γ.row) (R : Rotations Γ.tw k x) {ω : Party Γ → Γ.tw.W} (o : Open C A e ω c) :
    top C A e ω c * delta ≤ #(A.1 ∩ C) * 4.1 := by
  rw [top, Int.cast_sum, sum_mul, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j hj => ?_
  have a := (provable_mem (rot := Γ.tw.turn) hr (R.own (ω j)) ((o j hj).csSup_mem (provable_finite _))).2
  refine (mul_le_mul_of_nonneg_right (Int.cast_le.2 a) delta_pos.le).trans (upper_le hr _ ?_)
  refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans_eq ?_)
  rw [LinearIsometryEquiv.norm_map, norm_unit, norm_unit, one_mul]

theorem le_worst (hr : Γ.row ∈ rows) (hC : #C ≤ Γ.row.f) (A : Team Γ) :
    lackMean ↥(A.1 ∩ C) Γ.row (honest C A) ≤ worst Γ.row lackMean ∧ tailMean ↥(A.1 ∩ C) Γ.row (honest C A) ≤ worst Γ.row tailMean := by
  obtain ⟨-, -, fa, -, -⟩ := row_facts _ hr
  have n : #(A.1 ∩ C) ≤ Γ.row.f := (card_le_card inter_subset_right).trans hC
  have s := card_sdiff_add_card_inter A.1 C
  rw [A.2] at s
  have e1 : honest C A = honestTotal (Fin (Γ.row.active - #(A.1 ∩ C))) (dev Γ.row) :=
    sum_indep_congr _ (by rw [Fintype.card_coe, Fintype.card_fin]; omega)
  have e2 : tops ↥(A.1 ∩ C) Γ.row = tops (Fin #(A.1 ∩ C)) Γ.row := sum_indep_congr _ (by rw [Fintype.card_coe, Fintype.card_fin])
  have e3 : bottoms ↥(A.1 ∩ C) Γ.row = bottoms (Fin #(A.1 ∩ C)) Γ.row :=
    sum_indep_congr _ (by rw [Fintype.card_coe, Fintype.card_fin])
  have m : #(A.1 ∩ C) ∈ range (min Γ.row.f (Γ.row.active - 1) + 1) := mem_range.2 (by omega)
  rw [lackMean, tailMean, e1, e2, e3]
  exact ⟨le_sup (f := fun k => lackMean (Fin k) Γ.row (honestTotal (Fin (Γ.row.active - k)) (dev Γ.row))) m,
    le_sup (f := fun k => tailMean (Fin k) Γ.row (honestTotal (Fin (Γ.row.active - k)) (dev Γ.row))) m⟩

theorem exception_le {n : ℕ} (hn : n ≤ 8) : n * ((2 : ℝ) ^ (-169.9 : ℝ) * ((1 + eps) * (Real.exp 33 + 1))) ≤ 2⁻¹ ^ 118 := by
  have a : (2 : ℝ) ^ (-169.9 : ℝ) ≤ 2⁻¹ ^ 169 := Glaze.Proof.two_rpow_le 169 (by norm_num)
  have b : Real.exp 33 ≤ 2.7182818286 ^ 33 := by
    rw [show (33 : ℝ) = (33 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
  have c := eps_mem.2; have := Coin.Proof.eps_pos
  have n8 : (n : ℝ) ≤ 8 := by exact_mod_cast hn
  calc _ ≤ (8 : ℝ) * (2⁻¹ ^ 169 * ((1 + 2⁻¹ ^ 42) * (2.7182818286 ^ 33 + 1))) := by gcongr
    _ ≤ _ := by norm_num

theorem ofReal_split {w : ℝ≥0∞} (hw : w ≠ ⊤) {b : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal ((1 + 1 / 10 ^ 5) * w.toReal + b) = .ofReal (1 + 1 / 10 ^ 5) * w + .ofReal b := by
  rw [ENNReal.ofReal_add (by positivity) hb, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hw]

theorem fromRotations : FromRotations := by
  intro Γ C hr hC R
  have tu := tuned_of hr
  obtain ⟨-, -, -, -, f8⟩ := row_facts _ hr
  have ep := Coin.Proof.eps_pos
  have k0 : (0 : ℝ) ≤ 1 + 2 ^ (-21.5 : ℝ) := by positivity
  have n : ∀ A : Team Γ, #(A.1 ∩ C) ≤ Γ.row.f := fun A => (card_le_card inter_subset_right).trans hC
  have fac : ∀ A : Team Γ, ENNReal.ofReal (1 + eps) * .ofReal (1 + 2 ^ (-21.5 : ℝ)) ^ #(A.1 ∩ C) ≤ .ofReal (1 + 1 / 10 ^ 5) :=
    fun A => by
      rw [← ENNReal.ofReal_pow k0, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (factor_le (by have := n A; omega))
  constructor <;> intro A e c _
  · have b : ∀ ω, Open C A e ω c → ∑' v, lackAt C A e ω c v ≤ .ofReal (1 + eps) * Γ.row.deltaPlus (honest C A) (top C A e ω c) +
        .ofReal (1 + eps) * Γ.row.deltaMinus (honest C A) (bottom C A e ω c) := fun ω o => by
      simp only [lackAt, if_pos o, ← mul_add]; exact lack_le _ _ le_rfl le_rfl
    have z : ∀ ω, ¬ Open C A e ω c → ∑' v, lackAt C A e ω c v = 0 := fun ω o => by simp only [lackAt, if_neg o, tsum_zero]
    refine (mean_le_free tu R (K := .ofReal ((1 + eps) * (Real.exp 33 + 1)))
      (fun _ _ h => mul_le_mul_right ((Coin.Proof.lack _ _).2.1 h) _) (fun _ _ h => mul_le_mul_right ((Coin.Proof.lack _ _).2.2 h) _)
      z b fun ω => ?_).trans ?_
    · by_cases o : Open C A e ω c
      swap; · rw [z ω o]; exact zero_le
      refine (b ω o).trans ?_
      rw [← mul_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one, ENNReal.ofReal_one]
      refine mul_le_mul_right (add_le_add (deltaPlus_le _ _ _ ((top_le tu R o).trans ?_)) (deltaMinus_le _ _ _)) _
      have : (#(A.1 ∩ C) : ℝ) ≤ 8 := by exact_mod_cast (n A).trans f8
      linarith
    · rw [mean_mul, mean_mul, ← mul_add, ← mul_assoc, mul_comm _ (ENNReal.ofReal (1 + eps)), rowZ,
        show ∀ a b : ℝ, 1 + a + b - 1 = a + b from fun a b => by ring, ofReal_split (worst_ne_top hr) (by positivity)]
      refine add_le_add (mul_le_mul' (fac A) (le_worst hr hC A).1) ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (exception_le ((n A).trans f8))
  · have d := delta_pos
    refine (mean_le_free tu R (K := 1) (F := fun m => mean (honest C A) fun n => ind (7.3 < (n + m : ℤ) * delta))
      (G := fun m => mean (honest C A) fun n => ind ((n + m : ℤ) * delta < -7.3))
      (fun a b h => mean_ind_mono _ fun n _ l => l.trans_le (by gcongr))
      (fun a b h => mean_ind_mono _ fun n _ l => lt_of_le_of_lt (by gcongr) l)
      (fun ω o => (mean_ind_eq_zero _ _).2 fun _ _ h => o h.1) (fun ω o => ?_) fun ω => mean_ind_le_one _ _).trans ?_
    · refine (mean_ind_mono _ fun n _ h => ?_).trans (mean_ind_or_le _ _ _)
      have le : bottom C A e ω c ≤ top C A e ω c := sum_le_sum fun j hj =>
        csInf_le_csSup (o j hj) (provable_finite j).bddBelow (provable_finite j).bddAbove
      have le' : ((n + bottom C A e ω c : ℤ) : ℝ) * delta ≤ (n + top C A e ω c : ℤ) * delta := by gcongr
      by_contra no
      push Not at no
      refine h.2 ⟨?_, ?_⟩ <;> rw [Int.cast_abs, ← abs_of_pos d, ← abs_mul, abs_le] <;> constructor <;> linarith [no.1, no.2]
    · have fin : worst Γ.row tailMean ≠ ⊤ := ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun _ _ => (ENNReal.add_ne_top.2
        ⟨mean_ne_top _ fun _ => mean_ind_le_one _ _, mean_ne_top _ fun _ => mean_ind_le_one _ _⟩).lt_top).ne
      rw [rowTail, ofReal_split fin (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_one]
      refine add_le_add (mul_le_mul' (le_trans (le_mul_of_one_le_left' ?_) (fac A)) (le_worst hr hC A).2)
        (mul_le_mul_left (Nat.cast_le.2 (n A)) _)
      exact ENNReal.one_le_ofReal.2 (by linarith)

end Pingo.Scores.Proof
