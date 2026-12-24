import LowerBounds.Reject.Talk.Check.Statement
import LowerBounds.Reject.Talk.Check.Proof.Boxes
/-! # Local tests with a check on the responses -/
noncomputable section
namespace LowerBounds.Reject.Talk.Check
open MeasureTheory ProbabilityTheory Real Function Finset Common
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity Model honest lintegral_pi_prod)
open scoped ENNReal NNReal

variable {T R n : ℕ} {D : Type} {M : Model T R n D}

theorem update_response (d : D) (x : Fin T → State R n) (j : Fin T) (u z : Vec R n) :
    (fun i => (update x j (u, z - M.mul d u) i).2 + M.mul d (update x j (u, z - M.mul d u) i).1) =
      update (fun i => (x i).2 + M.mul d (x i).1) j z := by
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [update_of_ne hi]

/-- The bound at fixed data. -/
theorem local_at (h : M.PiecesOk) {τ K κ η : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ) (hc : M.ChallengesOk τ)
    (hw : Weights n τ w) (hs : ∀ j r, 0 < w r → M.spread j r ≠ 0) (hK : 0 < K) (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hη : 0 < η)
    (d : D) {l : Fin T → State R n → ℝ} (hl : ∀ j, Measurable (l j) ∧ ∀ s, 0 ≤ l j s ∧ l j s ≤ 1)
    {C : Set (Fin T → Vec R n)} (hC : MeasurableSet C)
    (ha : ∀ x, M.acc d x = C.indicator (fun _ => ∏ j, l j (x j)) fun j => (x j).2 + M.mul d (x j).1)
    {G : Fin T → (Fin T → State R n) × Vec R n → ℝ} (hG : ∀ j, Measurable (G j)) :
    ∫⁻ x, ENNReal.ofReal (M.acc d x) ∂Measure.pi M.stateDist ≤ ∏ j, ENNReal.ofReal ((1 + η) * M.kept j τ K κ w) +
      ∑ j, ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * ∫⁻ x, ∫⁻ u, ∫⁻ z,
        ENNReal.ofReal (hell (M.passDensity j d x u z) (G j (x, z))) ∂volume ∂M.keyDist j ∂Measure.pi M.stateDist := by
  classical
  let S : Setting T R n 0 Unit Unit := ⟨.dirac (), fun _ _ => 0, M.width, M.share, M.spread, fun _ => .dirac ()⟩
  choose ν hν H using fun j => S.exists_view j (M.chal d) h hτ (hc d).1 (hc d).2 hw (hs j) hK hκ hκ2 hη
  have fin : ∀ j, IsFiniteMeasure (ν j) := fun j => ⟨(hν j).trans_lt ENNReal.ofReal_lt_top⟩
  set lam := ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2)
  let ρ : (Fin T → State R n) → Fin T → Vec R n := fun x i => (x i).2 + M.mul d (x i).1
  have hr := measurable_response M d
  have hρ : Measurable ρ := Measurable.of_eval fun i => hr.comp (measurable_pi_apply i)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨O, hCO, hO, -, hsmall⟩ := hC.exists_isOpen_sdiff_lt (μ := ∑ j, fresh M d j (Measure.pi M.stateDist) ρ)
    (measure_ne_top _ _) (ε := δ / lam) (ENNReal.div_ne_zero.2 ⟨by exact_mod_cast hδ.ne', ENNReal.ofReal_ne_top⟩)
  obtain ⟨b, A, hA, hu, hbox⟩ := exists_boxes hO
  let box := fun v (y : Fin T → Vec R n) => b v ∧ ∀ i, y i ∈ A v i
  have hbm : ∀ v, MeasurableSet {y | box v y} := fun v => by
    simp only [box, Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun i => measurable_pi_apply i (hA v i))
  let a := fun v => if b v then (1 : ℝ≥0∞) else 0
  let m := fun v i (s : State R n) => if s.2 + M.mul d s.1 ∈ A v i then ENNReal.ofReal (l i s) else 0
  have hm : ∀ v i, Measurable (m v i) := fun v i => Measurable.ite (hr (hA v i)) (hl i).1.ennreal_ofReal measurable_const
  have hp : ∀ x : Fin T → State R n, 0 ≤ ∏ i, l i (x i) ∧ ∏ i, l i (x i) ≤ 1 := fun x =>
    ⟨prod_nonneg fun i _ => ((hl i).2 _).1, prod_le_one₀ (fun i _ => ((hl i).2 _).1) fun i _ => ((hl i).2 _).2⟩
  have e : ∀ v (x : Fin T → State R n),
      a v * ∏ i, m v i (x i) = ENNReal.ofReal (if box v (ρ x) then ∏ i, l i (x i) else 0) := fun v x => by
    simp only [a, m, prod_ite_zero, mem_univ, true_imp_iff, box, ρ]
    by_cases h1 : b v <;> by_cases h2 : ∀ i, (x i).2 + M.mul d (x i).1 ∈ A v i <;>
      simp [h1, h2, ENNReal.ofReal_prod_of_nonneg fun i _ => ((hl i).2 _).1]
  have hI : ∀ j v i, Measurable fun s : State R n => if i = j then (1 : ℝ≥0∞) else m v i s :=
    fun j v i => by split_ifs; exacts [measurable_const, hm v i]
  have hI' : ∀ j v, Measurable fun x : Fin T → State R n => ∏ i, if i = j then (1 : ℝ≥0∞) else m v i (x i) :=
    fun j v => Finset.measurable_prod _ fun i _ => (hI j v i).comp (measurable_pi_apply i)
  have e2 : ∀ j v (x : Fin T → State R n) s, ∏ i, m v i (update x j s i) =
      (∏ i, if i = j then 1 else m v i (x i)) * m v j s := fun j v x s => by
    rw [← prod_erase_mul _ _ (mem_univ j), ← prod_erase_mul _ (fun i => if i = j then 1 else m v i (x i)) (mem_univ j),
      update_self, if_pos rfl, mul_one]
    exact congrArg (· * _) (prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi), if_neg (ne_of_mem_erase hi)])
  have main := sum_le M.stateDist ν (a := a) (m := m) (fun v => by simp only [a]; split_ifs <;> simp) hm
    (fun v i s => by simp only [m]; split_ifs; exacts [ENNReal.ofReal_le_one.2 ((hl i).2 s).2, zero_le_one])
    (fun x => by
      simp_rw [e]
      by_cases hx : ∃ v, box v (ρ x)
      · obtain ⟨v, hv⟩ := hx
        rw [tsum_eq_single v fun v' hv' => by rw [if_neg fun h' => hv' (hu _ _ _ h' hv), ENNReal.ofReal_zero], if_pos hv]
        exact ENNReal.ofReal_le_one.2 (hp x).2
      · have := not_exists.1 hx
        simp only [this, if_false, ENNReal.ofReal_zero, tsum_zero, zero_le_one])
    (ENNReal.ofReal (1 + η)) _ fun v j => H j _ (Measure.pi M.stateDist) (fun x s => a v * ∏ i, m v i (update x j s i))
      (by simp_rw [e2]; exact (((hI' j v).comp measurable_fst).mul ((hm v j).comp measurable_snd)).const_mul _)
      (fun x s => by rw [e]; exact ENNReal.ofReal_ne_top) _ _ (hm v j)
      (fun s => by
        simp_rw [e2]
        rw [lintegral_const_mul _ ((hI' j v).mul_const _), lintegral_mul_const _ (hI' j v), ← mul_assoc,
          lintegral_pi_prod _ (hI j v), ← mul_prod_erase _ _ (mem_univ j)]
        simp only [if_true, lintegral_const, measure_univ, one_mul]
        congr 2
        exact prod_congr rfl fun i hi => by simp only [if_neg (ne_of_mem_erase hi)])
      (fun q => if box v (update (ρ q.1) j q.2) then G j q else 0)
      (Measurable.ite ((measurable_update'.comp ((hρ.comp measurable_fst).prodMk measurable_snd)) (hbm v)) (hG j)
        measurable_const)
  have hf : ∀ v, Measurable fun x : Fin T → State R n => ∏ i, m v i (x i) := fun v =>
    Finset.measurable_prod _ fun i _ => (hm v i).comp (measurable_pi_apply i)
  refine le_trans (le_trans (lintegral_mono fun x => ?_) ((lintegral_tsum fun v => ((hf v).const_mul (a v)).aemeasurable).trans
    (tsum_congr fun v => by rw [lintegral_const_mul _ (hf v), lintegral_pi_prod _ (hm v)])).le) (main.trans ?_)
  · simp only [e, ha]
    by_cases hx : ρ x ∈ C
    · obtain ⟨v, hv⟩ := (hbox _).1 (hCO hx)
      rw [Set.indicator_of_mem hx]
      exact le_trans (by rw [if_pos hv]) (ENNReal.le_tsum v)
    · rw [Set.indicator_of_notMem hx]; simp
  rw [add_assoc]
  refine add_le_add (prod_le_prod' fun j _ => ?_) ?_
  · rw [ENNReal.ofReal_mul (by positivity)]; exact mul_le_mul_right (hν j) _
  have e3 : ∀ j v x u z, S.density j (M.chal d) (fun s => a v * ∏ i, m v i (update x j s i)) u z =
      M.pieceDensity j (z - M.mul d u) * if box v (update (ρ x) j z) then
        ∏ i, l i (update x j (u, z - M.mul d u) i) else 0 := fun j v x u z => by
    change M.pieceDensity j (z - M.mul d u) * (a v * ∏ i, m v i (update x j (u, z - M.mul d u) i)).toReal = _
    rw [e, ENNReal.toReal_ofReal (by split_ifs; exacts [(hp _).1, le_rfl]), ← update_response d x j u z]
  have e4 : ∀ j x u z, M.passDensity j d x u z = M.pieceDensity j (z - M.mul d u) * if update (ρ x) j z ∈ C then
      ∏ i, l i (update x j (u, z - M.mul d u) i) else 0 := fun j x u z => by
    rw [Model.passDensity, ha, update_response, Set.indicator_apply]
  simp only [e3, e4]
  refine (sum_le_sum fun j _ => ENNReal.tsum_mul_left.trans_le (mul_le_mul_right (error_boxes M d j _ h hρ box hu hbox
    (hO.measurableSet.diff hC) (fun x u z => ∏ i, l i (update x j (u, z - M.mul d u) i)) (fun _ _ _ => hp _) (G j))
      lam)).trans ?_
  simp_rw [mul_add, sum_add_distrib]
  refine add_le_add_right ?_ _
  rw [← mul_sum, ← Measure.finsetSum_apply]
  exact (mul_le_mul_right hsmall.le _).trans ENNReal.mul_div_le

theorem localTests_holds : LocalTests := by
  intro T R n D M τ ε b₀ K κ w ⟨l, C, hl, hC, ha⟩ h hτ hc hw hW hε hk hK hTx hκ0 hκ2 hκb
  set x := gain ε K with hxd
  have hx0 : 0 < x := mul_pos (sqrt_pos.2 hε) (by positivity)
  have hT1 : 0 < 1 - T * x := sub_pos.2 hTx
  have hp1 : ∀ d, ∫⁻ y, ENNReal.ofReal (M.acc d y) ∂Measure.pi M.stateDist ≤ 1 := fun d => by
    refine (lintegral_mono fun y => ENNReal.ofReal_le_one.2 ?_).trans (by simp)
    rw [ha]
    exact Set.indicator_apply_le' (fun _ => prod_le_one₀ (fun i _ => ((hl i d).2 _).1) fun i _ => ((hl i d).2 _).2)
      fun _ => zero_le_one
  let _ : MeasurableSpace D := ⊤
  let μ : Measure D := Measure.sum fun d => M.data d • Measure.dirac d
  have hμ : ∀ f : D → ℝ≥0∞, ∫⁻ d, f d ∂μ = mean M.data f := fun f => by
    simp only [μ, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mean]
  have : IsProbabilityMeasure μ := ⟨by rw [← lintegral_one, hμ]; simp [mean]⟩
  have hp : M.passHonest = ∫⁻ d, ∫⁻ y, ENNReal.ofReal (M.acc d y) ∂Measure.pi M.stateDist ∂μ := by
    simp only [hμ, Model.passHonest, Model.pass, Model.playDist_honest]
  have h1 : M.passHonest ≤ 1 := hp.trans_le ((lintegral_mono hp1).trans (by simp))
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact h1.trans (by simp)
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hx1 : 0 < 1 - x := by nlinarith
  rcases hκ0.eq_or_lt with rfl | hκ
  · refine h1.trans (ENNReal.one_le_ofReal.2 ?_)
    rw [one_le_div hT1, neg_zero, exp_zero]
    exact (sub_le_self _ (by positivity)).trans (one_le_pow₀ ((one_le_div hx1).2 (by linarith)))
  have hb : b₀ ≠ 0 := by rintro rfl; simp at hκb; linarith
  have hL := Gauss.level_pos hK
  have hη : 0 < x / (1 - x) := by positivity
  have hkept : ∀ j, 0 ≤ M.kept j τ K κ w := fun j => by
    have := M.inverse_nonneg j hτ hw
    unfold Gauss.Model.kept; positivity
  choose G hG herr using hk
  set lam := (1 + 1 / (x / (1 - x))) * (1 + √(rarity K)) ^ 2 with hlam
  have hl' : lam * ε = x := by
    have : (1 + √(rarity K)) ^ 2 * ε = x ^ 2 := by rw [hxd, gain, mul_pow, sq_sqrt hε.le]; ring
    rw [hlam, mul_assoc, this]; field_simp; ring
  have hρ : ∏ j, ENNReal.ofReal ((1 + x / (1 - x)) * M.kept j τ K κ w) ≤
      ENNReal.ofReal ((exp (-κ) / (1 - x)) ^ T) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => mul_nonneg (by positivity) (hkept j)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, show 1 + x / (1 - x) = 1 / (1 - x) by field_simp; ring,
      div_eq_mul_one_div (exp _), mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (Gauss.Model.prod_kept_le h hτ hw hW hK hκ hκb) (by positivity)
  have main := mean_le μ (univ : Finset (Fin T)) hp1 (err := fun j d => ∫⁻ y, ∫⁻ u, ∫⁻ z,
      ENNReal.ofReal (hell (M.passDensity j d y u z) (G j d (y, z))) ∂volume ∂M.keyDist j ∂Measure.pi M.stateDist)
    (fun j _ => measurable_from_top) (b := (exp (-κ) / (1 - x)) ^ T) (lam := lam) (by positivity) (by positivity) hε.le
    (by rwa [hl', card_univ, Fintype.card_fin])
    (fun d => (local_at h hτ hc hw (Model.spread_ne hb hW) hK hκ hκ2 hη d (fun j => hl j d) (hC d) (ha d)
      fun j => hG j d).trans (add_le_add_left hρ _))
    fun j _ => by
      have := herr j
      simp only [Model.simError, Model.playDist_honest] at this
      rwa [← hp, hμ]
  rwa [hl', card_univ, Fintype.card_fin, ← hp] at main

end LowerBounds.Reject.Talk.Check
