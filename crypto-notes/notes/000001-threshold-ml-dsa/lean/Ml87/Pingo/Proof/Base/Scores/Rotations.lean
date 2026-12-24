import Ml87.Pingo.Proof.Base.Scores.Cheaters
import Ml87.Pingo.Proof.Base.Scores.Exact
import Ml87.Pingo.Proof.Base.Scores.Meets
import Ml87.Pingo.Statement.Base.Family
-- A copy of `Pingo.Scores.Proof.Rotations`, cut to what is used here.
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

end Pingo.Scores.Proof
