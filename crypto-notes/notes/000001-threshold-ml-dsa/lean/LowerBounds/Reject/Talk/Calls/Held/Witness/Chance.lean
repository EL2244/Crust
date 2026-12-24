import LowerBounds.Reject.Talk.Calls.Held.Witness.Pairs
/-! # The chances in the protocol of eight pairs -/
noncomputable section
namespace LowerBounds.Reject.Talk.Held
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell negacyclic width65 lintegral_pi_prod)
open scoped ENNReal

variable {D : Type} [MeasurableSpace D] {data : Measure D} {c : D → Fin 256 → ℤ} {keep : D → State 11 256 → ℝ}

/-- The chance that all signers without party `j` keep, given what the coalition knows. -/
def rest (keep : D → State 11 256 → ℝ) (j : Fin 17) (d : D) (t : Fin 8 → State 11 256) (x : Fin 17 → Hold 11 256 ℝ) : ℝ :=
  (if j = 16 ∨ (x 16).2 ≤ keep d (x 16).1 then 1 else 0) * ∏ b, if j ∈ pair b then 1 else keep d (t b)

omit [MeasurableSpace D] in
theorem rest_nonneg (h0 : ∀ d s, 0 ≤ keep d s) (j : Fin 17) (d : D) (t : Fin 8 → State 11 256)
    (x : Fin 17 → Hold 11 256 ℝ) : 0 ≤ rest keep j d t x :=
  mul_nonneg (by split_ifs <;> norm_num) (prod_nonneg fun b _ => by split_ifs; exacts [zero_le_one, h0 _ _])

theorem measurable_rest (hk : Measurable fun p : D × State 11 256 => keep p.1 p.2) (j : Fin 17) :
    Measurable fun p : (D × (Fin 8 → State 11 256)) × (Fin 17 → Hold 11 256 ℝ) => rest keep j p.1.1 p.1.2 p.2 := by
  have h16 : Measurable fun p : (D × (Fin 8 → State 11 256)) × (Fin 17 → Hold 11 256 ℝ) => p.2 16 :=
    (measurable_pi_apply 16).comp measurable_snd
  refine Measurable.mul (Measurable.ite ((MeasurableSet.const (j = 16)).union
    (measurableSet_le h16.snd (hk.comp (measurable_fst.fst.prodMk h16.fst)))) measurable_const measurable_const)
    (Finset.measurable_prod _ fun b _ => ?_)
  split_ifs
  exacts [measurable_const, hk.comp (measurable_fst.fst.prodMk ((measurable_pi_apply b).comp measurable_fst.snd))]

theorem tapes_pairs : (pairs data c keep).tapes = Measure.pi fun _ : Fin 8 => law.prod uniform :=
  Measure.infinitePi_eq_pi fun _ : Fin 8 => law.prod uniform

theorem tapes_le {a : Fin 8 → ℝ} (h1 : ∀ b, a b ≤ 1) :
    (pairs data c keep).tapes {γ | ∀ b, (γ b).2 ≤ a b} = ∏ b, ENNReal.ofReal (a b) := by
  have e : {γ : Fin 8 → State 11 256 × ℝ | ∀ b, (γ b).2 ≤ a b} = Set.univ.pi fun b => Set.univ ×ˢ {ω | ω ≤ a b} := by
    ext γ; simp
  rw [tapes_pairs, e, Measure.pi_pi]
  exact prod_congr rfl fun b _ => by rw [Measure.prod_prod, measure_univ, one_mul, uniform_le (h1 b)]

theorem law_keep {k : State 11 256 → ℝ} (hk : Measurable k) (h1 : ∀ s, k s ≤ 1) :
    law.prod uniform {p | p.2 ≤ k p.1} = ∫⁻ s, ENNReal.ofReal (k s) ∂law := by
  have hK : MeasurableSet {p : State 11 256 × ℝ | p.2 ≤ k p.1} := measurableSet_le measurable_snd (hk.comp measurable_fst)
  rw [Measure.prod_apply hK]
  exact lintegral_congr fun s => uniform_le (h1 s)

instance (j : Fin 17) : IsProbabilityMeasure ((pairs data c keep).fresh j) := by
  unfold fresh gaussState; infer_instance

theorem fresh_none {j : Fin 17} (hj : j ≠ 16) : ∀ᵐ f ∂(pairs data c keep).fresh j, f none = 0 := by
  have : ∀ e, IsProbabilityMeasure (gaussState (n := 256) ((pairs data c keep).keyVar j e)
      ((pairs data c keep).pieceVar j e)) := fun e => by unfold gaussState; infer_instance
  refine (measurePreserving_eval _ none).quasiMeasurePreserving.ae (p := fun s => s = 0) ?_
  have e : gaussState (n := 256) ((pairs data c keep).keyVar j none) ((pairs data c keep).pieceVar j none) =
      Measure.dirac 0 := by
    have h : (Measure.pi fun _ : Fin 11 × Fin 256 => Measure.dirac (0 : ℝ)) = Measure.dirac 0 :=
      Measure.pi_eq fun s hs => by
        by_cases h : ∀ i, (0 : ℝ) ∈ s i
        · simp [h]
        · obtain ⟨i, hi⟩ := not_forall.1 h
          rw [prod_eq_zero (mem_univ i) (by simp [hi]), Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
            Set.indicator_of_notMem fun h' : (0 : Fin 11 × Fin 256 → ℝ) ∈ Set.univ.pi s => hi (h' i trivial)]
    simp [gaussState, keyVar, pieceVar, pairs, hj, h, Measure.dirac_prod_dirac, Prod.mk_zero_zero]
  rw [e]; simp

theorem chance_pairs (h0 : ∀ d s, 0 ≤ keep d s) (h1 : ∀ d s, keep d s ≤ 1) (j : Fin 17) (d : D)
    (x : Fin 17 → Hold 11 256 ℝ) (t : Fin 8 → State 11 256) (v : Log 17 Bool) (k : Fin 1) (s : State 11 256) :
    ((pairs data c keep).chance j d x t v k s).toReal = if v = yes 17 9 then rest keep j d t x * keep d s else 0 := by
  have hp : IsProbabilityMeasure (pairs data c keep).tapes := by rw [tapes_pairs]; infer_instance
  have hc : (pairs data c keep).coins j = uniform := rfl
  have hb : (pairs data c keep).parties = pair := rfl
  simp only [chance, pairs_passes, hc, hb, and_assoc, exists_eq_left, see_yes]
  split_ifs with hv
  swap
  · simp [Ne.symm hv]
  simp only [hv, and_true]
  rcases cases_party j with rfl | ⟨hj, a, ha⟩
  · have hn : ∀ b, (16 : Fin 17) ∉ pair b := by decide
    simp only [update_self, fit_top, hn, if_false, rest, true_or, if_true, one_mul]
    have e : {p : ((Option (Fin 8) → State 11 256) × ℝ) × (Fin 8 → State 11 256 × ℝ) |
        p.1.2 ≤ keep d s ∧ ∀ b, (p.2 b).2 ≤ keep d (t b)} =
        (Set.univ ×ˢ {ω | ω ≤ keep d s}) ×ˢ {γ | ∀ b, (γ b).2 ≤ keep d (t b)} := by ext p; simp
    rw [e, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, uniform_le (h1 d s), tapes_le fun b => h1 d _,
      ← ENNReal.ofReal_prod_of_nonneg fun b _ => h0 d _, ← ENNReal.ofReal_mul (h0 d s),
      ENNReal.toReal_ofReal (mul_nonneg (h0 d s) (prod_nonneg fun b _ => h0 d _)), mul_comm]
  have hab : ∀ b, j ∈ pair b ↔ b = a := fun b => by
    simp only [pair, mem_filter, mem_univ, true_and] at ha ⊢
    rw [ha, Fin.ext_iff, eq_comm]
  simp only [update_of_ne hj.symm, rest, hj, false_or]
  split_ifs with hx
  swap
  · simp [hx]
  simp only [hx, true_and, one_mul]
  have hae : ∀ᵐ p ∂(((pairs data c keep).fresh j).prod uniform).prod (pairs data c keep).tapes, p.1.1 none = 0 :=
    (measurePreserving_fst.comp measurePreserving_fst).quasiMeasurePreserving.ae (fresh_none hj)
  rw [measure_congr (t := Set.univ ×ˢ {γ | ∀ b, (γ b).2 ≤ keep d (update t a s b)}) (hae.mono fun p hp => ?_),
    Measure.prod_prod, measure_univ, one_mul, tapes_le fun b => h1 d _,
    ← ENNReal.ofReal_prod_of_nonneg fun b _ => h0 d _, ENNReal.toReal_ofReal (prod_nonneg fun b _ => h0 d _),
    ← prod_erase_mul _ _ (mem_univ a), ← prod_erase_mul _ _ (mem_univ a), update_self, if_pos ha, mul_one]
  · congr 1
    exact prod_congr rfl fun b hb => by
      rw [update_of_ne (ne_of_mem_erase hb), if_neg (mt (hab b).1 (ne_of_mem_erase hb))]
  · refine propext (Iff.trans (forall_congr' fun b => ?_) (and_iff_right trivial).symm)
    by_cases hb : b = a
    · subst hb; rw [if_pos ha, fit_pair hj ha s hp, update_self]
    · rw [if_neg (mt (hab b).1 hb), update_of_ne hb]

theorem state_top : (pairs data c keep).gauss.stateDist 16 = law := rfl

theorem pass_pairs (hk : Measurable fun p : D × State 11 256 => keep p.1 p.2) (h1 : ∀ d s, keep d s ≤ 1) :
    (pairs data c keep).pass = ∫⁻ d, (∫⁻ s, ENNReal.ofReal (keep d s) ∂law) ^ 9 ∂data := by
  refine lintegral_congr fun d => ?_
  have hk' : Measurable (keep d) := hk.comp measurable_prodMk_left
  have hK : MeasurableSet {p : State 11 256 × ℝ | p.2 ≤ keep d p.1} :=
    measurableSet_le measurable_snd (hk'.comp measurable_fst)
  have e : {p : (Fin 17 → Hold 11 256 ℝ) × (Fin 8 → State 11 256 × ℝ) | ∃ l k, (pairs data c keep).Passes d p.1 p.2 l k} =
      ((fun x => x 16) ⁻¹' {p | p.2 ≤ keep d p.1}) ×ˢ Set.univ.pi fun _ => {p | p.2 ≤ keep d p.1} := by
    ext p; simp [pairs_passes]
  have : ∀ j, IsProbabilityMeasure ((pairs data c keep).coins j) := fun _ => inferInstanceAs (IsProbabilityMeasure uniform)
  rw [e, tapes_pairs, Measure.prod_prod, Measure.pi_pi, Setting.play,
    (measurePreserving_eval _ 16).measure_preimage hK.nullMeasurableSet]
  change law.prod uniform _ * _ = _
  rw [prod_const, card_univ, Fintype.card_fin, law_keep hk' (h1 d), ← pow_succ']

theorem mean_rest (hk : Measurable fun p : D × State 11 256 => keep p.1 p.2) (h0 : ∀ d s, 0 ≤ keep d s)
    (h1 : ∀ d s, keep d s ≤ 1) (j : Fin 17) (d : D) :
    ∫⁻ t, ∫⁻ x, ENNReal.ofReal (rest keep j d t x) ∂(pairs data c keep).play ∂(pairs data c keep).terms =
      (∫⁻ s, ENNReal.ofReal (keep d s) ∂law) ^ 8 := by
  have hk' : Measurable (keep d) := hk.comp measurable_prodMk_left
  have hK : MeasurableSet {p : State 11 256 × ℝ | p.2 ≤ keep d p.1} :=
    measurableSet_le measurable_snd (hk'.comp measurable_fst)
  have : ∀ j, IsProbabilityMeasure ((pairs data c keep).coins j) := fun _ => inferInstanceAs (IsProbabilityMeasure uniform)
  have : IsProbabilityMeasure (pairs data c keep).play := by unfold Setting.play; infer_instance
  have hf : ∀ b, Measurable fun s => ENNReal.ofReal (if j ∈ pair b then 1 else keep d s) := fun b => by
    split_ifs; exacts [measurable_const, hk'.ennreal_ofReal]
  have e : ∀ t x, ENNReal.ofReal (rest keep j d t x) =
      ENNReal.ofReal (if j = 16 ∨ (x 16).2 ≤ keep d (x 16).1 then 1 else 0) *
        ∏ b, ENNReal.ofReal (if j ∈ pair b then 1 else keep d (t b)) := fun t x => by
    rw [rest, ENNReal.ofReal_mul (by split_ifs <;> norm_num),
      ENNReal.ofReal_prod_of_nonneg fun b _ => by split_ifs; exacts [zero_le_one, h0 _ _]]
  have hP : ∀ t : Fin 8 → State 11 256, ∏ b, ENNReal.ofReal (if j ∈ pair b then 1 else keep d (t b)) ≠ ∞ := fun t =>
    ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hm : Measurable fun t : Fin 8 → State 11 256 => ∏ b, ENNReal.ofReal (if j ∈ pair b then 1 else keep d (t b)) :=
    Finset.measurable_prod _ fun b _ => (hf b).comp (measurable_pi_apply b)
  simp_rw [e]
  rw [lintegral_congr fun t => lintegral_mul_const' _ _ (hP t), lintegral_const_mul _ hm]
  change _ * ∫⁻ t, _ ∂(Measure.pi fun _ : Fin 8 => law) = _
  rw [lintegral_pi_prod (fun _ => law) hf]
  rcases cases_party j with rfl | ⟨hj, a, ha⟩
  · have hn : ∀ b, (16 : Fin 17) ∉ pair b := by decide
    simp [hn]
  have hab : ∀ b, j ∈ pair b ↔ b = a := fun b => by
    simp only [pair, mem_filter, mem_univ, true_and] at ha ⊢
    rw [ha, Fin.ext_iff, eq_comm]
  have e1 : ∫⁻ x, ENNReal.ofReal (if j = 16 ∨ (x 16).2 ≤ keep d (x 16).1 then 1 else 0) ∂(pairs data c keep).play =
      ∫⁻ s, ENNReal.ofReal (keep d s) ∂law := by
    rw [← law_keep hk' (h1 d), ← lintegral_indicator_one hK]
    refine Eq.trans (lintegral_congr fun x => ?_) ((measurePreserving_eval
      (fun j => ((pairs data c keep).gauss.stateDist j).prod ((pairs data c keep).coins j)) 16).lintegral_comp
        (measurable_one.indicator hK))
    by_cases hx : (x 16).2 ≤ keep d (x 16).1 <;> simp [hj, hx, Function.eval]
  rw [e1, ← mul_prod_erase _ _ (mem_univ a), prod_congr rfl (g := fun _ => ∫⁻ s, ENNReal.ofReal (keep d s) ∂law)
    fun b hb => by simp only [if_neg (mt (hab b).1 (ne_of_mem_erase hb))]]
  simp only [if_pos ha, ENNReal.ofReal_one, lintegral_const, measure_univ, one_mul, prod_const, card_erase_of_mem (mem_univ a),
    card_univ, Fintype.card_fin]
  rw [← pow_succ']

end LowerBounds.Reject.Talk.Held
