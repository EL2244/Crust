import LowerBounds.Reject.Talk.Witness.Local
/-! # The premises can be met, and wide key parts cannot be dropped

At ML-DSA-65's numbers, with equal pieces, key parts at the hard pair `(1.41, 6.3)` and any distribution of challenges,
the local cut spoken in turn meets every premise of `AttemptsMldsa65`. With key parts of width 0 the protocol with no
message that always passes is key-free with no error. -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (Vec State hell negacyclic width65 equal65 moment_equal)
open scoped ENNReal NNReal

variable {D : Type} [MeasurableSpace D]

/-- `T` parties with equal pieces, key parts of deviations `ρ₁` and `ρ₂` on the two blocks, and uniform coins. -/
def setting65 (T : ℕ) (data : Measure D) (c : D → Fin 256 → ℤ) (ρ₁ ρ₂ : ℝ) : Setting T 11 256 1 D ℝ where
  data := data
  chal d _ := negacyclic (c d)
  width := width65
  share _ _ := 1 / T
  spread _ r := if r.val < 5 then ρ₁ else ρ₂
  coins _ := uniform

/-- The local cut at level `g`, spoken in turn. -/
def turns65 (T : ℕ) (data : Measure D) (c : D → Fin 256 → ℤ) (g : ℝ) : Plain T 11 256 1 D ℝ Bool :=
  turns (setting65 T data c 6.3 1.41) (cutKeep (setting65 T data c 6.3 1.41) g)

variable {T : ℕ} {data : Measure D} {c : D → Fin 256 → ℤ} {ρ₁ ρ₂ : ℝ}

theorem ok_setting65 [IsProbabilityMeasure data] (hm : Measurable c) : (setting65 T data c ρ₁ ρ₂).Ok := by
  refine ⟨‹_›, fun _ => inferInstanceAs (IsProbabilityMeasure uniform), fun k a b => ?_⟩
  have h : Measurable fun d => (c d (a - b) : ℝ) :=
    (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp ((measurable_pi_apply _).comp hm)
  simp only [setting65, negacyclic]
  split_ifs
  exacts [h, h.neg]

theorem pieces_setting65 (hT : 0 < T) : (setting65 T data c ρ₁ ρ₂).gauss.PiecesOk :=
  Gauss.piecesOk_equal (data := PMF.pure ()) (c := fun _ _ => 0) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (acc := fun _ _ => 0) hT

theorem mldsa65_setting65 (hT : 0 < T) (hc : ∀ d, IsChallenge (c d)) : Mldsa65 (setting65 T data c 6.3 1.41) :=
  ⟨pieces_setting65 hT, rfl, fun d _ => ⟨c d, hc d, rfl⟩,
    (Gauss.mldsa65_equal (T := T) (data := PMF.pure ()) (c := fun _ k => if k.val < 49 then 1 else 0)
      (acc := fun _ _ => 0) hT (fun _ => by unfold IsChallenge; decide +kernel)
      fun _ => ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩).2.2.2.2⟩

theorem turns_ok [IsProbabilityMeasure data] (hT : 0 < T) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) {g μ : ℝ}
    {s N : ℕ} (hg : 0 ≤ g) (hs : 0 < s) (hμ0 : 0 ≤ μ)
    (hμ : ∀ d j, ∫⁻ x, ENNReal.ofReal ((equal65 T (PMF.pure ()) (fun _ => c d) 6.3 1.41 fun _ _ => 0).ratio j () x ^ (s + 1))
      ∂(equal65 T (PMF.pure ()) (fun _ => c d) 6.3 1.41 fun _ _ => 0).stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ / (2.7182818283 * s) ^ 2 ≤ 1 / 2 ^ 64 * (g - g ^ (s + 1) * μ)) (hN : 0 < N)
    (h0 : 0 ≤ g - g ^ (s + 1) * μ) (hp : 1 / (N : ℝ) ≤ (g - g ^ (s + 1) * μ) ^ T) :
    (turns65 T data c g).Ok ∧ Mldsa65 (turns65 T data c g).toSetting ∧ (turns65 T data c g).KeyFree (1 / 2 ^ 64) ∧
      1 / (N : ℝ≥0∞) ≤ (turns65 T data c g).pass := by
  obtain ⟨h1, h2, h3⟩ := cut_turns (S := setting65 T data c 6.3 1.41) (ok_setting65 hm) rfl (pieces_setting65 hT) hg hs
    (by norm_num) hμ0 (fun j d => hμ d j) (Gauss.error_le hs (by positivity) he)
  exact ⟨h1, mldsa65_setting65 hT hc, h2,
    (Gauss.one_div_le_ofReal hN hp).trans ((ENNReal.ofReal_pow h0 T).trans_le h3)⟩

/-- The local cut, spoken in turn, meets the premises and passes once in 250, 15,200 and 1,950,000 attempts. -/
theorem witness_turns (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c)
    (hc : ∀ d, IsChallenge (c d)) :
    ((turns65 9 data c 0.5429).Ok ∧ Mldsa65 (turns65 9 data c 0.5429).toSetting ∧
      (turns65 9 data c 0.5429).KeyFree (1 / 2 ^ 64) ∧ 1 / ((250 : ℕ) : ℝ≥0∞) ≤ (turns65 9 data c 0.5429).pass) ∧
    ((turns65 13 data c 0.477).Ok ∧ Mldsa65 (turns65 13 data c 0.477).toSetting ∧
      (turns65 13 data c 0.477).KeyFree (1 / 2 ^ 64) ∧ 1 / ((15200 : ℕ) : ℝ≥0∞) ≤ (turns65 13 data c 0.477).pass) ∧
    ((turns65 17 data c 0.4267).Ok ∧ Mldsa65 (turns65 17 data c 0.4267).toSetting ∧
      (turns65 17 data c 0.4267).KeyFree (1 / 2 ^ 64) ∧
      1 / ((1950000 : ℕ) : ℝ≥0∞) ≤ (turns65 17 data c 0.4267).pass) := by
  refine ⟨turns_ok (s := 86) ?_ hm hc ?_ ?_ ?_ (fun d j => moment_equal ?_ (fun _ => hc d) 86 (y₁ := 0.5826)
      (y₂ := 0.4645) (X₁ := 4.102) (X₂ := 7.412) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j ()) ?_ ?_ ?_ ?_,
    turns_ok (s := 72) ?_ hm hc ?_ ?_ ?_ (fun d j => moment_equal ?_ (fun _ => hc d) 72 (y₁ := 0.5765)
      (y₂ := 0.4566) (X₁ := 4.216) (X₂ := 7.752) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j ()) ?_ ?_ ?_ ?_,
    turns_ok (s := 63) ?_ hm hc ?_ ?_ ?_ (fun d j => moment_equal ?_ (fun _ => hc d) 63 (y₁ := 0.5751)
      (y₂ := 0.4549) (X₁ := 4.243) (X₂ := 7.828) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j ()) ?_ ?_ ?_ ?_⟩ <;> norm_num

/-- The protocol with no message that always passes. -/
def silent (S : Setting T 11 256 1 D ℝ) : Plain T 11 256 1 D ℝ Bool where
  toSetting := S
  next _ _ := none
  send _ _ _ _ := true
  verdict _ _ := some 0

theorem passes_silent (S : Setting T 11 256 1 D ℝ) (d : D) (x : Fin T → Hold 11 256 ℝ) (tr : List Bool) (k : Fin 1) :
    (silent S).Passes d x tr k ↔ tr = [] := by
  have h : ∀ t, (silent S).run d x t = [] := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [Plain.run]; exact ih
  simp [Plain.Passes, h, eq_comm, show ∀ tr, (silent S).next d tr = none from fun _ => rfl,
    show ∀ tr, (silent S).verdict d tr = some 0 from fun _ => rfl, Subsingleton.elim k 0]

/-- With key parts of width 0, the protocol with no message that always passes is key-free with no error. It meets
every premise of the counts but the hardness of key parts. -/
theorem control_narrow (hT : 0 < T) (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hch : ∀ d, IsChallenge (c d)) :
    let P := silent (setting65 T data c 0 0)
    P.Ok ∧ P.gauss.PiecesOk ∧ P.width = width65 ∧ (∀ d k, ∃ c, IsChallenge c ∧ P.chal d k = negacyclic c) ∧
      (∀ ε, P.KeyFree ε) ∧ P.pass = 1 := by
  set S := setting65 T data c 0 0
  have hc : ∀ j, IsProbabilityMeasure (S.coins j) := fun _ => inferInstanceAs (IsProbabilityMeasure uniform)
  refine ⟨⟨ok_setting65 hm, fun _ a => MeasurableSet.const (none = a), fun _ a => MeasurableSet.const (some 0 = a),
    fun _ _ m => MeasurableSet.const (true = m)⟩, pieces_setting65 hT, rfl, fun d _ => ⟨c d, hch d, rfl⟩,
    fun ε j => ⟨fun tr _ p =>
      if tr = [] then S.gauss.pieceDensity j p.2.2 else 0, fun tr _ => ?_, ?_⟩, ?_⟩
  · beta_reduce
    split_ifs
    exacts [(S.gauss.measurable_pieceDensity j).comp measurable_snd.snd, measurable_const]
  · have hk : ∀ᵐ u ∂S.gauss.keyDist j, u = 0 := by
      refine Measure.ae_eq_pi (f := fun _ a => a) (f' := fun _ _ => 0) fun i => ?_
      simp only [S, setting65, Setting.gauss, ite_self]; simp [Filter.EventuallyEq]
    have e : ∀ d x, ∫⁻ u, ∑' tr, ∑ k, ∫⁻ z, ENNReal.ofReal (hell (S.density j (S.chal d k)
        ((silent S).chance j d x tr k) u z) (if tr = [] then S.gauss.pieceDensity j z else 0)) ∂volume
          ∂S.gauss.keyDist j = 0 := fun d x => by
      refine (lintegral_congr_ae (hk.mono fun u hu => ?_)).trans lintegral_zero
      have h0 : ∀ C, S.gauss.mul C 0 = 0 := fun C => by funext i; simp [Gauss.Model.mul]
      have h1 : ∀ tr k s, (silent S).chance j d x tr k s = if tr = [] then 1 else 0 := fun tr k s => by
        change S.coins j _ = _
        simp only [passes_silent]; split_ifs with h <;> simp [h]
      refine ENNReal.tsum_eq_zero.2 fun tr => ?_
      by_cases ht : tr = [] <;> simp [hu, Setting.density, h0, h1, hell, ht]
    exact le_of_eq_of_le ((lintegral_congr fun d => (lintegral_congr (e d)).trans lintegral_zero).trans lintegral_zero)
      zero_le
  · have : IsProbabilityMeasure S.play := by unfold Setting.play; infer_instance
    have hd : IsProbabilityMeasure S.data := ‹IsProbabilityMeasure data›
    change ∫⁻ d, S.play _ ∂S.data = 1
    simp [passes_silent]

end LowerBounds.Reject.Talk
