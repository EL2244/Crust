import LowerBounds.Reject.Talk.Check.Witness.Tail
/-! # A secret coin in the check does not help

Let the check pass with a chance that it reads from the data, the transcript and the responses, by a fresh coin of which no
party holds a share. Put the coin into the data. A proof that does not see the coin gives one that sees it, at the same error. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Check
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (Vec State hell)
open scoped ENNReal NNReal
variable {T R n J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

/-- The check passes with the chance `φ` of the responses. Its coin is put into the data. -/
def coined (P : Plain T R n J D Ω Msg) (φ : D → List Msg → (Fin T → Vec R n) → ℝ) : ThenCheck T R n J (D × ℝ) Ω Msg where
  data := P.data.prod uniform
  chal d := P.chal d.1
  width := P.width
  share := P.share
  spread := P.spread
  coins := P.coins
  next d := P.next d.1
  send j d := P.send j d.1
  verdict d := P.verdict d.1
  check d tr := {y | d.2 ≤ φ d.1 tr y}

theorem passes_coined (P : Plain T R n J D Ω Msg) (φ : D → List Msg → (Fin T → Vec R n) → ℝ) (d : D × ℝ)
    (x : Fin T → Hold R n Ω) (tr : List Msg) (k : Fin J) :
    (coined P φ).toPlain.Passes d x tr k ↔ P.Passes d.1 x tr k := by
  have h : ∀ t, (coined P φ).toPlain.run d x t = P.run d.1 x t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [Plain.run, Plain.run, ih]; rfl
  simp only [Plain.Passes, h]; rfl

/-- A proof that does not see the coin of the check gives one that sees it, at the same error. -/
theorem secret_coin [Countable Msg] {P : Plain T R n J D Ω Msg} (hP : P.Ok) {φ : D → List Msg → (Fin T → Vec R n) → ℝ}
    (hφ : ∀ tr, Measurable fun p : D × (Fin T → Vec R n) => φ p.1 tr p.2) (h0 : ∀ d tr y, 0 ≤ φ d tr y)
    (h1 : ∀ d tr y, φ d tr y ≤ 1) {ε : ℝ}
    (hk : P.toSetting.KeyFree (fun j d x tr k s => P.chance j d x tr k s * ENNReal.ofReal
      (φ d tr (update (resp P.toSetting (P.chal d k) x) j (s.2 + P.gauss.mul (P.chal d k) s.1)))) (coined P φ).pass ε) :
    (coined P φ).KeyFree ε := fun j => by
  classical
  obtain ⟨G, hG, he⟩ := hk j
  let f := fun tr k (p : D × (Fin T → Hold R n Ω) × Vec R n) => φ p.1 tr (update (resp P.toSetting (P.chal p.1 k) p.2.1) j p.2.2)
  have hf : ∀ tr k, Measurable (f tr k) := fun tr k => by
    have h1 : Measurable fun p : D × (Fin T → Hold R n Ω) × Vec R n => resp P.toSetting (P.chal p.1 k) p.2.1 := by
      refine Measurable.of_eval fun i => ?_
      have hi : Measurable fun p : D × (Fin T → Hold R n Ω) × Vec R n => (p.2.1 i).1 :=
        ((measurable_pi_apply i).comp measurable_snd.fst).fst
      exact hi.snd.add (Measurable.of_eval fun rk => Finset.measurable_sum _ fun b _ =>
        ((hP.1.2.2 k rk.2 b).comp measurable_fst).mul ((measurable_pi_apply (rk.1, b)).comp hi.fst))
    have h2 : Measurable fun p : D × (Fin T → Hold R n Ω) × Vec R n =>
        update (resp P.toSetting (P.chal p.1 k) p.2.1) j p.2.2 := measurable_update'.comp (h1.prodMk measurable_snd.snd)
    have h3 := (hφ tr).comp (measurable_fst.prodMk h2)
    exact h3
  have hπ : Measurable fun p : (D × ℝ) × (Fin T → Hold R n Ω) × Vec R n => (p.1.1, p.2) :=
    measurable_fst.fst.prodMk measurable_snd
  refine ⟨fun tr k p => if p.1.2 ≤ f tr k (p.1.1, p.2) then G tr k (p.1.1, p.2) / f tr k (p.1.1, p.2) else 0,
    fun tr k => Measurable.ite (measurableSet_le measurable_fst.snd ((hf tr k).comp hπ))
      (((hG tr k).comp hπ).div ((hf tr k).comp hπ)) measurable_const, le_trans ?_ he⟩
  refine (lintegral_prod_le _).trans (lintegral_mono fun d => ?_)
  let h := fun tr k (q : (Fin T → Hold R n Ω) × Vec R n × Vec R n) => ENNReal.ofReal (hell
    (P.density j (P.chal d k) (P.chance j d q.1 tr k) q.2.1 q.2.2) (G tr k (d, q.1, q.2.2) / f tr k (d, q.1, q.2.2)))
  have hι : Measurable fun q : (Fin T → Hold R n Ω) × Vec R n × Vec R n => (d, q.1, q.2.2) :=
    measurable_const.prodMk (measurable_fst.prodMk measurable_snd.snd)
  have hh : ∀ tr k, Measurable (h tr k) := fun tr k => by
    have hb : Measurable fun q : (Fin T → Hold R n Ω) × Vec R n × Vec R n => q.2.2 - P.gauss.mul (P.chal d k) q.2.1 :=
      measurable_snd.snd.sub ((P.gauss.measurable_mul _).comp measurable_snd.fst)
    have h1 : Measurable fun q : (Fin T → Hold R n Ω) × Vec R n × Vec R n =>
        (d, q.1, (q.2.1, q.2.2 - P.gauss.mul (P.chal d k) q.2.1)) :=
      measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.fst.prodMk hb))
    have h2 := (Plain.measurable_chance hP j tr k).comp h1
    exact Gauss.measurable_hell (((P.gauss.measurable_pieceDensity j).comp hb).mul h2.ennreal_toReal)
      (((hG tr k).comp hι).div ((hf tr k).comp hι))
  let K := fun tr k (q : ((ℝ × (Fin T → Hold R n Ω)) × Vec R n) × Vec R n) =>
    if q.1.1.1 ≤ f tr k (d, q.1.1.2, q.2) then h tr k (q.1.1.2, q.1.2, q.2) else 0
  have hσ : Measurable fun q : ((ℝ × (Fin T → Hold R n Ω)) × Vec R n) × Vec R n => (q.1.1.2, q.1.2, q.2) :=
    measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hK : ∀ tr k, Measurable (K tr k) := fun tr k => Measurable.ite
    (measurableSet_le measurable_fst.fst.fst (((hf tr k).comp hι).comp hσ)) ((hh tr k).comp hσ) measurable_const
  have m1 := fun tr k => (hK tr k).lintegral_prod_right' (ν := volume)
  have m2 : ∀ tr, Measurable fun q : (ℝ × (Fin T → Hold R n Ω)) × Vec R n => ∑ k, ∫⁻ z, K tr k (q, z) :=
    fun tr => Finset.measurable_sum _ fun k _ => m1 tr k
  have m3 := Measurable.tsum (L := .unconditional _) m2
  have m4 := m3.lintegral_prod_right' (ν := P.gauss.keyDist j)
  have := Setting.prob_play hP.1
  calc _ = ∫⁻ r, ∫⁻ x, ∫⁻ u, ∑' tr, ∑ k, ∫⁻ z, K tr k (((r, x), u), z) ∂volume ∂P.gauss.keyDist j ∂P.play ∂uniform := by
        refine lintegral_congr fun r => lintegral_congr fun x => lintegral_congr fun u => tsum_congr fun tr =>
          Finset.sum_congr rfl fun k _ => lintegral_congr fun z => ?_
        have e : (coined P φ).chance j (d, r) x tr k (u, z - P.gauss.mul (P.chal d k) u) =
            P.coins j {ω | P.Passes d (update x j ((u, z - P.gauss.mul (P.chal d k) u), ω)) tr k ∧ r ≤ f tr k (d, x, z)} := by
          refine congrArg (P.coins j) (Set.ext fun ω => and_congr (passes_coined P φ _ _ _ _) ?_)
          simp only [f]
          rw [← resp_update (S := P.toSetting) (P.chal d k) x j u z ω]; rfl
        change ENNReal.ofReal (hell (P.gauss.pieceDensity j (z - P.gauss.mul (P.chal d k) u) *
          ((coined P φ).chance j (d, r) x tr k (u, z - P.gauss.mul (P.chal d k) u)).toReal) _) = _
        simp only [e, K]
        split_ifs with hc
        · simp only [hc, and_true]; rfl
        · simp [hc, hell]
    _ ≤ _ := by
        rw [lintegral_lintegral_swap m4.aemeasurable]
        refine lintegral_mono fun x => ?_
        have a1 : Measurable fun q : ℝ × Vec R n => ((q.1, x), q.2) :=
          (measurable_fst.prodMk measurable_const).prodMk measurable_snd
        refine (lintegral_lintegral_swap (f := fun r u => ∑' tr, ∑ k, ∫⁻ z, K tr k (((r, x), u), z))
          (m3.comp a1).aemeasurable).le.trans (lintegral_mono fun u => ?_)
        have a2 : Measurable fun r : ℝ => ((r, x), u) := (measurable_id.prodMk measurable_const).prodMk measurable_const
        refine (lintegral_tsum fun tr => ((m2 tr).comp a2).aemeasurable).le.trans (ENNReal.tsum_le_tsum fun tr => ?_)
        refine (lintegral_finsetSum _ fun k _ => (m1 tr k).comp a2).le.trans (Finset.sum_le_sum fun k _ => ?_)
        have a3 : Measurable fun q : ℝ × Vec R n => (((q.1, x), u), q.2) := (a2.comp measurable_fst).prodMk measurable_snd
        refine (lintegral_lintegral_swap (f := fun r z => K tr k (((r, x), u), z))
          ((hK tr k).comp a3).aemeasurable).le.trans (lintegral_mono fun z => ?_)
        have e : (fun r => K tr k (((r, x), u), z)) =
            {r | r ≤ f tr k (d, x, z)}.indicator fun _ => h tr k (x, u, z) := by
          funext r; simp only [K, Set.indicator, mem_ofPred_eq]
        have f0 : 0 ≤ f tr k (d, x, z) := h0 _ _ _
        beta_reduce
        have hs : MeasurableSet {r : ℝ | r ≤ f tr k (d, x, z)} := measurableSet_Iic
        have hu : uniform {r : ℝ | r ≤ f tr k (d, x, z)} = ENNReal.ofReal (f tr k (d, x, z)) := uniform_le (h1 _ _ _)
        rw [e]
        refine (lintegral_indicator_const hs _).le.trans ?_
        rw [hu]
        rcases f0.eq_or_lt with hz | hz
        · rw [← hz]; simp
        · simp only [h]
          rw [mul_comm, ← ENNReal.ofReal_mul f0, ← Gauss.hell_mul f0, mul_div_cancel₀ _ hz.ne']
          refine le_of_eq ?_
          simp only [Setting.density, sub_add_cancel, ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 _ _ _), f]
          congr 2; ring

/-- So a check with a secret coin keeps the count at 17 parties. -/
theorem secret_coin_count [Countable Msg] {P : Plain 17 11 256 1 D Ω Msg} (hP : P.Ok) (hM : Mldsa65 P.toSetting)
    {φ : D → List Msg → (Fin 17 → Vec 11 256) → ℝ}
    (hφ : ∀ tr, Measurable fun p : D × (Fin 17 → Vec 11 256) => φ p.1 tr p.2) (h0 : ∀ d tr y, 0 ≤ φ d tr y)
    (h1 : ∀ d tr y, φ d tr y ≤ 1)
    (hk : P.toSetting.KeyFree (fun j d x tr k s => P.chance j d x tr k s * ENNReal.ofReal
      (φ d tr (update (resp P.toSetting (P.chal d k) x) j (s.2 + P.gauss.mul (P.chal d k) s.1)))) (coined P φ).pass
        (1 / 2 ^ 64)) : (coined P φ).pass ≤ 1 / 60000 := by
  have := hP.1.1
  refine (attemptsMldsa65 (D × ℝ) Ω Msg).2.2 _ ⟨⟨⟨inferInstanceAs (IsProbabilityMeasure (P.data.prod uniform)), hP.1.2.1,
    fun k a b => (hP.1.2.2 k a b).comp measurable_fst⟩, fun tr a => measurable_fst (hP.2.1 tr a),
    fun tr a => measurable_fst (hP.2.2.1 tr a), fun j tr m => (measurable_fst.fst.prodMk measurable_snd) (hP.2.2.2 j tr m)⟩,
    fun tr => measurableSet_le measurable_fst.snd ((hφ tr).comp (measurable_fst.fst.prodMk measurable_snd))⟩
    ⟨hM.1, hM.2.1, fun d k => hM.2.2.1 d.1 k, hM.2.2.2⟩ (secret_coin hP hφ h0 h1 hk)

end LowerBounds.Reject.Talk.Check
