import LowerBounds.Reject.Talk.Block.Choice.Witness.Pieces
import LowerBounds.Reject.Talk.Block.Witness.Retry
/-! # The factor `J` cannot be struck

One party has two attempts with different shares of the variance. It tries the first, and after a drop it goes on to the
second with a chance that makes this step independent of its key part. Its message reads the key part and both pieces.
The gain is that of a second try on a fresh piece. No gain from the choice of a split itself is shown. -/
set_option exponentiation.threshold 400
noncomputable section
namespace LowerBounds.Reject.Talk.Block.Choice
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (Vec State hell cut_bounds Weights level gain discount)
open scoped ENNReal

variable {R n : ℕ} (S : Setting 1 R n 1 Unit ℝ) (sh g : Fin 2 → ℝ)

local instance : MeasurableSpace (Option (Fin 2)) := ⊤

/-- The setting of attempt `k`. -/
def St (k : Fin 2) : Setting 1 R n 1 Unit ℝ := { S with share := fun _ _ => sh k }

/-- The party's one message: the attempt that it keeps, if any. -/
def say2 (h : Hold R n ((Fin 2 → Vec R n) × ℝ × ℝ)) : Option (Fin 2) :=
  if h.2.2.1 ≤ kp (St S sh 0) (g 0) (h.1.1, h.2.1 0) then some 0
  else if h.2.2.2 ≤ (1 - g 0) / (1 - av (St S sh 0) (g 0) h.1.1) * kp (St S sh 1) (g 1) (h.1.1, h.2.1 1) then some 1 else none

/-- The block of two attempts. -/
def retry2 : Plain 1 R n 2 Unit ((Fin 2 → Vec R n) × ℝ × ℝ) (Option (Fin 2)) where
  data := S.data
  chal d _ := S.chal d 0
  width := S.width
  share := S.share
  spread := S.spread
  coins j := (Measure.pi fun k => (St S sh k).gauss.pieceDist j).prod (uniform.prod uniform)
  next _ tr := if tr = [] then some 0 else none
  send _ _ _ h := say2 S sh g h
  verdict _ tr := tr.headD none

/-- One set of widths, the shares `sh` and fresh pieces. -/
def plan2 : Plan 1 R n 2 ((Fin 2 → Vec R n) × ℝ × ℝ) := slots (fun _ => S.width) (fun k _ _ => sh k) fun _ k => k

variable {S sh g}

theorem msay2 (hS : S.Ok) : Measurable (say2 S sh g) := by
  have a0 : ∀ k : Fin 2, Measurable fun h : Hold R n ((Fin 2 → Vec R n) × ℝ × ℝ) => kp (St S sh k) (g k) (h.1.1, h.2.1 k) :=
    fun k => (mkp (S := St S sh k) hS).comp (measurable_fst.fst.prodMk ((measurable_pi_apply k).comp measurable_snd.fst))
  refine Measurable.ite (measurableSet_le measurable_snd.snd.fst (a0 0)) measurable_const (Measurable.ite
    (measurableSet_le measurable_snd.snd.snd (Measurable.mul ?_ (a0 1))) measurable_const measurable_const)
  exact measurable_const.div (measurable_const.sub ((mav (S := St S sh 0) hS).comp measurable_fst.fst))

theorem passes2 (x : Fin 1 → Hold R n ((Fin 2 → Vec R n) × ℝ × ℝ)) (tr : List (Option (Fin 2))) (k : Fin 2) :
    (retry2 S sh g).Passes () x tr k ↔ tr = [some k] ∧ say2 S sh g (x 0) = some k := by
  have r : ∀ t, (retry2 S sh g).run () x (t + 1) = [say2 S sh g (x 0)] := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [Plain.run, ih]; rfl
  constructor
  · rintro ⟨⟨t, rfl⟩, h1, h2⟩
    cases t with
    | zero => simp [Plain.run, retry2] at h1
    | succ t => rw [r] at h2 ⊢; simp only [retry2, List.headD_cons] at h2; simp [h2]
  · rintro ⟨rfl, h⟩
    exact ⟨⟨1, by rw [r, h]⟩, by simp [retry2], by simp [retry2]⟩

theorem ok2 (hS : S.Ok) : (retry2 S sh g).Ok :=
  ⟨⟨hS.1, fun j => by unfold retry2; infer_instance, fun _ => hS.2.2 0⟩, fun _ _ => trivial, fun _ _ => trivial,
    fun _ _ m => ((msay2 hS).comp measurable_snd) (measurableSet_singleton m)⟩

theorem pieces2 : Choice.Pieces (plan2 S sh) (retry2 S sh g) :=
  in_slots (fun j k => (St S sh k).gauss.pieceDist j) (fun _ => uniform.prod uniform) (fun _ => rfl) fun _ _ => rfl

theorem step2 (hS : S.Ok) (h : (St S sh 0).gauss.PiecesOk) (hg : ∀ k, 0 ≤ g k) (hg1 : g 0 < 1) (k : Fin 2) (s : State R n) :
    ((retry2 S sh g).gauss.pieceDist 0).prod ((retry2 S sh g).coins 0) {c | say2 S sh g (Choice.put (plan2 S sh) 0 k (s, c)) = some k} =
      ENNReal.ofReal (cf (g 0) k * kp (St S sh k) (g k) s) := by
  have hco : IsProbabilityMeasure ((retry2 S sh g).coins 0) := by unfold retry2; infer_instance
  have hm : MeasurableSet {c : (Fin 2 → Vec R n) × ℝ × ℝ | say2 S sh g (Choice.put (plan2 S sh) 0 k (s, (0, c))) = some k} :=
    ((msay2 hS).comp ((Choice.measurable_put (pieces2 (S := S) (sh := sh) (g := g)) 0 k).comp (measurable_prodMk_left.comp measurable_prodMk_left)))
      (measurableSet_singleton _)
  refine ((measurePreserving_snd (μ := (retry2 S sh g).gauss.pieceDist 0) (ν := (retry2 S sh g).coins 0)).measure_preimage
    hm.nullMeasurableSet).trans ?_
  change ((Measure.pi fun k => (St S sh k).gauss.pieceDist 0).prod (uniform.prod uniform)) _ = _
  rw [Measure.prod_apply hm]
  have ha : av (St S sh 0) (g 0) s.1 ≤ g 0 := ENNReal.toReal_le_of_le_ofReal (hg 0) (av_le h (hg 0) s.1)
  have ha1 : 0 < 1 - av (St S sh 0) (g 0) s.1 := by linarith
  fin_cases k
  · have e : ∀ ys : Fin 2 → Vec R n, Prod.mk ys ⁻¹' {c | say2 S sh g (Choice.put (plan2 S sh) 0 0 (s, (0, c))) = some 0} =
        {ω | ω ≤ kp (St S sh 0) (g 0) s} ×ˢ univ := fun ys => by
      ext ω; simp only [say2, Choice.put, plan2, slots, mem_preimage, mem_ofPred_eq, update_self, mem_prod, mem_univ, and_true]
      split_ifs <;> simp_all
    simp only [Fin.zero_eta, e, Measure.prod_prod, uniform_le (kp1 s), measure_univ, mul_one, lintegral_const, cf,
      if_true, one_mul]
  · have ht : (1 - g 0) / (1 - av (St S sh 0) (g 0) s.1) * kp (St S sh 1) (g 1) s ≤ 1 :=
      mul_le_one₀ ((div_le_one ha1).2 (by linarith)) (kp0 (hg 1) s) (kp1 s)
    have e : ∀ ys : Fin 2 → Vec R n, Prod.mk ys ⁻¹' {c | say2 S sh g (Choice.put (plan2 S sh) 0 1 (s, (0, c))) = some 1} =
        {ω | ω ≤ kp (St S sh 0) (g 0) (s.1, ys 0)}ᶜ ×ˢ
          {ω | ω ≤ (1 - g 0) / (1 - av (St S sh 0) (g 0) s.1) * kp (St S sh 1) (g 1) s} := fun ys => by
      ext ω
      simp only [say2, Choice.put, plan2, slots, mem_preimage, mem_ofPred_eq, update_self, mem_prod, mem_compl_iff,
        update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      split_ifs <;> simp_all
    have hk : Measurable fun y => ENNReal.ofReal (kp (St S sh 0) (g 0) (s.1, y)) :=
      ((mkp (S := St S sh 0) hS).comp measurable_prodMk_left).ennreal_ofReal
    have e2 : ∀ y, uniform {ω | ω ≤ kp (St S sh 0) (g 0) (s.1, y)}ᶜ = 1 - ENNReal.ofReal (kp (St S sh 0) (g 0) (s.1, y)) :=
      fun y => by rw [← uniform_le (kp1 _)]; exact prob_compl_eq_one_sub measurableSet_Iic
    simp only [Fin.mk_one, e, Measure.prod_prod, uniform_le ht, e2]
    have hk1 : Measurable fun y => 1 - ENNReal.ofReal (kp (St S sh 0) (g 0) (s.1, y)) := measurable_const.sub hk
    have hk2 : Measurable fun x : Fin 2 → Vec R n => 1 - ENNReal.ofReal (kp (St S sh 0) (g 0) (s.1, x 0)) :=
      hk1.comp (measurable_pi_apply 0)
    have e3 : ∫⁻ x : Fin 2 → Vec R n, 1 - ENNReal.ofReal (kp (St S sh 0) (g 0) (s.1, x 0))
        ∂(Measure.pi fun k => (St S sh k).gauss.pieceDist 0) =
        ∫⁻ y, 1 - ENNReal.ofReal (kp (St S sh 0) (g 0) (s.1, y)) ∂(St S sh 0).gauss.pieceDist 0 :=
      (measurePreserving_eval (fun k : Fin 2 => (St S sh k).gauss.pieceDist 0) 0).lintegral_comp hk1
    rw [lintegral_mul_const _ hk2, e3,
      lintegral_sub hk ((av_le h (hg 0) s.1).trans_lt ENNReal.ofReal_lt_top).ne
        (ae_of_all _ fun y => ENNReal.ofReal_le_one.2 (kp1 _)), lintegral_const, measure_univ, mul_one,
      ← ENNReal.ofReal_toReal ((av_le h (hg 0) s.1).trans_lt ENNReal.ofReal_lt_top).ne, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by exact ha1.le)]
    congr 1
    change (1 - av (St S sh 0) (g 0) s.1) * _ = _
    simp only [cf, show (1 : Fin 2) ≠ 0 by decide, if_false]
    field_simp

theorem pass2 (hS : S.Ok) (h : (St S sh 0).gauss.PiecesOk) (hg : ∀ k, 0 ≤ g k) (hg1 : g 0 < 1) :
    (retry2 S sh g).pass = ∑ k, ENNReal.ofReal (cf (g 0) k) *
      ∫⁻ s, ENNReal.ofReal (kp (St S sh k) (g k) s) ∂(St S sh k).gauss.stateDist 0 := by
  have := hS.1
  have hco : ∀ j, IsProbabilityMeasure ((retry2 S sh g).coins j) := fun j => by unfold retry2; infer_instance
  have hm : ∀ k : Fin 2, MeasurableSet {a | say2 S sh g a = some k} := fun k => msay2 hS (measurableSet_singleton _)
  have e1 : {x | ∃ tr k, (retry2 S sh g).Passes () x tr k} =
      (fun x => x 0) ⁻¹' ({a | say2 S sh g a = some 0} ∪ {a | say2 S sh g a = some 1}) := by
    ext x; simp [passes2, Fin.exists_fin_two, exists_or]
  have e2 : ∀ k : Fin 2, (((retry2 S sh g).gauss.stateDist 0).prod ((retry2 S sh g).coins 0)) {a | say2 S sh g a = some k} =
      ENNReal.ofReal (cf (g 0) k) * ∫⁻ s, ENNReal.ofReal (kp (St S sh k) (g k) s) ∂(St S sh k).gauss.stateDist 0 := fun k => by
    have hc : 0 ≤ cf (g 0) k := by unfold cf; split_ifs <;> linarith
    have hco' := (Choice.ok_seen (A := plan2 S sh) (ok2 (sh := sh) (g := g) hS) k).2.1 0
    refine ((Choice.preserving_put (ok2 hS) (pieces2 (S := S) (sh := sh) (g := g)) k 0).measure_preimage (hm k).nullMeasurableSet).symm.trans ?_
    refine (Measure.prod_apply (Choice.measurable_put (pieces2 (S := S) (sh := sh) (g := g)) 0 k (hm k))).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun s => (step2 hS h hg hg1 k s).trans (ENNReal.ofReal_mul hc)
  change ∫⁻ d, (retry2 S sh g).play {x | ∃ tr k, (retry2 S sh g).Passes () x tr k} ∂S.data = _
  rw [lintegral_const, measure_univ, mul_one, e1]
  refine ((measurePreserving_eval (fun j => ((retry2 S sh g).gauss.stateDist j).prod ((retry2 S sh g).coins j)) 0).measure_preimage
    ((hm 0).union (hm 1)).nullMeasurableSet).trans ?_
  refine (measure_union (by rw [Set.disjoint_left]; intro a h0 h1; simp_all) (hm 1)).trans ?_
  rw [Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (e2 0) (e2 1)

theorem retry2_ok (hS : S.Ok) (h : ∀ k, (St S sh k).gauss.PiecesOk) {μ : Fin 2 → ℝ} {ε : ℝ} {s : Fin 2 → ℕ}
    (hg : ∀ k, 0 ≤ g k) (hg1 : g 0 < 1) (hs : ∀ k, 0 < s k) (hε : 0 ≤ ε) (hμ0 : ∀ k, 0 ≤ μ k)
    (hμ : ∀ k, ∫⁻ x, ENNReal.ofReal ((St S sh k).gauss.ratio 0 (S.chal () 0) x ^ (s k + 1)) ∂(St S sh k).gauss.stateDist 0 ≤
      ENNReal.ofReal (μ k))
    (he : ∀ k, g k ^ (s k + 1) * μ k / (exp 1 * s k) ^ 2 ≤ ε * (g k - g k ^ (s k + 1) * μ k)) :
    Choice.KeyFree (plan2 S sh) (retry2 S sh g) ε ∧
      ∑ k, ENNReal.ofReal (cf (g 0) k) * ENNReal.ofReal (g k - g k ^ (s k + 1) * μ k) ≤ (retry2 S sh g).pass := by
  have cut := fun k => cut_bounds ((St S sh k).gauss.stateDist 0) ((St S sh k).gauss.measurable_ratio 0 (S.chal () 0))
    ((St S sh k).gauss.ratio_nonneg 0 _) (hg k) (hs k) (hμ0 k) ((St S sh k).gauss.ratio_mean 0 _ (h k)) (hμ k)
  have hc : ∀ k, 0 ≤ cf (g 0) k := fun k => by unfold cf; split_ifs <;> linarith
  have := hS.1
  have hpl := Setting.prob_play (ok2 (sh := sh) (g := g) hS).1
  rw [Choice.KeyFree, pass2 hS (h 0) hg hg1]
  refine ⟨fun j => ?_, Finset.sum_le_sum fun k _ => mul_le_mul_right (cut k).1 _⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine ⟨fun v k p => if v = [some k] then cf (g 0) k * (1 * g k * (St S sh k).gauss.pieceDensity 0 p.2.2) else 0,
    fun v k => ?_, ?_⟩
  · beta_reduce
    split_ifs
    exacts [((((St S sh k).gauss.measurable_pieceDensity 0).comp measurable_snd.snd).const_mul _).const_mul _, measurable_const]
  have hch : ∀ x v k a, (Choice.chance (plan2 S sh) (retry2 S sh g) 0 () x v k a).toReal =
      if v = [some k] then cf (g 0) k * kp (St S sh k) (g k) a else 0 := fun x v k a => by
    simp only [Choice.chance, passes2, update_self]
    split_ifs with hv
    · simp only [hv, true_and]
      exact (congrArg ENNReal.toReal (step2 hS (h 0) hg hg1 k a)).trans
        (ENNReal.toReal_ofReal (mul_nonneg (hc k) (kp0 (hg k) a)))
    · simp [hv]
  let E : Fin 2 → Vec R n → ℝ≥0∞ := fun k u => ∫⁻ z, ENNReal.ofReal (hell ((St S sh k).gauss.pieceDensity 0
    (z - (St S sh k).gauss.mul (S.chal () 0) u) * kp (St S sh k) (g k) (u, z - (St S sh k).gauss.mul (S.chal () 0) u))
    (1 * g k * (St S sh k).gauss.pieceDensity 0 z))
  have e : ∀ x u, ∑' v, ∑ k, ∫⁻ z, ENNReal.ofReal (hell ((Choice.attempt (plan2 S sh) (retry2 S sh g) k).density 0
      ((retry2 S sh g).chal () k) (Choice.chance (plan2 S sh) (retry2 S sh g) 0 () x v k) u z)
      (if v = [some k] then cf (g 0) k * (1 * g k * (St S sh k).gauss.pieceDensity 0 z) else 0)) =
      ∑ k, ENNReal.ofReal (cf (g 0) k) * E k u := fun x u => by
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tsum_eq_single [some k] fun v hv => by simp [Setting.density, hch, hv, hell],
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [← ENNReal.ofReal_mul (hc k), ← Gauss.hell_mul (hc k)]
    simp only [Setting.density, hch, if_true]
    congr 2
    exact mul_left_comm _ _ _
  have hE : ∀ k, ∫⁻ u, E k u ∂S.gauss.keyDist 0 = ENNReal.ofReal 1 * ∫⁻ a, ENNReal.ofReal (hell (kp (St S sh k) (g k) a)
      (g k * (St S sh k).gauss.ratio 0 (S.chal () 0) a)) ∂(St S sh k).gauss.stateDist 0 := fun k => by
    refine Eq.trans (lintegral_congr fun u => ?_) (Gauss.Model.error_at
      (M := {(St S sh k).gauss with acc := fun _ y => 1 * kp (St S sh k) (g k) (y 0)}) (h k) 0 (S.chal () 0) (fun _ => 0)
      zero_le_one (g := g k) fun a => by simp only [update_self]; rfl)
    simp only [Gauss.Model.passDensity, update_self, one_mul, E]
    rfl
  have mE : ∀ k, Measurable (E k) := fun k => by
    have hm : Measurable fun q : Vec R n × Vec R n => q.2 - (St S sh k).gauss.mul (S.chal () 0) q.1 :=
      measurable_snd.sub (((St S sh k).gauss.measurable_mul _).comp measurable_fst)
    exact (Gauss.measurable_hell ((((St S sh k).gauss.measurable_pieceDensity 0).comp hm).mul
      ((mkp (S := St S sh k) hS).comp (measurable_fst.prodMk hm)))
      ((((St S sh k).gauss.measurable_pieceDensity 0).comp measurable_snd).const_mul _)).lintegral_prod_right'
  have e4 : ∀ x, ∫⁻ u, ∑' v, ∑ k, ∫⁻ z, ENNReal.ofReal (hell ((Choice.attempt (plan2 S sh) (retry2 S sh g) k).density 0
      ((retry2 S sh g).chal () k) (Choice.chance (plan2 S sh) (retry2 S sh g) 0 () x v k) u z)
      (if v = [some k] then cf (g 0) k * (1 * g k * (St S sh k).gauss.pieceDensity 0 z) else 0))
      ∂volume ∂S.gauss.keyDist 0 ≤ ENNReal.ofReal ε * ∑ k, ENNReal.ofReal (cf (g 0) k) *
        ∫⁻ s, ENNReal.ofReal (kp (St S sh k) (g k) s) ∂(St S sh k).gauss.stateDist 0 := fun x => by
    rw [lintegral_congr (e x), lintegral_finsetSum _ fun k _ => (mE k).const_mul _, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hE, ENNReal.ofReal_one, one_mul, mul_left_comm]
    refine mul_le_mul_right ((cut k).2.trans ((ENNReal.ofReal_le_ofReal (he k)).trans ?_)) _
    rw [ENNReal.ofReal_mul hε]; exact mul_le_mul_right (cut k).1 _
  have hd : IsProbabilityMeasure (retry2 S sh g).data := hS.1
  refine (lintegral_mono fun d => (lintegral_mono e4)).trans ?_
  simp

/-- The claim with the factor struck, for blocks whose attempts have one set of widths and pairwise different splits. -/
def NoFactorSplits : Prop :=
  ∀ (T R n J : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg] (A : Plan T R n J Ω)
    (P : Plain T R n J D Ω Msg) (τ ε K κ : ℝ), (∀ k l, A.wd k = A.wd l) → (∀ k l, A.sh k = A.sh l → k = l) →
    0 < τ → 0 < ε → 0 < K → T * gain ε K < 1 → Meets A P τ K (fun _ => κ) → KeyFree A P ε →
    P.pass ≤ ENNReal.ofReal ((exp (-κ) / (1 - gain ε K)) ^ T / (1 - T * gain ε K))

/-- Some factor above 1 is needed. The proof takes one party with the shares 1 and 1/5. -/
theorem factor_needed : ¬ NoFactorSplits := fun H => by
  let c : Unit → Fin 256 → ℤ := fun _ k => if k.val < 49 then 1 else 0
  have hc : ∀ d, IsChallenge (c d) := fun _ => isChallenge_ones
  let S := setting65 1 (Measure.dirac ()) c 6.3 1.41
  have hS : S.Ok := ok_setting65 measurable_const
  have hM : Talk.Mldsa65 S := mldsa65_setting65 (by norm_num) hc
  let sh : Fin 2 → ℝ := ![1 / (1 : ℕ), 1 / (5 : ℕ)]
  have hp : ∀ k, (St S sh k).gauss.PiecesOk := fun k => ⟨hM.1.1, fun j r => by
    change 0 < sh k
    fin_cases k <;> simp [sh], fun r => by
    change ∑ j : Fin 1, sh k ≤ 1
    fin_cases k <;> simp [sh] <;> norm_num⟩
  have m0 := Gauss.moment_equal (T := 1) (data := PMF.pure ()) (c := c) (acc := fun _ _ => 0) (by norm_num) hc 250
    (y₁ := 0.611) (y₂ := 0.5009) (X₁ := 3.63) (X₂ := 6.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 ()
  have m1 := Gauss.moment_equal (T := 5) (data := PMF.pure ()) (c := c) (acc := fun _ _ => 0) (by norm_num) hc 58
    (y₁ := 0.5758) (y₂ := 0.4557) (X₁ := 4.229) (X₂ := 7.792) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 ()
  obtain ⟨h1, h2⟩ := retry2_ok (S := S) (sh := sh) (g := ![0.82, 0.3957]) (ε := 1 / 2 ^ 64) (s := ![250, 58])
    (μ := ![3.63 ^ 5 * 6.1 ^ 6, 4.229 ^ 5 * 7.792 ^ 6]) hS hp
    (Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩) (by norm_num) (Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩)
    (by norm_num) (Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩) (Fin.forall_fin_two.2 ⟨m0, m1⟩)
    (Fin.forall_fin_two.2 ⟨Gauss.error_le (s := 250) (by norm_num) (by norm_num) (by norm_num),
      Gauss.error_le (s := 58) (by norm_num) (by norm_num) (by norm_num)⟩)
  have hx := Gauss.gain_eight
  have h3 := H 1 11 256 2 Unit _ _ (plan2 S sh) (retry2 S sh ![0.82, 0.3957]) 49 (1 / 2 ^ 64) 8 0.16 (fun _ _ => rfl)
    (fun k l e => by
      have e' : sh k = sh l := congrFun (congrFun e 0) 0
      fin_cases k <;> fin_cases l <;> simp_all [sh]) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith)
    ⟨ok2 hS, pieces2, fun d _ => hM.challengesOk d 0, fun k => ⟨hp k, by norm_num, by norm_num, _, _, Gauss.weights65,
      hM.wide, kappa_le (s := 0.98) (by norm_num) (by norm_num) (by unfold level; norm_num)⟩⟩ h1
  have h4 := bound_le_count (a := 1) (b := (1 : ℕ)) (κ := 0.16) (N := 1.15) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  have h5 := h2.trans (h3.trans (ENNReal.ofReal_le_ofReal h4))
  rw [Fin.sum_univ_two, ← ENNReal.ofReal_mul (by simp [cf]), ← ENNReal.ofReal_mul (by simp [cf]; norm_num),
    ← ENNReal.ofReal_add (by simp [cf]; norm_num) (by simp [cf]; norm_num), ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h5
  simp only [cf, show (1 : Fin 2) ≠ 0 by decide, if_false, if_true, Matrix.cons_val_zero, Matrix.cons_val_one] at h5
  norm_num at h5

end LowerBounds.Reject.Talk.Block.Choice
