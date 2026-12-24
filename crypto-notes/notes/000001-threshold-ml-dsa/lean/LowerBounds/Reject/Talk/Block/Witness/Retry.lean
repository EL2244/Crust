import LowerBounds.Reject.Talk.Block.Witness.Basic
/-! # The factor `J` cannot be struck

One party tries its first attempt. After a drop it goes on to a second attempt, with a chance that makes this step
independent of its key part. At ML-DSA-65's numbers this block of two attempts is key-free and passes more often than
one attempt can. -/
set_option exponentiation.threshold 400
noncomputable section
namespace LowerBounds.Reject.Talk.Block
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (Vec State hell cut_bounds Weights level gain discount)
open scoped ENNReal

variable {R n : ℕ} (S : Setting 1 R n 1 Unit ℝ) (g : ℝ)

local instance : MeasurableSpace (Option (Fin 2)) := ⊤

/-- The chance that the cut keeps the state `s`. -/
def kp (s : State R n) : ℝ := cutKeep S g 0 () s

/-- The chance that the cut keeps a fresh piece, given the key part. -/
def av (u : Vec R n) : ℝ := (∫⁻ y, ENNReal.ofReal (kp S g (u, y)) ∂S.gauss.pieceDist 0).toReal

/-- The weight of attempt `k` among the passes. -/
def cf (k : Fin 2) : ℝ := if k = 0 then 1 else 1 - g

/-- The party's one message: the attempt that it keeps, if any. -/
def say (h : Hold R n ((Fin 2 → Vec R n) × ℝ × ℝ)) : Option (Fin 2) :=
  if h.2.2.1 ≤ kp S g (h.1.1, h.2.1 0) then some 0
  else if h.2.2.2 ≤ (1 - g) / (1 - av S g h.1.1) * kp S g (h.1.1, h.2.1 1) then some 1 else none

/-- One party tries attempt 0, and after a drop goes on to attempt 1 with a chance that makes the step key-free. -/
def retry : Plain 1 R n 2 Unit ((Fin 2 → Vec R n) × ℝ × ℝ) (Option (Fin 2)) where
  data := S.data
  chal d _ := S.chal d 0
  width := S.width
  share := S.share
  spread := S.spread
  coins j := (Measure.pi fun _ => S.gauss.pieceDist j).prod (uniform.prod uniform)
  next _ tr := if tr = [] then some 0 else none
  send _ _ _ h := say S g h
  verdict _ tr := tr.headD none

variable {S g}

theorem mkp (_hS : S.Ok) : Measurable (kp S g) :=
  measurable_const.min ((S.gauss.measurable_ratio 0 (S.chal () 0)).const_mul g)
theorem kp0 (hg : 0 ≤ g) (s : State R n) : 0 ≤ kp S g s := le_min zero_le_one (mul_nonneg hg (S.gauss.ratio_nonneg 0 _ s))
theorem kp1 (s : State R n) : kp S g s ≤ 1 := min_le_left _ _
theorem mav (hS : S.Ok) : Measurable (av S g) := ((mkp hS).ennreal_ofReal.lintegral_prod_right').ennreal_toReal

theorem av_le (h : S.gauss.PiecesOk) (hg : 0 ≤ g) (u : Vec R n) :
    ∫⁻ y, ENNReal.ofReal (kp S g (u, y)) ∂S.gauss.pieceDist 0 ≤ ENNReal.ofReal g := by
  have hr : Measurable fun y => ENNReal.ofReal (S.gauss.ratio 0 (S.chal () 0) (u, y)) :=
    ((S.gauss.measurable_ratio 0 _).comp measurable_prodMk_left).ennreal_ofReal
  have e : ∫⁻ y, ENNReal.ofReal (S.gauss.ratio 0 (S.chal () 0) (u, y)) ∂S.gauss.pieceDist 0 = 1 := by
    rw [S.gauss.lintegral_pieceDist 0 h hr]
    have : ∀ y, ENNReal.ofReal (S.gauss.pieceDensity 0 y) * ENNReal.ofReal (S.gauss.ratio 0 (S.chal () 0) (u, y)) =
        ENNReal.ofReal (S.gauss.pieceDensity 0 (y + S.gauss.mul (S.chal () 0) u)) := fun y => by
      rw [← ENNReal.ofReal_mul (S.gauss.pieceDensity_nonneg 0 _), Gauss.Model.ratio,
        mul_div_cancel₀ _ (S.gauss.pieceDensity_pos 0 h _).ne']
    simp_rw [this]
    rw [lintegral_add_right_eq_self (fun y => ENNReal.ofReal (S.gauss.pieceDensity 0 y))]
    simpa using (S.gauss.lintegral_pieceDist 0 h (f := fun _ => 1) measurable_const).symm
  refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (le_of_eq ?_)
  simp_rw [ENNReal.ofReal_mul hg]
  rw [lintegral_const_mul _ hr, e, mul_one]

theorem msay (hS : S.Ok) : Measurable (say S g) := by
  have a0 : ∀ k : Fin 2, Measurable fun h : Hold R n ((Fin 2 → Vec R n) × ℝ × ℝ) => kp S g (h.1.1, h.2.1 k) := fun k =>
    (mkp hS).comp (measurable_fst.fst.prodMk ((measurable_pi_apply k).comp measurable_snd.fst))
  refine Measurable.ite (measurableSet_le measurable_snd.snd.fst (a0 0)) measurable_const (Measurable.ite
    (measurableSet_le measurable_snd.snd.snd (Measurable.mul ?_ (a0 1))) measurable_const measurable_const)
  exact measurable_const.div (measurable_const.sub ((mav hS).comp measurable_fst.fst))

theorem passes_retry (x : Fin 1 → Hold R n ((Fin 2 → Vec R n) × ℝ × ℝ)) (tr : List (Option (Fin 2))) (k : Fin 2) :
    (retry S g).Passes () x tr k ↔ tr = [some k] ∧ say S g (x 0) = some k := by
  have r : ∀ t, (retry S g).run () x (t + 1) = [say S g (x 0)] := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [Plain.run, ih]; rfl
  constructor
  · rintro ⟨⟨t, rfl⟩, h1, h2⟩
    cases t with
    | zero => simp [Plain.run, retry] at h1
    | succ t => rw [r] at h2 ⊢; simp only [retry, List.headD_cons] at h2; simp [h2]
  · rintro ⟨rfl, h⟩
    exact ⟨⟨1, by rw [r, h]⟩, by simp [retry], by simp [retry]⟩

theorem step (hS : S.Ok) (h : S.gauss.PiecesOk) (hg : 0 ≤ g) (hg1 : g < 1) (k : Fin 2) (s : State R n) :
    (retry S g).coins 0 {c | say S g (swap k (s, c)) = some k} = ENNReal.ofReal (cf g k * kp S g s) := by
  have hm : MeasurableSet {c | say S g (swap k (s, c)) = some k} :=
    ((msay hS).comp ((measurable_swap k).comp measurable_prodMk_left)) (measurableSet_singleton _)
  change ((Measure.pi fun _ => S.gauss.pieceDist 0).prod (uniform.prod uniform)) _ = _
  rw [Measure.prod_apply hm]
  have ha : av S g s.1 ≤ g := ENNReal.toReal_le_of_le_ofReal hg (av_le h hg s.1)
  have ha1 : 0 < 1 - av S g s.1 := by linarith
  fin_cases k
  · have e : ∀ ys : Fin 2 → Vec R n, Prod.mk ys ⁻¹' {c | say S g (swap 0 (s, c)) = some 0} =
        {ω | ω ≤ kp S g s} ×ˢ univ := fun ys => by
      ext ω; simp only [say, swap, mem_preimage, mem_ofPred_eq, update_self, mem_prod, mem_univ, and_true]
      split_ifs <;> simp_all
    simp only [Fin.zero_eta, e, Measure.prod_prod, uniform_le (kp1 s), measure_univ, mul_one, lintegral_const, cf,
      if_true, one_mul]
  · have ht : (1 - g) / (1 - av S g s.1) * kp S g s ≤ 1 :=
      mul_le_one₀ ((div_le_one ha1).2 (by linarith)) (kp0 hg s) (kp1 s)
    have e : ∀ ys : Fin 2 → Vec R n, Prod.mk ys ⁻¹' {c | say S g (swap 1 (s, c)) = some 1} =
        {ω | ω ≤ kp S g (s.1, ys 0)}ᶜ ×ˢ {ω | ω ≤ (1 - g) / (1 - av S g s.1) * kp S g s} := fun ys => by
      ext ω
      simp only [say, swap, mem_preimage, mem_ofPred_eq, update_self, mem_prod, mem_compl_iff,
        update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      split_ifs <;> simp_all
    have hk : Measurable fun y => ENNReal.ofReal (kp S g (s.1, y)) := ((mkp hS).comp measurable_prodMk_left).ennreal_ofReal
    have e2 : ∀ y, uniform {ω | ω ≤ kp S g (s.1, y)}ᶜ = 1 - ENNReal.ofReal (kp S g (s.1, y)) := fun y => by
      rw [← uniform_le (kp1 _)]; exact prob_compl_eq_one_sub measurableSet_Iic
    simp only [Fin.mk_one, e, Measure.prod_prod, uniform_le ht, e2]
    have hk1 : Measurable fun y => 1 - ENNReal.ofReal (kp S g (s.1, y)) := measurable_const.sub hk
    have hk2 : Measurable fun x : Fin 2 → Vec R n => 1 - ENNReal.ofReal (kp S g (s.1, x 0)) :=
      hk1.comp (measurable_pi_apply 0)
    have e3 : ∫⁻ x : Fin 2 → Vec R n, 1 - ENNReal.ofReal (kp S g (s.1, x 0)) ∂(Measure.pi fun _ => S.gauss.pieceDist 0) =
        ∫⁻ y, 1 - ENNReal.ofReal (kp S g (s.1, y)) ∂S.gauss.pieceDist 0 :=
      (measurePreserving_eval (fun _ : Fin 2 => S.gauss.pieceDist 0) 0).lintegral_comp hk1
    rw [lintegral_mul_const _ hk2, e3,
      lintegral_sub hk ((av_le h hg s.1).trans_lt ENNReal.ofReal_lt_top).ne
        (ae_of_all _ fun y => ENNReal.ofReal_le_one.2 (kp1 _)), lintegral_const, measure_univ, mul_one,
      ← ENNReal.ofReal_toReal ((av_le h hg s.1).trans_lt ENNReal.ofReal_lt_top).ne, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by exact ha1.le)]
    congr 1
    change (1 - av S g s.1) * _ = _
    simp only [cf, show (1 : Fin 2) ≠ 0 by decide, if_false]
    field_simp

theorem ok_retry (hS : S.Ok) : (retry S g).Ok :=
  ⟨⟨hS.1, fun j => by unfold retry; infer_instance, fun _ => hS.2.2 0⟩, fun _ _ => trivial, fun _ _ => trivial,
    fun _ _ m => ((msay hS).comp measurable_snd) (measurableSet_singleton m)⟩

theorem pieces_retry : Pieces (retry S g) := ⟨fun _ => uniform.prod uniform, fun _ => ⟨inferInstance, rfl⟩⟩

theorem pass_retry (hS : S.Ok) (h : S.gauss.PiecesOk) (hg : 0 ≤ g) (hg1 : g < 1) :
    (retry S g).pass = ENNReal.ofReal (2 - g) * ∫⁻ s, ENNReal.ofReal (kp S g s) ∂S.gauss.stateDist 0 := by
  have := hS.1
  have hco : ∀ j, IsProbabilityMeasure ((retry S g).coins j) := fun j => by unfold retry; infer_instance
  have hm : ∀ k : Fin 2, MeasurableSet {a | say S g a = some k} := fun k => msay hS (measurableSet_singleton _)
  have e1 : {x | ∃ tr k, (retry S g).Passes () x tr k} =
      (fun x => x 0) ⁻¹' ({a | say S g a = some 0} ∪ {a | say S g a = some 1}) := by
    ext x; simp [passes_retry, Fin.exists_fin_two, exists_or]
  have e2 : ∀ k : Fin 2, ((S.gauss.stateDist 0).prod ((retry S g).coins 0)) {a | say S g a = some k} =
      ENNReal.ofReal (cf g k) * ∫⁻ s, ENNReal.ofReal (kp S g s) ∂S.gauss.stateDist 0 := fun k => by
    have hc : 0 ≤ cf g k := by unfold cf; split_ifs <;> linarith
    refine ((preserving_swap (P := retry S g) pieces_retry k 0).measure_preimage (hm k).nullMeasurableSet).symm.trans ?_
    refine (Measure.prod_apply (measurable_swap k (hm k))).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun s => (step hS h hg hg1 k s).trans (ENNReal.ofReal_mul hc)
  change ∫⁻ d, (retry S g).play {x | ∃ tr k, (retry S g).Passes () x tr k} ∂S.data = _
  rw [lintegral_const, measure_univ, mul_one, e1]
  refine ((measurePreserving_eval (fun j => ((retry S g).gauss.stateDist j).prod ((retry S g).coins j)) 0).measure_preimage
    ((hm 0).union (hm 1)).nullMeasurableSet).trans ?_
  refine (measure_union (by rw [Set.disjoint_left]; intro a h0 h1; simp_all) (hm 1)).trans ?_
  refine (congrArg₂ (· + ·) (e2 0) (e2 1)).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by simp [cf]) (by simp [cf]; linarith)]
  congr 2; simp [cf]; ring

theorem retry_ok (hS : S.Ok) (h : S.gauss.PiecesOk) {μ ε : ℝ} {s : ℕ} (hg : 0 ≤ g) (hg1 : g < 1)
    (hs : 0 < s) (hε : 0 ≤ ε) (hμ0 : 0 ≤ μ)
    (hμ : ∫⁻ x, ENNReal.ofReal (S.gauss.ratio 0 (S.chal () 0) x ^ (s + 1)) ∂S.gauss.stateDist 0 ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ / (exp 1 * s) ^ 2 ≤ ε * (g - g ^ (s + 1) * μ)) :
    KeyFree (fun _ l => l) (retry S g) ε ∧
      ENNReal.ofReal (2 - g) * ENNReal.ofReal (g - g ^ (s + 1) * μ) ≤ (retry S g).pass := by
  have cut := cut_bounds (S.gauss.stateDist 0) (S.gauss.measurable_ratio 0 (S.chal () 0))
    (S.gauss.ratio_nonneg 0 _) hg hs hμ0 (S.gauss.ratio_mean 0 _ h) hμ
  have hc : ∀ k, 0 ≤ cf g k := fun k => by unfold cf; split_ifs <;> linarith
  have := hS.1
  have hpl := Setting.prob_play (ok_retry (g := g) hS).1
  rw [KeyFree, pass_retry hS h hg hg1]
  refine ⟨fun j => ?_, mul_le_mul_right cut.1 _⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine ⟨fun v k p => if v = [some k] then cf g k * (1 * g * S.gauss.pieceDensity 0 p.2.2) else 0, fun v k => ?_, ?_⟩
  · beta_reduce
    split_ifs
    exacts [(((S.gauss.measurable_pieceDensity 0).comp measurable_snd.snd).const_mul _).const_mul _, measurable_const]
  have hch : ∀ x v k a, (chance (fun _ l => l) (retry S g) 0 () x v k a).toReal = if v = [some k] then cf g k * kp S g a else 0 :=
    fun x v k a => by
      simp only [chance, passes_retry, update_self]
      split_ifs with hv
      · simp only [hv, true_and]
        rw [step hS h hg hg1, ENNReal.toReal_ofReal (mul_nonneg (hc k) (kp0 hg a))]
      · simp [hv]
  let E : Vec R n → ℝ≥0∞ := fun u => ∫⁻ z, ENNReal.ofReal (hell (S.gauss.pieceDensity 0 (z - S.gauss.mul (S.chal () 0) u) *
    kp S g (u, z - S.gauss.mul (S.chal () 0) u)) (1 * g * S.gauss.pieceDensity 0 z))
  have e : ∀ x u, ∑' v, ∑ k, ∫⁻ z, ENNReal.ofReal (hell ((retry S g).density 0 ((retry S g).chal () k)
      (chance (fun _ l => l) (retry S g) 0 () x v k) u z) (if v = [some k] then cf g k * (1 * g * S.gauss.pieceDensity 0 z) else 0)) =
      ENNReal.ofReal (2 - g) * E u := fun x u => by
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    have : ∀ k : Fin 2, ∑' v, ∫⁻ z, ENNReal.ofReal (hell ((retry S g).density 0 ((retry S g).chal () k)
        (chance (fun _ l => l) (retry S g) 0 () x v k) u z) (if v = [some k] then cf g k * (1 * g * S.gauss.pieceDensity 0 z) else 0)) =
        ENNReal.ofReal (cf g k) * E u := fun k => by
      rw [tsum_eq_single [some k] fun v hv => by simp [Setting.density, hch, hv, hell],
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun z => ?_
      rw [← ENNReal.ofReal_mul (hc k), ← Gauss.hell_mul (hc k)]
      simp only [Setting.density, hch, if_true]
      congr 2
      exact mul_left_comm _ _ _
    simp only [this, Fin.sum_univ_two]
    rw [← add_mul, ← ENNReal.ofReal_add (hc 0) (hc 1)]
    congr 2; simp [cf]; ring
  have hE : ∫⁻ u, E u ∂S.gauss.keyDist 0 = ENNReal.ofReal 1 * ∫⁻ a, ENNReal.ofReal (hell (kp S g a)
      (g * S.gauss.ratio 0 (S.chal () 0) a)) ∂S.gauss.stateDist 0 := by
    refine Eq.trans (lintegral_congr fun u => ?_) (Gauss.Model.error_at
      (M := {S.gauss with acc := fun _ y => 1 * kp S g (y 0)}) h 0 (S.chal () 0) (fun _ => 0) zero_le_one (g := g)
      fun a => by simp only [update_self]; rfl)
    simp only [Gauss.Model.passDensity, update_self, one_mul, E]
    rfl
  have e4 : ∀ x, ∫⁻ u, ∑' v, ∑ k, ∫⁻ z, ENNReal.ofReal (hell ((retry S g).density 0 ((retry S g).chal () k)
      (chance (fun _ l => l) (retry S g) 0 () x v k) u z) (if v = [some k] then cf g k * (1 * g * S.gauss.pieceDensity 0 z) else 0))
      ∂volume ∂S.gauss.keyDist 0 ≤ ENNReal.ofReal ε * (ENNReal.ofReal (2 - g) *
        ∫⁻ s, ENNReal.ofReal (kp S g s) ∂S.gauss.stateDist 0) := fun x => by
    rw [lintegral_congr (e x), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hE, ENNReal.ofReal_one, one_mul,
      mul_left_comm]
    refine mul_le_mul_right (cut.2.trans ((ENNReal.ofReal_le_ofReal he).trans ?_)) _
    rw [ENNReal.ofReal_mul hε]; exact mul_le_mul_right cut.1 _
  have hd : IsProbabilityMeasure (retry S g).data := hS.1
  refine (lintegral_mono fun d => (lintegral_mono e4)).trans ?_
  simp

/-- The claim for fresh pieces, with the factor `J` struck. -/
def NoFactor : Prop :=
  ∀ (T R n J : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (P : Plain T R n J D ((Fin J → Vec R n) × Ω) Msg) (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ),
    P.Ok → Pieces P → P.gauss.PiecesOk → 0 < τ → P.ChallengesOk τ → Weights n τ w → P.gauss.Wide τ w b₀ → 0 < ε →
    KeyFree (fun _ l => l) P ε →
    0 < K → T * gain ε K < 1 → 0 ≤ κ → κ ≤ 2 → κ ≤ level K * √(discount n τ w * T) * b₀ →
    P.pass ≤ ENNReal.ofReal ((exp (-κ) / (1 - gain ε K)) ^ T / (1 - T * gain ε K))

/-- A block of two attempts by one party, at ML-DSA-65's numbers, passes more often than one attempt can. -/
theorem factor_needed : ¬ NoFactor := fun H => by
  let c : Unit → Fin 256 → ℤ := fun _ k => if k.val < 49 then 1 else 0
  have hc : ∀ d, IsChallenge (c d) := fun _ => isChallenge_ones
  let S := setting65 1 (Measure.dirac ()) c 6.3 1.41
  have hS : S.Ok := ok_setting65 measurable_const
  have hM : Talk.Mldsa65 S := mldsa65_setting65 (by norm_num) hc
  have hμ := Gauss.moment_equal (T := 1) (data := PMF.pure ()) (c := c) (acc := fun _ _ => 0) (by norm_num) hc 250
    (y₁ := 0.611) (y₂ := 0.5009) (X₁ := 3.63) (X₂ := 6.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 ()
  obtain ⟨h1, h2⟩ := retry_ok (S := S) (g := 0.82) (ε := 1 / 2 ^ 64) (s := 250) hS hM.1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hμ (Gauss.error_le (by norm_num) (by norm_num) (by norm_num))
  have hx := Gauss.gain_eight
  have h3 := H 1 11 256 2 Unit _ _ (retry S 0.82) 49 (1 / 2 ^ 64) 0.020277 8 0.16 Gauss.weight65 (ok_retry hS)
    pieces_retry hM.1 (by norm_num) (fun d _ => hM.challengesOk d 0) Gauss.weights65 hM.wide (by norm_num) h1
    (by norm_num) (by push_cast; linarith) (by norm_num) (by norm_num)
    (kappa_le (s := 0.98) (by norm_num) (by norm_num) (by unfold level; norm_num))
  have h4 := bound_le_count (a := 1) (b := (1 : ℕ)) (κ := 0.16) (N := 1.1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  have h5 := h2.trans (h3.trans (ENNReal.ofReal_le_ofReal h4))
  rw [← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h5
  norm_num at h5
end LowerBounds.Reject.Talk.Block
