import LowerBounds.Reject.Talk.Block.Main
import LowerBounds.Reject.Talk.Witness.Mldsa
/-! # The premises on blocks can be met

A plain protocol for one attempt gives a block of any size that tries one of its attempts, with the same chance of a
pass and the same error. So the local cut, spoken in turn, meets the premises at ML-DSA-65's numbers. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Block
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

/-- The key part, the piece of attempt `k` and the other coins. -/
def pick (k : Fin J) (h : Hold R n ((Fin J → Vec R n) × Ω)) : Hold R n Ω := ((h.1.1, h.2.1 k), h.2.2)

/-- The block that runs `P` on attempt `k`. -/
def only (P : Plain T R n 1 D Ω Msg) (k : Fin J) : Plain T R n J D ((Fin J → Vec R n) × Ω) Msg where
  data := P.data
  chal d _ := P.chal d 0
  width := P.width
  share := P.share
  spread := P.spread
  coins j := (Measure.pi fun _ => P.gauss.pieceDist j).prod (P.coins j)
  next := P.next
  send j d tr h := P.send j d tr (pick k h)
  verdict d tr := (P.verdict d tr).map fun _ => k

variable {P : Plain T R n 1 D Ω Msg} {k : Fin J}

theorem measurable_pick (k : Fin J) : Measurable (pick (R := R) (n := n) (Ω := Ω) k) :=
  (measurable_fst.fst.prodMk ((measurable_pi_apply k).comp measurable_snd.fst)).prodMk measurable_snd.snd

theorem run_only (d : D) (x : Fin T → Hold R n ((Fin J → Vec R n) × Ω)) (t : ℕ) :
    (only P k).run d x t = P.run d (fun i => pick k (x i)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Plain.run, Plain.run, ih]; rfl

theorem passes_only (d : D) (x : Fin T → Hold R n ((Fin J → Vec R n) × Ω)) (tr : List Msg) (l : Fin J) :
    (only P k).Passes d x tr l ↔ k = l ∧ P.Passes d (fun i => pick k (x i)) tr 0 := by
  simp only [Plain.Passes, run_only]
  have e : (only P k).verdict d tr = some l ↔ k = l ∧ P.verdict d tr = some 0 := by
    change (P.verdict d tr).map (fun _ => k) = some l ↔ _
    cases P.verdict d tr with
    | none => simp
    | some a => simp [Subsingleton.elim a 0]
  rw [e, show (only P k).next = P.next from rfl]; tauto

theorem preserving_pick (h : P.Ok) (k : Fin J) :
    MeasurePreserving (fun x i => pick k (x i)) (only P k).play P.play := by
  have := h.1.2.1
  have : ∀ j, IsProbabilityMeasure ((only P k).coins j) := fun j => by unfold only; infer_instance
  refine measurePreserving_pi _ _ fun j => ?_
  have h1 : MeasurePreserving (swap k) (((only P k).gauss.stateDist j).prod ((only P k).coins j))
      (((only P k).gauss.stateDist j).prod ((only P k).coins j)) :=
    preserving_swap (P := only P k) ⟨P.coins, fun j => ⟨inferInstance, rfl⟩⟩ k j
  have h2 : MeasurePreserving (Prod.map id Prod.snd) (((only P k).gauss.stateDist j).prod ((only P k).coins j))
      ((P.gauss.stateDist j).prod (P.coins j)) :=
    (MeasurePreserving.id (P.gauss.stateDist j)).prod measurePreserving_snd
  exact h2.comp h1

theorem ok_only (h : P.Ok) (k : Fin J) : (only P k).Ok := by
  have := h.1.2.1
  refine ⟨⟨h.1.1, fun j => by unfold only; infer_instance, fun _ => h.1.2.2 0⟩, h.2.1, fun tr a => ?_, fun j tr m =>
    (measurable_fst.prodMk ((measurable_pick k).comp measurable_snd)) (h.2.2.2 j tr m)⟩
  have e : {d | (only P k).verdict d tr = a} =
      ⋃ b ∈ {b : Option (Fin 1) | b.map (fun _ => k) = a}, {d | P.verdict d tr = b} := by
    ext d; simp [only]
  rw [e]
  exact MeasurableSet.biUnion (Set.to_countable _) fun b _ => h.2.2.1 tr b

theorem pass_only [Countable Msg] (h : P.Ok) (k : Fin J) : (only P k).pass = P.pass := by
  refine lintegral_congr fun d => ?_
  have hm : MeasurableSet {x | ∃ tr l, P.Passes d x tr l} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun tr => MeasurableSet.iUnion fun l =>
      measurable_prodMk_left (Plain.measurableSet_passes h tr l)
  rw [← (preserving_pick h k).measure_preimage hm.nullMeasurableSet]
  congr 1; ext x
  simp [passes_only, Fin.exists_fin_one]

theorem chance_only [Countable Msg] (h : P.Ok) (j : Fin T) (d : D) (x : Fin T → Hold R n ((Fin J → Vec R n) × Ω))
    (tr : List Msg) (l : Fin J) (s : State R n) :
    chance (fun _ l => l) (only P k) j d x tr l s = if k = l then P.chance j d (fun i => pick k (x i)) tr 0 s else 0 := by
  have := h.1.2.1
  split_ifs with hl
  · subst hl
    have e : ∀ c, (fun i => pick k (update x j (swap k (s, c)) i)) = update (fun i => pick k (x i)) j (s, c.2) :=
      fun c => (comp_update (pick k) x j _).trans (by simp [pick, swap]; rfl)
    have hm : MeasurableSet {ω | P.Passes d (update (fun i => pick k (x i)) j (s, ω)) tr 0} :=
      (measurable_const.prodMk ((measurable_update _).comp measurable_prodMk_left)) (Plain.measurableSet_passes h tr 0)
    simp only [chance, passes_only, e, true_and]
    exact (measurePreserving_snd (μ := Measure.pi fun _ : Fin J => P.gauss.pieceDist j)
      (ν := P.coins j)).measure_preimage hm.nullMeasurableSet
  · simp [chance, passes_only, hl]

theorem keyFree_only [Countable Msg] (h : P.Ok) (k : Fin J) {ε : ℝ} (hk : P.KeyFree ε) :
    KeyFree (fun _ l => l) (only P k) ε := fun j => by
  obtain ⟨G, hG, he⟩ := hk j
  have hp := (preserving_pick h k).measurable
  refine ⟨fun v l p => if k = l then G v 0 (p.1, fun i => pick k (p.2.1 i), p.2.2) else 0, fun v l => ?_, ?_⟩
  · beta_reduce
    split_ifs
    exacts [(hG v 0).comp (measurable_fst.prodMk ((hp.comp measurable_snd.fst).prodMk measurable_snd.snd)),
      measurable_const]
  rw [pass_only h]
  refine le_trans (le_of_eq (lintegral_congr fun d => ?_)) he
  have hm : Measurable fun q : ((Fin T → Hold R n Ω) × Vec R n) × Vec R n => q.2 - P.gauss.mul (P.chal d 0) q.1.2 :=
    measurable_snd.sub ((P.gauss.measurable_mul _).comp measurable_fst.snd)
  have h0 : ∀ v, Measurable fun q : ((Fin T → Hold R n Ω) × Vec R n) × Vec R n => ENNReal.ofReal
      (hell (P.density j (P.chal d 0) (P.chance j d q.1.1 v 0) q.1.2 q.2) (G v 0 (d, q.1.1, q.2))) := fun v => by
    have a1 : Measurable fun q : ((Fin T → Hold R n Ω) × Vec R n) × Vec R n =>
        (d, q.1.1, (q.1.2, q.2 - P.gauss.mul (P.chal d 0) q.1.2)) :=
      measurable_const.prodMk (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk hm))
    have a2 : Measurable fun q : ((Fin T → Hold R n Ω) × Vec R n) × Vec R n => (d, q.1.1, q.2) :=
      measurable_const.prodMk (measurable_fst.fst.prodMk measurable_snd)
    exact Gauss.measurable_hell (((P.gauss.measurable_pieceDensity j).comp hm).mul
      ((Plain.measurable_chance h j v 0).comp a1).ennreal_toReal) ((hG v 0).comp a2)
  have h1 : Measurable fun q : (Fin T → Hold R n Ω) × Vec R n => ∑' v, ∫⁻ z, ENNReal.ofReal
      (hell (P.density j (P.chal d 0) (P.chance j d q.1 v 0) q.2 z) (G v 0 (d, q.1, z))) :=
    Measurable.tsum fun v => (h0 v).lintegral_prod_right'
  have h2 : Measurable fun x : Fin T → Hold R n Ω => ∫⁻ u, ∑' v, ∫⁻ z, ENNReal.ofReal
      (hell (P.density j (P.chal d 0) (P.chance j d x v 0) u z) (G v 0 (d, x, z))) ∂volume ∂P.gauss.keyDist j :=
    h1.lintegral_prod_right'
  simp only [Fin.sum_univ_one]
  rw [← (preserving_pick h k).lintegral_comp h2]
  refine lintegral_congr fun x => lintegral_congr fun u => tsum_congr fun v => ?_
  rw [sum_eq_single k (fun l _ hl => by simp [Setting.density, chance_only h, hl.symm, hell]) (by simp)]
  simp only [Setting.density, chance_only h, if_true]
  rfl

/-- At 17 parties, for any distribution of ML-DSA-65 challenges and any size of the block, the block that runs the local
cut on one of its attempts meets the premises of the counts. It passes at least once in 1,950,000 runs. -/
theorem witness (J : ℕ) (hJ : 0 < J) {D : Type} [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data]
    (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Plain 17 11 256 J D ((Fin J → Vec 11 256) × ℝ) Bool, P.data = data ∧
      (∀ d k, P.chal d k = Gauss.negacyclic (c d)) ∧ P.Ok ∧ Pieces P ∧ Mldsa65 P.toSetting ∧
      KeyFree (fun _ l => l) P (1 / 2 ^ 64) ∧ 1 / ((1950000 : ℕ) : ℝ≥0∞) ≤ P.pass ∧ P.pass ≤ J / (60000 : ℕ) := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := witness_turns data c hm hc
  have h5 : Pieces (only (turns65 17 data c 0.4267) ⟨0, hJ⟩) := ⟨_, fun j => ⟨h1.1.2.1 j, rfl⟩⟩
  have h6 : Mldsa65 (only (turns65 17 data c 0.4267) ⟨0, hJ⟩).toSetting :=
    ⟨h2.1, h2.2.1, fun d _ => h2.2.2.1 d 0, h2.2.2.2⟩
  exact ⟨only _ ⟨0, hJ⟩, rfl, fun _ _ => rfl, ok_only h1 _, h5, h6, keyFree_only h1 _ h3, h4.trans (pass_only h1 _).ge,
    attemptsMldsa65.2.2 J J D ℝ Bool _ _ (ok_only h1 _) h5 h6 (keyFree_only h1 _ h3)⟩

end LowerBounds.Reject.Talk.Block
