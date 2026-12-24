import LowerBounds.Reject.Talk.Block.Choice.Witness.Pieces
import LowerBounds.Reject.Talk.Main
import LowerBounds.Reject.Talk.Split.Witness.Basic
/-! # A party picks the split by a message

Take one plain protocol for each of `J` splits. A fixed party names a split in a first message, by a private coin, and the
parties run the protocol of that split on the pieces drawn for it. Chances of a pass and errors mix by the coin,
so a pick by a coin alone gains nothing. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Block.Choice
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

/-- The key part, the piece of attempt `k` and the coins of its protocol. -/
def pick (k : Fin J) (h : Hold R n ((Fin J → Vec R n) × Fin J × Ω)) : Hold R n Ω := ((h.1.1, h.2.1 k), h.2.2.2)

/-- A transcript of the protocol for split `a`, after the message that names `a`. -/
def lift (a : Fin J) (l : List Msg) : List (Fin J × Option Msg) := l.map (fun m => (a, some m)) ++ [(a, none)]

/-- The messages after the first. -/
def strip (tr : List (Fin J × Option Msg)) : List Msg := tr.filterMap Prod.snd

theorem strip_lift (a : Fin J) (l : List Msg) : strip (lift a l) = l := by
  simp [strip, lift, List.filterMap_map]

theorem lift_head (a : Fin J) (l : List Msg) : ∃ o tl, lift a l = (a, o) :: tl := by
  cases l with
  | nil => exact ⟨_, _, rfl⟩
  | cons m l => exact ⟨_, _, rfl⟩

variable (S : Setting T R n 1 D Ω) (sh : Fin J → Fin T → Fin R → ℝ) (F : Fin J → Plain T R n 1 D Ω Msg)

/-- The protocol `F a` in the setting `S` with the split `sh a`. -/
def member (a : Fin J) : Plain T R n 1 D Ω Msg := { F a with toSetting := { S with share := sh a } }

/-- Party `p` names a split by a coin of distribution `ρ`, and the parties run its protocol. -/
def picked (p : Fin T) (ρ : Measure (Fin J)) :
    Plain T R n J D ((Fin J → Vec R n) × Fin J × Ω) (Fin J × Option Msg) where
  data := S.data
  chal d _ := S.chal d 0
  width := S.width
  share := S.share
  spread := S.spread
  coins j := (Measure.pi fun a => (member S sh F a).gauss.pieceDist j).prod (ρ.prod (S.coins j))
  next d tr := match tr with
    | [] => some p
    | e :: _ => (F e.1).next d (strip tr)
  send j d tr h := match tr with
    | [] => (h.2.2.1, none)
    | e :: _ => (e.1, some ((F e.1).send j d (strip tr) (pick e.1 h)))
  verdict d tr := match tr with
    | [] => none
    | e :: _ => ((F e.1).verdict d (strip tr)).map fun _ => e.1

/-- Its attempts have the widths of `S`, the splits `sh` and fresh pieces. -/
def plan : Plan T R n J ((Fin J → Vec R n) × Fin J × Ω) := slots (fun _ => S.width) sh fun _ k => k

variable {S sh F} {p : Fin T} {ρ : Measure (Fin J)}

theorem measurable_pick (k : Fin J) : Measurable (pick (R := R) (n := n) (Ω := Ω) k) :=
  (measurable_fst.fst.prodMk ((measurable_pi_apply k).comp measurable_snd.fst)).prodMk measurable_snd.snd.snd

theorem at_lift (a : Fin J) (l : List Msg) (d : D) :
    (picked S sh F p ρ).next d (lift a l) = (F a).next d l ∧
    (picked S sh F p ρ).verdict d (lift a l) = ((F a).verdict d l).map (fun _ => a) ∧
    ∀ j h, (picked S sh F p ρ).send j d (lift a l) h = (a, some ((F a).send j d l (pick a h))) := by
  obtain ⟨o, tl, e⟩ := lift_head a l
  have := strip_lift a l
  rw [e] at this ⊢
  simp only [picked, this, true_and, implies_true]

theorem run_picked (d : D) (x : Fin T → Hold R n ((Fin J → Vec R n) × Fin J × Ω)) (t : ℕ) :
    (picked S sh F p ρ).run d x (t + 1) =
      lift (x p).2.2.1 ((member S sh F (x p).2.2.1).run d (fun i => pick (x p).2.2.1 (x i)) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rcases h : (member S sh F (x p).2.2.1).next d ((member S sh F (x p).2.2.1).run d
      (fun i => pick (x p).2.2.1 (x i)) t) with _ | j
    · rw [Plain.run_none h, Plain.run_none (by rw [ih]; exact (at_lift _ _ d).1.trans h), ih]
    · rw [Plain.run_some h, Plain.run_some (j := j) (by rw [ih]; exact (at_lift _ _ d).1.trans h), ih,
        (at_lift _ _ d).2.2]
      rfl

theorem passes_picked (d : D) (x : Fin T → Hold R n ((Fin J → Vec R n) × Fin J × Ω)) (tr : List (Fin J × Option Msg))
    (k : Fin J) : (picked S sh F p ρ).Passes d x tr k ↔
      tr = lift k (strip tr) ∧ (x p).2.2.1 = k ∧ (member S sh F k).Passes d (fun i => pick k (x i)) (strip tr) 0 := by
  constructor
  · rintro ⟨⟨t, rfl⟩, h1, h2⟩
    cases t with
    | zero => exact absurd h1 (by simp [Plain.run, picked])
    | succ t =>
      rw [run_picked] at h1 h2 ⊢
      rw [(at_lift _ _ d).1] at h1
      rw [(at_lift _ _ d).2.1, Option.map_eq_some_iff] at h2
      obtain ⟨b, h2, rfl⟩ := h2
      rw [strip_lift]
      exact ⟨rfl, rfl, ⟨t, rfl⟩, h1, h2.trans (congrArg _ (Subsingleton.elim _ _))⟩
  · rintro ⟨e, rfl, ⟨t, ht⟩, h1, h2⟩
    rw [e]
    refine ⟨⟨t + 1, by rw [run_picked, ht]⟩, (at_lift _ _ d).1.trans h1, (at_lift _ _ d).2.1.trans ?_⟩
    rw [show (F _).verdict d (strip tr) = some 0 from h2]; rfl

theorem ok_picked [IsProbabilityMeasure ρ] (hS : S.Ok) (h : ∀ a, (member S sh F a).Ok) : (picked S sh F p ρ).Ok := by
  have := hS.2.1
  refine ⟨⟨hS.1, fun j => by unfold picked; infer_instance, fun _ => hS.2.2 0⟩, fun tr a => ?_, fun tr a => ?_,
    fun j tr m => ?_⟩
  · cases tr with
    | nil => exact MeasurableSet.const (some p = a)
    | cons e tl => exact (h e.1).2.1 _ a
  · cases tr with
    | nil => exact MeasurableSet.const (none = a)
    | cons e tl =>
      have e1 : {d | (picked S sh F p ρ).verdict d (e :: tl) = a} = ⋃ b ∈ {b : Option (Fin 1) | b.map (fun _ => e.1) = a},
          {d | (member S sh F e.1).verdict d (strip (e :: tl)) = b} := by
        ext d; simp [picked, member]
      rw [e1]
      exact MeasurableSet.biUnion (Set.to_countable _) fun b _ => (h e.1).2.2.1 _ b
  · cases tr with
    | nil =>
      have e1 : {q : D × Hold R n ((Fin J → Vec R n) × Fin J × Ω) | (picked S sh F p ρ).send j q.1 [] q.2 = m} =
          {q | q.2.2.2.1 = m.1} ∩ {_q | none = m.2} := by
        ext q; simp [picked, Prod.ext_iff]
      rw [e1]
      exact (measurable_snd.snd.snd.fst (measurableSet_singleton m.1)).inter (MeasurableSet.const _)
    | cons e tl =>
      have e1 : {q : D × Hold R n ((Fin J → Vec R n) × Fin J × Ω) | (picked S sh F p ρ).send j q.1 (e :: tl) q.2 = m} =
          ⋃ b ∈ ({b | (e.1, some b) = m} : Set Msg), (fun q => (q.1, pick e.1 q.2)) ⁻¹'
            {q : D × Hold R n Ω | (member S sh F e.1).send j q.1 (strip (e :: tl)) q.2 = b} := by
        ext q; simp [picked, member]
      rw [e1]
      exact MeasurableSet.biUnion (Set.Subsingleton.finite fun a ha b hb =>
        Option.some.inj (Prod.mk.inj (Eq.trans ha (Eq.symm hb))).2).countable fun b _ =>
        (measurable_fst.prodMk ((measurable_pick e.1).comp measurable_snd)) ((h e.1).2.2.2 j _ b)

theorem pieces_picked [IsProbabilityMeasure ρ] (hS : S.Ok) : Pieces (plan S sh) (picked S sh F p ρ) := by
  have := hS.2.1
  exact in_slots (fun j a => (member S sh F a).gauss.pieceDist j) (fun j => ρ.prod (S.coins j)) (fun _ => rfl)
    fun _ _ => rfl

/-- The holdings for split `k` and the coin of party `p` are independent. -/
theorem preserving_pick [IsProbabilityMeasure ρ] (hS : S.Ok) (k : Fin J) :
    MeasurePreserving (fun x => (fun i => pick k (x i), (x p).2.2.1)) (picked S sh F p ρ).play
      ((member S sh F k).play.prod ρ) := by
  have := hS.2.1
  have : ∀ j, IsProbabilityMeasure ((picked S sh F p ρ).coins j) := fun j => by unfold picked; infer_instance
  have : ∀ j, IsProbabilityMeasure ((member S sh F k).coins j) := hS.2.1
  have h1 : ∀ j, MeasurePreserving (fun h => (pick k h, h.2.2.1))
      (((picked S sh F p ρ).gauss.stateDist j).prod ((picked S sh F p ρ).coins j))
      ((((member S sh F k).gauss.stateDist j).prod ((member S sh F k).coins j)).prod ρ) := fun j => by
    have a1 := (measurePreserving_fst (μ := S.gauss.keyDist j) (ν := S.gauss.pieceDist j)).prod
      ((measurePreserving_eval (fun a => (member S sh F a).gauss.pieceDist j) k).prod
        (Measure.measurePreserving_swap (μ := ρ) (ν := S.coins j)))
    have a2 := (measurePreserving_prodAssoc (S.gauss.keyDist j) ((member S sh F k).gauss.pieceDist j)
      ((S.coins j).prod ρ)).symm MeasurableEquiv.prodAssoc
    have a3 := (measurePreserving_prodAssoc ((S.gauss.keyDist j).prod ((member S sh F k).gauss.pieceDist j))
      (S.coins j) ρ).symm MeasurableEquiv.prodAssoc
    exact (a3.comp a2).comp a1
  have h2 := measurePreserving_pi _ _ h1
  have h3 := measurePreserving_arrowProdEquivProdArrow (Hold R n Ω) (Fin J) (Fin T)
    (fun j => ((member S sh F k).gauss.stateDist j).prod ((member S sh F k).coins j)) fun _ => ρ
  have : IsProbabilityMeasure (member S sh F k).play := by unfold Setting.play; infer_instance
  have h4 := (MeasurePreserving.id (member S sh F k).play).prod (measurePreserving_eval (fun _ : Fin T => ρ) p)
  exact (h4.comp h3).comp h2

theorem pass_picked [Countable Msg] [IsProbabilityMeasure ρ] (hS : S.Ok) (h : ∀ a, (member S sh F a).Ok) :
    (picked S sh F p ρ).pass = ∑ k, ρ {k} * (member S sh F k).pass := by
  have hm : ∀ k, MeasurableSet {q : D × (Fin T → Hold R n Ω) | ∃ l b, (member S sh F k).Passes q.1 q.2 l b} := fun k => by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun b => Plain.measurableSet_passes (h k) l b
  have hp := fun k => Setting.prob_play (h k).1
  have hm' : ∀ k, Measurable fun d => (member S sh F k).play {y | ∃ l b, (member S sh F k).Passes d y l b} :=
    fun k => measurable_measure_prodMk_left (hm k)
  have e : ∀ d, (picked S sh F p ρ).play {x | ∃ tr k, (picked S sh F p ρ).Passes d x tr k} =
      ∑ k, ρ {k} * (member S sh F k).play {y | ∃ l b, (member S sh F k).Passes d y l b} := fun d => by
    have hs : ∀ k, MeasurableSet ({y | ∃ l b, (member S sh F k).Passes d y l b} ×ˢ ({k} : Set (Fin J))) := fun k =>
      (measurable_prodMk_left (hm k)).prod (measurableSet_singleton k)
    have e1 : {x | ∃ tr k, (picked S sh F p ρ).Passes d x tr k} = ⋃ k, (fun x => (fun i => pick k (x i), (x p).2.2.1)) ⁻¹'
        ({y | ∃ l b, (member S sh F k).Passes d y l b} ×ˢ ({k} : Set (Fin J))) := by
      ext x
      simp only [passes_picked, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
        Fin.exists_fin_one]
      exact ⟨fun ⟨tr, k, _, h2, h3⟩ => ⟨k, ⟨_, h3⟩, h2⟩, fun ⟨k, ⟨l, h3⟩, h2⟩ =>
        ⟨lift k l, k, by rw [strip_lift], h2, by rwa [strip_lift]⟩⟩
    rw [e1, measure_iUnion (fun k l hkl => Set.disjoint_left.2 fun x h1 h2 => hkl (h1.2.symm.trans h2.2))
      fun k => (preserving_pick (sh := sh) (F := F) (p := p) (ρ := ρ) hS k).measurable (hs k), tsum_fintype]
    exact sum_congr rfl fun k _ => by
      rw [(preserving_pick hS k).measure_preimage (hs k).nullMeasurableSet, Measure.prod_prod, mul_comm]
  simp only [Plain.pass, e]
  rw [lintegral_finsetSum _ fun k _ => (hm' k).const_mul _]
  exact sum_congr rfl fun k _ => lintegral_const_mul _ (hm' k)

/-- The weight of split `k` in what the coalition of all but `j` sees, when the coin of `p` in its draw is `a`. -/
def weigh (p : Fin T) (ρ : Measure (Fin J)) (j : Fin T) (k a : Fin J) : ℝ≥0∞ :=
  if j = p then ρ {k} else if a = k then 1 else 0

theorem chance_picked [Countable Msg] [DecidableEq Msg] [IsProbabilityMeasure ρ] (h : ∀ a, (member S sh F a).Ok) (j : Fin T) (d : D)
    (x : Fin T → Hold R n ((Fin J → Vec R n) × Fin J × Ω)) (tr : List (Fin J × Option Msg)) (k : Fin J) (s : State R n) :
    chance (plan S sh) (picked S sh F p ρ) j d x tr k s = if tr = lift k (strip tr) then
      weigh p ρ j k (x p).2.2.1 * (member S sh F k).chance j d (fun i => pick k (x i)) (strip tr) 0 s else 0 := by
  have : ∀ j, IsProbabilityMeasure (S.coins j) := (h k).1.2.1
  split_ifs with ht
  swap
  · simp [chance, passes_picked, ht]
  have e : ∀ c : Vec R n × (Fin J → Vec R n) × Fin J × Ω, (fun i => pick k (update x j ((s.1, c.1),
      (update c.2.1 k s.2, c.2.2)) i)) = update (fun i => pick k (x i)) j (s, c.2.2.2) :=
    fun c => (comp_update (pick k) x j _).trans (by simp [pick]; rfl)
  have hm : MeasurableSet {ω | (member S sh F k).Passes d (update (fun i => pick k (x i)) j (s, ω)) (strip tr) 0} :=
    (measurable_const.prodMk ((measurable_update _).comp measurable_prodMk_left)) (Plain.measurableSet_passes (h k) _ 0)
  have hp : MeasurePreserving (fun c : Vec R n × (Fin J → Vec R n) × Fin J × Ω => c.2.2)
      (((picked S sh F p ρ).gauss.pieceDist j).prod ((picked S sh F p ρ).coins j)) (ρ.prod (S.coins j)) :=
    (measurePreserving_snd (μ := Measure.pi fun a => (member S sh F a).gauss.pieceDist j)).comp
      (measurePreserving_snd (ν := (Measure.pi fun a => (member S sh F a).gauss.pieceDist j).prod (ρ.prod (S.coins j))))
  simp only [chance, passes_picked, plan, slots, e, ← ht, true_and, weigh]
  by_cases hj : j = p
  · subst hj
    simp only [update_self, if_true]
    exact (hp.measure_preimage ((measurableSet_singleton k).prod hm).nullMeasurableSet).trans (Measure.prod_prod _ _)
  · simp only [update_of_ne (Ne.symm hj), if_neg hj]
    split_ifs with ha
    · simp only [ha, true_and, one_mul]
      exact (measurePreserving_snd.comp hp).measure_preimage hm.nullMeasurableSet
    · simp [ha]

theorem keyFree_picked [Countable Msg] [IsProbabilityMeasure ρ] (hS : S.Ok) (h : ∀ a, (member S sh F a).Ok) {ε : ℝ}
    (hk : ∀ a, (member S sh F a).KeyFree ε) : KeyFree (plan S sh) (picked S sh F p ρ) ε := fun j => by
  classical
  choose G hG he using fun a => hk a j
  have hp := fun k => preserving_pick (sh := sh) (F := F) (p := p) (ρ := ρ) hS k
  have hpl := fun k => Setting.prob_play (h k).1
  have hw : ∀ k a, weigh p ρ j k a ≠ ∞ := fun k a => by
    unfold weigh; split_ifs
    exacts [measure_ne_top _ _, ENNReal.one_ne_top, ENNReal.zero_ne_top]
  have hw1 : ∀ k, ∫⁻ a, weigh p ρ j k a ∂ρ = ρ {k} := fun k => by
    by_cases hj : j = p
    · simp [weigh, hj]
    · simp only [weigh, if_neg hj]
      rw [← lintegral_indicator_one (measurableSet_singleton k)]
      exact lintegral_congr fun a => by by_cases ha : a = k <;> simp [ha]
  refine ⟨fun tr k q => if tr = lift k (strip tr) then (weigh p ρ j k (q.2.1 p).2.2.1).toReal *
    G k (strip tr) 0 (q.1, fun i => pick k (q.2.1 i), q.2.2) else 0, fun tr k => ?_, ?_⟩
  · beta_reduce
    split_ifs
    · have a1 := (hp k).measurable.comp (measurable_snd.fst :
        Measurable fun q : D × (Fin T → Hold R n ((Fin J → Vec R n) × Fin J × Ω)) × Vec R n => q.2.1)
      exact ((Measurable.of_discrete (f := fun a => (weigh p ρ j k a).toReal)).comp a1.snd).mul
        ((hG k _ 0).comp (measurable_fst.prodMk (a1.fst.prodMk measurable_snd.snd)))
    · exact measurable_const
  let E : Fin J → D → (Fin T → Hold R n Ω) → Vec R n → ℝ≥0∞ := fun k d y u => ∑' l, ∫⁻ z, ENNReal.ofReal
    (hell ((member S sh F k).density j (S.chal d 0) ((member S sh F k).chance j d y l 0) u z) (G k l 0 (d, y, z)))
  have hE : ∀ k d, Measurable fun q : (Fin T → Hold R n Ω) × Vec R n => E k d q.1 q.2 := fun k d => by
    have hm : Measurable fun q : ((Fin T → Hold R n Ω) × Vec R n) × Vec R n =>
        q.2 - (member S sh F k).gauss.mul (S.chal d 0) q.1.2 :=
      measurable_snd.sub (((member S sh F k).gauss.measurable_mul _).comp measurable_fst.snd)
    have a1 : Measurable fun q : ((Fin T → Hold R n Ω) × Vec R n) × Vec R n =>
        (d, q.1.1, (q.1.2, q.2 - (member S sh F k).gauss.mul (S.chal d 0) q.1.2)) :=
      measurable_const.prodMk (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk hm))
    have a2 : Measurable fun q : ((Fin T → Hold R n Ω) × Vec R n) × Vec R n => (d, q.1.1, q.2) :=
      measurable_const.prodMk (measurable_fst.fst.prodMk measurable_snd)
    exact Measurable.tsum fun l => (Gauss.measurable_hell ((((member S sh F k).gauss.measurable_pieceDensity j).comp hm).mul
      ((Plain.measurable_chance (h k) j l 0).comp a1).ennreal_toReal) ((hG k l 0).comp a2)).lintegral_prod_right'
  have hE' : ∀ k d, Measurable fun y => ∫⁻ u, E k d y u ∂S.gauss.keyDist j := fun k d => (hE k d).lintegral_prod_right'
  have e1 : ∀ d x u, ∑' tr, ∑ k, ∫⁻ z, ENNReal.ofReal (hell ((attempt (plan S sh) (picked S sh F p ρ) k).density j
      ((picked S sh F p ρ).chal d k) (chance (plan S sh) (picked S sh F p ρ) j d x tr k) u z)
      (if tr = lift k (strip tr) then (weigh p ρ j k (x p).2.2.1).toReal *
        G k (strip tr) 0 (d, fun i => pick k (x i), z) else 0)) =
      ∑ k, weigh p ρ j k (x p).2.2.1 * E k d (fun i => pick k (x i)) u := fun d x u => by
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine sum_congr rfl fun k _ => ?_
    rw [← ENNReal.tsum_mul_left, ← (LeftInverse.injective (strip_lift (Msg := Msg) k)).tsum_eq fun tr ht => ?_]
    · refine tsum_congr fun l => ?_
      rw [← lintegral_const_mul' _ _ (hw k _)]
      refine lintegral_congr fun z => ?_
      conv_rhs => rw [← ENNReal.ofReal_toReal (hw k (x p).2.2.1), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← Gauss.hell_mul ENNReal.toReal_nonneg]
      simp only [Setting.density, chance_picked h, strip_lift, if_true, ENNReal.toReal_mul]
      congr 2
      exact mul_left_comm _ _ _
    · by_contra hn
      have : tr ≠ lift k (strip tr) := fun e => hn ⟨_, e.symm⟩
      simp [Setting.density, chance_picked h, this, hell] at ht
  have e2 : ∀ d, ∫⁻ x, ∫⁻ u, ∑ k, weigh p ρ j k (x p).2.2.1 * E k d (fun i => pick k (x i)) u ∂S.gauss.keyDist j
      ∂(picked S sh F p ρ).play = ∑ k, ρ {k} * (member S sh F k).errorAt j ((member S sh F k).chance j) (G k) d :=
    fun d => by
      have a1 : ∀ k, Measurable fun q : (Fin T → Hold R n Ω) × Fin J =>
          weigh p ρ j k q.2 * ∫⁻ u, E k d q.1 u ∂S.gauss.keyDist j := fun k =>
        ((Measurable.of_discrete (f := weigh p ρ j k)).comp measurable_snd).mul ((hE' k d).comp measurable_fst)
      have a2 : ∀ x : Fin T → Hold R n ((Fin J → Vec R n) × Fin J × Ω), ∫⁻ u, ∑ k, weigh p ρ j k (x p).2.2.1 *
          E k d (fun i => pick k (x i)) u ∂S.gauss.keyDist j =
          ∑ k, weigh p ρ j k (x p).2.2.1 * ∫⁻ u, E k d (fun i => pick k (x i)) u ∂S.gauss.keyDist j := fun x => by
        have a3 : ∀ k, Measurable fun u => E k d (fun i => pick k (x i)) u := fun k =>
          (hE k d).of_uncurry_left
        rw [lintegral_finsetSum _ fun k _ => (a3 k).const_mul _]
        exact sum_congr rfl fun k _ => lintegral_const_mul' _ _ (hw k _)
      refine (lintegral_congr a2).trans ((lintegral_finsetSum _ fun k _ => (a1 k).comp (hp k).measurable).trans ?_)
      refine sum_congr rfl fun k _ => ((hp k).lintegral_comp (a1 k)).trans ?_
      rw [lintegral_prod_symm _ (a1 k).aemeasurable]
      simp_rw [lintegral_const_mul _ (hE' k d)]
      rw [lintegral_mul_const _ Measurable.of_discrete, hw1]
      simp only [Setting.errorAt, Fin.sum_univ_one, E]; rfl
  have me := fun k => Setting.measurable_errorAt (h k).1 j (Plain.measurable_chance (h k) j) (hG k)
  refine (lintegral_congr fun d => (lintegral_congr fun x => lintegral_congr (e1 d x)).trans (e2 d)).trans_le ?_
  rw [lintegral_finsetSum _ fun k _ => (me k).const_mul _, pass_picked hS h, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [lintegral_const_mul _ (me k), mul_left_comm]
  exact mul_le_mul_right (he k) _

/-- At 17 parties, let attempt `a` give party `a` a fifth of the nonce's variance and each other party a twentieth. Party 0
names the attempt by a private coin of any distribution, and the parties run the local cut on it, spoken in turn. For
any distribution of ML-DSA-65 challenges this block meets the premises of the counts, releases attempt `a` only if party
0 names it, and passes with chance between 1/7,000,000 and 1/60,000. The upper end is the count for one attempt, which
holds for each split, so this block does not use the factor 17. -/
theorem witness (ρ : Measure (Fin 17)) [IsProbabilityMeasure ρ] {D : Type} [MeasurableSpace D] (data : Measure D)
    [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ (A : Plan 17 11 256 17 ((Fin 17 → Vec 11 256) × Fin 17 × ℝ))
      (P : Plain 17 11 256 17 D ((Fin 17 → Vec 11 256) × Fin 17 × ℝ) (Fin 17 × Option Bool)),
      (∀ a j r, A.sh a j r = if j = a then 1 / 5 else 1 / 20) ∧
      (∀ j a y ω, A.fill j a (y, ω) = (update ω.1 a y, ω.2)) ∧ P.data = data ∧
      (∀ d k, P.chal d k = Gauss.negacyclic (c d)) ∧ (∀ j, (P.coins j).map (·.2.1) = ρ) ∧
      (∀ d x tr a, P.Passes d x tr a → (x 0).2.2.1 = a) ∧ P.Ok ∧ Pieces A P ∧ (∀ k, Mldsa65 (attempt A P k)) ∧
      KeyFree A P (1 / 2 ^ 64) ∧ 1 / ((7000000 : ℕ) : ℝ≥0∞) ≤ P.pass ∧ P.pass ≤ 1 / 60000 := by
  have hS : (setting65 17 data c 6.3 1.41).Ok := ok_setting65 hm
  have hM := fun a => Split.mldsa65_uneven a data hc
  have h := fun a => cut_turns (S := Split.uneven a data c) (g := 0.3957) (ε := 1 / 2 ^ 64) (s := 58) (by exact hS) rfl
    (hM a).1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Split.moment_uneven a data hc)
    (Gauss.error_le (by norm_num) (by norm_num) (by norm_num))
  let sh : Fin 17 → Fin 17 → Fin 11 → ℝ := fun a j _ => if j = a then 1 / 5 else 1 / 20
  let F := fun a => turns (Split.uneven a data c) (cutKeep (Split.uneven a data c) 0.3957)
  have h1 := ok_picked (sh := sh) (F := F) (p := 0) (ρ := ρ) hS fun a => (h a).1
  have h2 := pieces_picked (sh := sh) (F := F) (p := 0) (ρ := ρ) hS
  have h3 : ∀ k, Mldsa65 (attempt (plan (setting65 17 data c 6.3 1.41) sh) (picked (setting65 17 data c 6.3 1.41) sh F 0 ρ) k) := fun k =>
    ⟨(hM k).1, rfl, fun d _ => (hM k).2.2.1 d 0, (hM k).2.2.2⟩
  have h4 := keyFree_picked (sh := sh) (F := F) (p := 0) (ρ := ρ) hS (fun a => (h a).1) fun a => (h a).2.1
  refine ⟨plan (setting65 17 data c 6.3 1.41) sh, picked (setting65 17 data c 6.3 1.41) sh F 0 ρ, fun _ _ _ => rfl, fun _ _ _ _ => rfl, rfl,
    fun _ _ => rfl, fun j => ?_,
    fun d x tr a hp => ((passes_picked d x tr a).1 hp).2.1, h1, h2, h3, h4, ?_, ?_⟩
  · exact ((measurePreserving_fst (μ := ρ) (ν := uniform)).comp (measurePreserving_snd (μ := Measure.pi fun a =>
      (member (setting65 17 data c 6.3 1.41) sh F a).gauss.pieceDist j))).map_eq
  · rw [pass_picked (sh := sh) (F := F) hS fun a => (h a).1]
    refine le_trans ?_ (sum_le_sum fun a _ => mul_le_mul_right (h a).2.2 _)
    rw [← sum_mul, sum_measure_singleton, coe_univ, measure_univ, one_mul, ← ENNReal.ofReal_pow (by norm_num)]
    exact Gauss.one_div_le_ofReal (by norm_num) (by norm_num)
  · rw [pass_picked (sh := sh) (F := F) hS fun a => (h a).1]
    refine (sum_le_sum fun a _ => mul_le_mul_right ((Talk.attemptsMldsa65 D ℝ Bool).2.2 _ (h a).1 (hM a) (h a).2.1) _).trans ?_
    rw [← sum_mul, sum_measure_singleton, coe_univ, measure_univ, one_mul]

end LowerBounds.Reject.Talk.Block.Choice
