import LowerBounds.Reject.Talk.Block.Witness.Factor
/-! # Bits that do not read the key part

For each attempt a party holds one uniform coin. It *keeps* the attempt if the coin lies under the chance of the cut.
It *offers* the attempt if the coin lies under a larger level, chosen so that an offer has chance exactly `g` given the key
part. So the offers on attempts that are not released show nothing of the key part. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Block
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω : Type} [MeasurableSpace D] [MeasurableSpace Ω] (S : Setting T R n J D Ω) (g : ℝ)
  (j : Fin T) (d : D) (k : Fin J)

/-- The chance that the cut keeps a fresh piece, given the key part. -/
def keptGiven (u : Vec R n) : ℝ := (∫⁻ y, ENNReal.ofReal (cut S g j d k (u, y)) ∂S.gauss.pieceDist j).toReal

/-- The chance of an offer where the cut does not keep. -/
def extra (u : Vec R n) : ℝ := (g - keptGiven S g j d k u) / (1 - keptGiven S g j d k u)

/-- The chance of an offer, given the state. -/
def offer (s : State R n) : ℝ := cut S g j d k s * (1 - extra S g j d k s.1) + extra S g j d k s.1

/-- The party's offers, one bit for each attempt. -/
def bits (h : Hold R n ((Fin J → Vec R n) × (Fin J → ℝ))) : Fin J → Bool :=
  fun l => decide (h.2.2 l ≤ offer S g j d l (h.1.1, h.2.1 l))

/-- The holdings with the offers `b` that keep attempt `k`. -/
def side (b : Fin J → Bool) : Set (Hold R n ((Fin J → Vec R n) × (Fin J → ℝ))) :=
  {h | bits S g j d h = b ∧ h.2.2 k ≤ cut S g j d k (h.1.1, h.2.1 k)}

/-- The party's pieces and coins. -/
def bag : Measure ((Fin J → Vec R n) × (Fin J → ℝ)) :=
  (Measure.pi fun _ => S.gauss.pieceDist j).prod (Measure.pi fun _ => uniform)

/-- The chance of the offers `b` on the attempts other than `k`. -/
def weight (b : Fin J → Bool) : ℝ := ∏ l ∈ univ.erase k, if b l then g else 1 - g

instance : IsProbabilityMeasure (bag S j) := by unfold bag; infer_instance

variable {S g}

theorem lintegral_cut_le (h : S.gauss.PiecesOk) (hg : 0 ≤ g) (u : Vec R n) :
    ∫⁻ y, ENNReal.ofReal (cut S g j d k (u, y)) ∂S.gauss.pieceDist j ≤ ENNReal.ofReal g := by
  have hr : Measurable fun y => ENNReal.ofReal (S.gauss.ratio j (S.chal d k) (u, y)) :=
    ((S.gauss.measurable_ratio j _).comp measurable_prodMk_left).ennreal_ofReal
  have e : ∫⁻ y, ENNReal.ofReal (S.gauss.ratio j (S.chal d k) (u, y)) ∂S.gauss.pieceDist j = 1 := by
    rw [S.gauss.lintegral_pieceDist j h hr]
    have : ∀ y, ENNReal.ofReal (S.gauss.pieceDensity j y) * ENNReal.ofReal (S.gauss.ratio j (S.chal d k) (u, y)) =
        ENNReal.ofReal (S.gauss.pieceDensity j (y + S.gauss.mul (S.chal d k) u)) := fun y => by
      rw [← ENNReal.ofReal_mul (S.gauss.pieceDensity_nonneg j _), Gauss.Model.ratio,
        mul_div_cancel₀ _ (S.gauss.pieceDensity_pos j h _).ne']
    simp_rw [this]
    rw [lintegral_add_right_eq_self (fun y => ENNReal.ofReal (S.gauss.pieceDensity j y))]
    simpa using (S.gauss.lintegral_pieceDist j h (f := fun _ => 1) measurable_const).symm
  refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (le_of_eq ?_)
  simp_rw [ENNReal.ofReal_mul hg]
  rw [lintegral_const_mul _ hr, e, mul_one]

theorem extra_mem (h : S.gauss.PiecesOk) (hg : 0 ≤ g) (hg1 : g < 1) (u : Vec R n) :
    0 ≤ extra S g j d k u ∧ extra S g j d k u ≤ 1 := by
  have ha : keptGiven S g j d k u ≤ g := ENNReal.toReal_le_of_le_ofReal hg (lintegral_cut_le j d k h hg u)
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem offer_mem (h : S.gauss.PiecesOk) (hg : 0 ≤ g) (hg1 : g < 1) (s : State R n) :
    cut S g j d k s ≤ offer S g j d k s ∧ offer S g j d k s ≤ 1 := by
  have h1 := extra_mem j d k h hg hg1 s.1
  have h2 : cut S g j d k s ≤ 1 := min_le_left _ _
  unfold offer
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h2) h1.1, mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1.2)]

theorem lintegral_offer (h : S.gauss.PiecesOk) (hg : 0 ≤ g) (hg1 : g < 1) (u : Vec R n) :
    ∫⁻ y, ENNReal.ofReal (offer S g j d k (u, y)) ∂S.gauss.pieceDist j = ENNReal.ofReal g := by
  have h1 := extra_mem j d k h hg hg1 u
  have ha : keptGiven S g j d k u ≤ g := ENNReal.toReal_le_of_le_ofReal hg (lintegral_cut_le j d k h hg u)
  have hm : Measurable fun y => ENNReal.ofReal (cut S g j d k (u, y)) :=
    ((measurable_cut_at S g j d k).comp measurable_prodMk_left).ennreal_ofReal
  have e : ∀ y, ENNReal.ofReal (offer S g j d k (u, y)) = ENNReal.ofReal (cut S g j d k (u, y)) *
      ENNReal.ofReal (1 - extra S g j d k u) + ENNReal.ofReal (extra S g j d k u) := fun y => by
    rw [← ENNReal.ofReal_mul (cut_nonneg S hg j d k _),
      ← ENNReal.ofReal_add (mul_nonneg (cut_nonneg S hg j d k _) (sub_nonneg.2 h1.2)) h1.1]; rfl
  simp_rw [e]
  rw [lintegral_add_right _ measurable_const, lintegral_mul_const _ hm, lintegral_const, measure_univ, mul_one,
    ← ENNReal.ofReal_toReal ((lintegral_cut_le j d k h hg u).trans_lt ENNReal.ofReal_lt_top).ne,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 h1.2)) h1.1]
  congr 1
  change keptGiven S g j d k u * _ + _ = _
  have : 1 - keptGiven S g j d k u ≠ 0 := by linarith
  unfold extra; field_simp; ring

theorem measurable_offer (hS : S.Ok) : Measurable fun p : D × State R n => offer S g j p.1 k p.2 := by
  have hc := measurable_cut hS g j k
  have a1 : Measurable fun p : (D × Vec R n) × Vec R n => (p.1.1, (p.1.2, p.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have a2 := ((hc.comp a1).ennreal_ofReal.lintegral_prod_right' (ν := S.gauss.pieceDist j)).ennreal_toReal
  have a3 : Measurable fun p : D × Vec R n => keptGiven S g j p.1 k p.2 := a2
  have a4 : Measurable fun p : D × State R n => (p.1, p.2.1) := measurable_fst.prodMk measurable_snd.fst
  have a5 := a3.comp a4
  have a6 : Measurable fun p : D × State R n => extra S g j p.1 k p.2.1 :=
    (measurable_const.sub a5).div (measurable_const.sub a5)
  exact (hc.mul (measurable_const.sub a6)).add a6

theorem measurableSet_bits (hS : S.Ok) (b : Fin J → Bool) :
    MeasurableSet {p : D × Hold R n ((Fin J → Vec R n) × (Fin J → ℝ)) | bits S g j p.1 p.2 = b} := by
  simp only [funext_iff, Set.ofPred_forall]
  refine MeasurableSet.iInter fun l => ?_
  have a1 : Measurable fun p : D × Hold R n ((Fin J → Vec R n) × (Fin J → ℝ)) => (p.1, (p.2.1.1, p.2.2.1 l)) :=
    measurable_fst.prodMk (measurable_snd.fst.fst.prodMk ((measurable_pi_apply l).comp measurable_snd.snd.fst))
  have a2 := measurableSet_le ((measurable_pi_apply l).comp measurable_snd.snd.snd) ((measurable_offer (g := g) j l hS).comp a1)
  cases b l
  · convert a2.compl using 1; ext p; simp [bits]
  · convert a2 using 1; ext p; simp [bits]

theorem measurableSet_keep (hS : S.Ok) : MeasurableSet {p : D × Hold R n ((Fin J → Vec R n) × (Fin J → ℝ)) |
    p.2.2.2 k ≤ cut S g j p.1 k (p.2.1.1, p.2.2.1 k)} := by
  have a1 : Measurable fun p : D × Hold R n ((Fin J → Vec R n) × (Fin J → ℝ)) => (p.1, (p.2.1.1, p.2.2.1 k)) :=
    measurable_fst.prodMk (measurable_snd.fst.fst.prodMk ((measurable_pi_apply k).comp measurable_snd.snd.fst))
  have a2 := measurableSet_le ((measurable_pi_apply k).comp measurable_snd.snd.snd) ((measurable_cut hS g j k).comp a1)
  exact a2

theorem measurableSet_side (hS : S.Ok) (b : Fin J → Bool) :
    MeasurableSet {p : D × Hold R n ((Fin J → Vec R n) × (Fin J → ℝ)) | p.2 ∈ side S g j p.1 k b} :=
  (measurableSet_bits j hS b).inter (measurableSet_keep j k hS)

theorem weight_nonneg (hg : 0 ≤ g) (hg1 : g < 1) (b : Fin J → Bool) : 0 ≤ weight g k b :=
  prod_nonneg fun l _ => by split_ifs <;> linarith

/-- Given the key part and the piece of attempt `k`, the chance of the offers `b` and a keep is a key-free weight times
the chance of the cut. -/
theorem bag_side (hS : S.Ok) (h : S.gauss.PiecesOk) (hg : 0 ≤ g) (hg1 : g < 1) {b : Fin J → Bool} (hb : b k = true)
    (s : State R n) : bag S j {c | swap k (s, c) ∈ side S g j d k b} = ENNReal.ofReal (weight g k b * cut S g j d k s) := by
  have hm : MeasurableSet {c | swap k (s, c) ∈ side S g j d k b} :=
    (measurable_const.prodMk ((measurable_swap k).comp measurable_prodMk_left)) (measurableSet_side j k hS b)
  have ho := fun l y => offer_mem j d l h hg hg1 (s.1, y)
  have hom : ∀ l, Measurable fun y => ENNReal.ofReal (offer S g j d l (s.1, y)) := fun l => by
    have a1 : Measurable fun y : Vec R n => (d, (s.1, y)) := measurable_const.prodMk measurable_prodMk_left
    have a2 := ((measurable_offer (g := g) j l hS).comp a1).ennreal_ofReal
    exact a2
  let f : Fin J → Vec R n → ℝ≥0∞ := fun l y => if l = k then ENNReal.ofReal (cut S g j d k s) else
    if b l then ENNReal.ofReal (offer S g j d l (s.1, y)) else 1 - ENNReal.ofReal (offer S g j d l (s.1, y))
  have hf : ∀ l, Measurable (f l) := fun l => by
    simp only [f]; split_ifs
    exacts [measurable_const, hom l, measurable_const.sub (hom l)]
  have e : ∀ ys : Fin J → Vec R n, (Measure.pi fun _ => uniform) (Prod.mk ys ⁻¹' {c | swap k (s, c) ∈ side S g j d k b}) =
      ∏ l, f l (ys l) := fun ys => by
    have e1 : Prod.mk ys ⁻¹' {c | swap k (s, c) ∈ side S g j d k b} = Set.univ.pi fun l =>
        if l = k then {ω | ω ≤ cut S g j d k s} else
          if b l then {ω | ω ≤ offer S g j d l (s.1, ys l)} else {ω | ω ≤ offer S g j d l (s.1, ys l)}ᶜ := by
      ext ω
      simp only [side, bits, swap, Set.mem_preimage, Set.mem_ofPred_eq, update_self, funext_iff, Set.mem_pi,
        Set.mem_univ, true_imp_iff]
      refine ⟨fun ⟨h1, h2⟩ l => ?_, fun h1 => ⟨fun l => ?_, by simpa using h1 k⟩⟩
      · have := h1 l
        split_ifs with hl hb'
        · subst hl; exact h2
        · simpa [update_of_ne hl, hb'] using this
        · simpa [update_of_ne hl, hb'] using this
      · have := h1 l
        by_cases hl : l = k
        · subst hl
          rw [if_pos rfl] at this
          simp only [hb, update_self, decide_eq_true_eq]; exact le_trans this (ho l s.2).1
        · rw [if_neg hl] at this
          cases hb' : b l <;> simpa [hb', update_of_ne hl] using this
    rw [e1, Measure.pi_pi]
    refine prod_congr rfl fun l _ => ?_
    simp only [f]
    split_ifs
    · exact uniform_le (min_le_left _ _)
    · exact uniform_le (ho l _).2
    · rw [← uniform_le (ho l _).2]; exact prob_compl_eq_one_sub measurableSet_Iic
  rw [bag, Measure.prod_apply hm]
  simp_rw [e]
  rw [Gauss.lintegral_pi_prod _ hf, ← prod_erase_mul _ _ (mem_univ k), ENNReal.ofReal_mul (weight_nonneg k hg hg1 b), weight,
    ENNReal.ofReal_prod_of_nonneg fun l _ => by split_ifs <;> linarith]
  congr 1
  · refine prod_congr rfl fun l hl => ?_
    simp only [f, if_neg (ne_of_mem_erase hl)]
    split_ifs
    · exact lintegral_offer j d l h hg hg1 _
    · rw [lintegral_sub (hom l) ((lintegral_offer j d l h hg hg1 _).trans_ne ENNReal.ofReal_ne_top)
        (ae_of_all _ fun y => ENNReal.ofReal_le_one.2 (ho l y).2), lintegral_offer j d l h hg hg1, lintegral_const,
        measure_univ, mul_one, ENNReal.ofReal_sub _ hg, ENNReal.ofReal_one]
  · simp [f]

end LowerBounds.Reject.Talk.Block
