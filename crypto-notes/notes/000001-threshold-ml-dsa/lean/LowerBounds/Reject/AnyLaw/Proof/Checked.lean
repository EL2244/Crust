import LowerBounds.Reject.AnyLaw.Proof.CheckedChange
import LowerBounds.Reject.AnyLaw.Proof.CheckedPoint
import LowerBounds.Reject.Checked.Proof.Joint
/-! # The bound for checked inputs

We take all parties as one. Each simulation gives a function of all responses and key parts that does not read one key
part, with the same error. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Joint
open MeasureTheory ProbabilityTheory Function Real
open LowerBounds.Reject.Gauss (hell measurable_hell swap_three)
open scoped ENNReal NNReal

variable {T : ℕ} {D U G : Type} [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G] [MeasurableNeg G] {M : Test T D U G}

/-- The states that give the responses `z` under the key parts `u`. -/
def back (M : Test T D U G) (d : D) (z : Fin T → G) (u : Fin T → U) : Fin T → U × G :=
  fun i => (u i, z i - M.shift d (u i))

/-- The joint density of the responses `z` on a pass, under the key parts `u`. -/
def joint (M : Test T D U G) (d : D) (z : Fin T → G) (u : Fin T → U) : ℝ≥0 :=
  (∏ i, M.piece i d (z i - M.shift d (u i))) * M.both d (back M d z u)

/-- The simulation of party `j`'s response, carried to all responses, with `a` for its coins. -/
def lifted (M : Test T D U G) (d : D) (j : Fin T) (S : D × (Fin T → U × G) × G → ℝ≥0) (a : U × G) (z : Fin T → G)
    (u : Fin T → U) : ℝ :=
  (∏ i ∈ Finset.univ.erase j, M.piece i d (z i - M.shift d (u i)) : ℝ≥0) * S (d, update (back M d z u) j a, z j)

/-- The error of a simulation at the data `d` and the states `x`. -/
def errAt (M : Test T D U G) (j : Fin T) (S : D × (Fin T → U × G) × G → ℝ≥0) (d : D) (x : Fin T → U × G) : ℝ≥0∞ :=
  ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (M.density j d (fun s => M.both d (update x j s)) u z) (S (d, x, z))) ∂M.vol ∂M.key j

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem lifted_update (d : D) (j : Fin T) (S : D × (Fin T → U × G) × G → ℝ≥0) (a : U × G) (z : Fin T → G)
    (u : Fin T → U) (b : U) : lifted M d j S a z (update u j b) = lifted M d j S a z u := by
  unfold lifted
  congr 2
  · exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]
  · congr 3
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [back, update_of_ne hi]

section
variable {X : Type*} [MeasurableSpace X] (h : M.Ok)
include h

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem m_piece (i : Fin T) {d : X → D} {y : X → G} (hd : Measurable d) (hy : Measurable y) :
    Measurable fun p => M.piece i (d p) (y p) := (h.1.2.2.2.1 i).1.comp (hd.prodMk hy)

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem m_shift {d : X → D} {u : X → U} (hd : Measurable d) (hu : Measurable u) :
    Measurable fun p => M.shift (d p) (u p) := h.1.2.2.2.2.1.comp (hd.prodMk hu)

omit [MeasurableNeg G] in
theorem m_both {d : X → D} {x : X → Fin T → U × G} (hd : Measurable d) (hx : Measurable x) :
    Measurable fun p => M.both (d p) (x p) := by
  have h1 : Measurable fun p i => M.response (d p) (x p i) := measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply i).comp hx).snd.add (m_shift h hd ((measurable_pi_apply i).comp hx).fst)
  have h2 : Measurable fun p => M.acc (d p) (x p) := h.2.1.comp (hd.prodMk hx)
  have h3 : Measurable fun p => M.keep (d p) fun i => M.response (d p) (x p i) := h.1.2.2.2.2.2.1.comp (hd.prodMk h1)
  exact h2.mul h3

theorem m_rest (i : Fin T) {d : X → D} {z : X → Fin T → G} {u : X → Fin T → U} (hd : Measurable d) (hz : Measurable z)
    (hu : Measurable u) : Measurable fun p => z p i - M.shift (d p) (u p i) :=
  ((measurable_pi_apply i).comp hz).sub (m_shift h hd ((measurable_pi_apply i).comp hu))

theorem m_back {d : X → D} {z : X → Fin T → G} {u : X → Fin T → U} (hd : Measurable d) (hz : Measurable z)
    (hu : Measurable u) : Measurable fun p => back M (d p) (z p) (u p) :=
  measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp hu).prodMk (m_rest h i hd hz hu)

theorem m_dens (s : Finset (Fin T)) {d : X → D} {z : X → Fin T → G} {u : X → Fin T → U} (hd : Measurable d)
    (hz : Measurable z) (hu : Measurable u) :
    Measurable fun p => ∏ i ∈ s, M.piece i (d p) (z p i - M.shift (d p) (u p i)) :=
  Finset.measurable_prod _ fun i _ => m_piece h i hd (m_rest h i hd hz hu)

theorem m_joint {d : X → D} {z : X → Fin T → G} {u : X → Fin T → U} (hd : Measurable d) (hz : Measurable z)
    (hu : Measurable u) : Measurable fun p => joint M (d p) (z p) (u p) :=
  (m_dens h _ hd hz hu).mul (m_both h hd (m_back h hd hz hu))

theorem m_lifted (d : D) (j : Fin T) {S : D × (Fin T → U × G) × G → ℝ≥0} (hS : Measurable S) (a : U × G)
    {z : X → Fin T → G} {u : X → Fin T → U} (hz : Measurable z) (hu : Measurable u) :
    Measurable fun p => lifted M d j S a (z p) (u p) := by
  have h1 : Measurable fun p => update (back M d (z p) (u p)) j a :=
    measurable_update_left.comp (m_back h measurable_const hz hu)
  have h2 : Measurable fun p => S (d, update (back M d (z p) (u p)) j a, z p j) :=
    hS.comp (measurable_const.prodMk (h1.prodMk ((measurable_pi_apply j).comp hz)))
  exact (m_dens h _ measurable_const hz hu).coe_nnreal_real.mul h2.coe_nnreal_real

theorem m_err (j : Fin T) {S : D × (Fin T → U × G) × G → ℝ≥0} (hS : Measurable S) {d : X → D} {x x' : X → Fin T → U × G}
    {u : X → U} {z : X → G} (hd : Measurable d) (hx : Measurable x) (hx' : Measurable x') (hu : Measurable u)
    (hz : Measurable z) : Measurable fun p => ENNReal.ofReal (hell
      (M.density j (d p) (fun s => M.both (d p) (update (x p) j s)) (u p) (z p)) (S (d p, x' p, z p))) := by
  have h0 : Measurable fun p => z p - M.shift (d p) (u p) := hz.sub (m_shift h hd hu)
  have h1 : Measurable fun p => update (x p) j (u p, z p - M.shift (d p) (u p)) :=
    measurable_update'.comp (hx.prodMk (hu.prodMk h0))
  have h2 : Measurable fun p => S (d p, x' p, z p) := hS.comp (hd.prodMk (hx'.prodMk hz))
  exact measurable_hell ((m_piece h j hd h0).coe_nnreal_real.mul (m_both h hd h1).coe_nnreal_real) h2.coe_nnreal_real

theorem m_errAt (j : Fin T) {S : D × (Fin T → U × G) × G → ℝ≥0} (hS : Measurable S) {d : X → D} {x : X → Fin T → U × G}
    (hd : Measurable d) (hx : Measurable x) : Measurable fun p => errAt M j S (d p) (x p) := by
  have := h.1.1.1
  have := h.1.2.2.1 j
  have h1 := m_err (X := (X × U) × G) h j hS (hd.comp measurable_fst.fst) (hx.comp measurable_fst.fst)
    (hx.comp measurable_fst.fst) measurable_fst.snd measurable_snd
  exact (h1.lintegral_prod_right' (ν := M.vol)).lintegral_prod_right' (ν := M.key j)

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem prob_piece (j : Fin T) (d : D) : IsProbabilityMeasure (M.pieceDist j d) :=
  ⟨by rw [Parties.pieceDist, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, (h.1.2.2.2.1 j).2 d]⟩

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem prob_state (j : Fin T) (d : D) : IsProbabilityMeasure (M.stateDist j d) := by
  have := h.1.2.2.1 j
  have := prob_piece h j d
  unfold Parties.stateDist; infer_instance

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem play_honest (d : D) : M.playDist (fun _ _ => Set.univ) d = Measure.pi fun i => M.stateDist i d := by
  have := fun i => prob_state h i d
  simp [Test.playDist]

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem both_le (d : D) (x : Fin T → U × G) : M.both d x ≤ M.cap d (∑ i, M.response d (x i)) :=
  (mul_le_of_le_one_left' (h.2.2 d x)).trans (h.1.2.2.2.2.2.2.2.1 d _)

/-- A mean over all honest states, as an integral over responses and key parts. -/
theorem states (d : D) {f : (Fin T → U × G) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂Measure.pi (fun i => M.stateDist i d) = ∫⁻ z, ∫⁻ u,
      (∏ i, M.piece i d (z i - M.shift d (u i)) : ℝ≥0) * f (back M d z u) ∂Measure.pi M.key ∂Measure.pi fun _ => M.vol := by
  have := h.1.1.1
  have := h.1.1.2
  have := h.1.2.2.1
  have : ∀ i, SigmaFinite (M.vol.withDensity fun y => M.piece i d y) := fun i => by
    have := prob_piece h i d
    exact inferInstanceAs (SigmaFinite (M.pieceDist i d))
  simp only [ENNReal.ofNNReal_finsetProd]
  exact lintegral_states M.vol M.key (g := fun i y => M.piece i d y)
    (fun i => (m_piece h i measurable_const measurable_id).coe_nnreal_ennreal)
    (m_shift h measurable_const measurable_id) hf

theorem lifted_error (d : D) (j : Fin T) {S : D × (Fin T → U × G) × G → ℝ≥0} (hS : Measurable S) (a : U × G) :
    ∫⁻ z, ∫⁻ u, ENNReal.ofReal (hell (joint M d z u) (lifted M d j S a z u)) ∂Measure.pi M.key ∂(Measure.pi fun _ => M.vol) =
      ∫⁻ x, errAt M j S d (update x j a) ∂Measure.pi fun i => M.stateDist i d := by
  have := h.1.1.1
  have := h.1.1.2
  have := h.1.2.2.1
  have := fun i => prob_piece h i d
  have := fun i => prob_state h i d
  let g : Fin T → G → ℝ≥0∞ := update (fun i y => M.piece i d y) j 1
  have hg : ∀ i, Measurable (g i) := fun i => by
    by_cases hi : i = j
    · subst hi; simp only [g, update_self]; exact measurable_one
    · simp only [g, update_of_ne hi]; exact (m_piece h i measurable_const measurable_id).coe_nnreal_ennreal
  have hv : ∀ i, SigmaFinite (M.vol.withDensity (g i)) := fun i => by
    by_cases hi : i = j
    · subst hi; simp only [g, update_self, withDensity_one]; infer_instance
    · simp only [g, update_of_ne hi]; exact inferInstanceAs (SigmaFinite (M.pieceDist i d))
  have e : (fun i => (M.key i).prod (M.vol.withDensity (g i))) =
      update (fun i => M.stateDist i d) j ((M.key j).prod M.vol) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp only [g, update_self, withDensity_one]
    · simp only [g, update_of_ne hi]; rfl
  have hs : ∀ i, SigmaFinite (update (fun i => M.stateDist i d) j ((M.key j).prod M.vol) i) := fun i => by
    rw [← e]; infer_instance
  let H : (Fin T → U × G) → ℝ≥0∞ := fun x => ENNReal.ofReal (hell
    (M.density j d (fun s => M.both d (update x j s)) (x j).1 (M.response d (x j))) (S (d, update x j a, M.response d (x j))))
  have hj : Measurable fun x : Fin T → U × G => x j := measurable_pi_apply j
  have hH : Measurable H := m_err h j hS measurable_const measurable_id measurable_update_left hj.fst
    (hj.snd.add (m_shift h measurable_const hj.fst))
  have e1 := lintegral_states M.vol M.key hg (m_shift h (d := fun _ => d) measurable_const measurable_id) hH
  rw [e, lintegral_update _ j _ hH] at e1
  have hU : Measurable fun p : (U × G) × (Fin T → U × G) => H (update p.2 j p.1) :=
    hH.comp (measurable_update'.comp (measurable_snd.prodMk measurable_fst))
  have hI : Measurable fun s => ∫⁻ x, H (update x j s) ∂Measure.pi fun i => M.stateDist i d := hU.lintegral_prod_right'
  have hE := m_err (X := ((Fin T → U × G) × U) × G) h j hS (d := fun _ => d) measurable_const measurable_fst.fst
    (measurable_update_left (a := j) (x := a) |>.comp measurable_fst.fst) measurable_fst.snd measurable_snd
  have hE' := m_err (X := (U × G) × (Fin T → U × G)) h j hS (d := fun _ => d) measurable_const measurable_snd
    (measurable_update_left (a := j) (x := a) |>.comp measurable_snd) measurable_fst.fst measurable_fst.snd
  refine Eq.trans (lintegral_congr fun z => lintegral_congr fun u => ?_) (e1.symm.trans ?_)
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have e2 : ∏ i ∈ Finset.univ.erase j, g i (z i - M.shift d (u i)) =
        ENNReal.ofReal (∏ i ∈ Finset.univ.erase j, M.piece i d (z i - M.shift d (u i)) : ℝ≥0) := by
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofNNReal_finsetProd]
      exact Finset.prod_congr rfl fun i hi => by simp only [g, update_of_ne (Finset.ne_of_mem_erase hi)]
    have e3 : update (back M d z u) j (u j, z j - M.shift d (u j)) = back M d z u := update_eq_self j _
    simp only [id, e2, g, update_self, Pi.one_apply, one_mul, H, Parties.response, Parties.density, sub_add_cancel]
    rw [← ENNReal.ofReal_mul (NNReal.coe_nonneg _), ← Checked.hell_mul (NNReal.coe_nonneg _), joint, lifted,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 2
    change _ = _ * (_ * (M.both d (update (back M d z u) j (u j, z j - M.shift d (u j))) : ℝ))
    rw [e3]; push_cast; ring
  · simp only [errAt, update_idem]
    rw [lintegral_prod _ hI.aemeasurable, swap_three _ (M.key j) M.vol (h := fun x u z => ENNReal.ofReal (hell
      (M.density j d (fun s => M.both d (update x j s)) u z) (S (d, update x j a, z)))) hE,
      ← lintegral_lintegral_swap (f := fun u z => ∫⁻ x, ENNReal.ofReal (hell
        (M.density j d (fun s => M.both d (update x j s)) u z) (S (d, update x j a, z)))
          ∂Measure.pi fun i => M.stateDist i d) hE'.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr fun u => ?_
    simp only [H, update_idem, update_self, Parties.response]
    exact lintegral_add_right_eq_self (μ := M.vol) (fun z => ∫⁻ x, ENNReal.ofReal (hell
      (M.density j d (fun s => M.both d (update x j s)) u z) (S (d, update x j a, z)))
        ∂Measure.pi fun i => M.stateDist i d) (M.shift d u)

/-- Some value of the simulation's coins does no worse than the mean. -/
theorem exists_lifted (d : D) (j : Fin T) {S : D × (Fin T → U × G) × G → ℝ≥0} (hS : Measurable S) :
    ∃ a, ∫⁻ z, ∫⁻ u, ENNReal.ofReal (hell (joint M d z u) (lifted M d j S a z u)) ∂Measure.pi M.key
      ∂(Measure.pi fun _ => M.vol) ≤ ∫⁻ x, errAt M j S d x ∂Measure.pi fun i => M.stateDist i d := by
  have := fun i => prob_state h i d
  have hE : Measurable (errAt M j S d) := m_errAt h j hS measurable_const measurable_id
  have e := Gauss.lintegral_update (fun i => M.stateDist i d) j (M.stateDist j d) hE
  rw [update_eq_self] at e
  obtain ⟨a, ha⟩ := exists_le_lintegral (μ := M.stateDist j d)
    ((hE.comp measurable_update').lintegral_prod_left' (μ := Measure.pi fun i => M.stateDist i d)).aemeasurable
  exact ⟨a, by rw [e, lifted_error h d j hS a]; exact ha⟩

theorem m_mean {f : D → (Fin T → U × G) → ℝ≥0∞} (hf : Measurable (uncurry f)) :
    Measurable fun d => ∫⁻ x, f d x ∂Measure.pi fun i => M.stateDist i d := by
  have := h.1.1.1
  have := h.1.2.2.1
  have e : ∀ d, ∫⁻ x, f d x ∂Measure.pi (fun i => M.stateDist i d) = _ := fun d =>
    states h d (hf.comp measurable_prodMk_left)
  simp only [e]
  have h1 := m_dens (X := (D × (Fin T → G)) × (Fin T → U)) h Finset.univ measurable_fst.fst measurable_fst.snd measurable_snd
  have h2 := m_back (X := (D × (Fin T → G)) × (Fin T → U)) h measurable_fst.fst measurable_fst.snd measurable_snd
  have h3 : Measurable fun p : (D × (Fin T → G)) × (Fin T → U) => f p.1.1 (back M p.1.1 p.1.2 p.2) :=
    hf.comp (measurable_fst.fst.prodMk h2)
  exact ((h1.coe_nnreal_ennreal.mul h3).lintegral_prod_right' (ν := Measure.pi M.key)).lintegral_prod_right'
    (ν := Measure.pi fun _ => M.vol)

theorem at_data (h1 : WeightedMean) (h2 : Reached) {S : Fin T → D × (Fin T → U × G) × G → ℝ≥0}
    (hS : ∀ j, Measurable (S j)) {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx0 : 0 < x ∨ T = 0) (hx : 0 ≤ x) (hx1 : x < 1)
    (d : D) : ∫⁻ s, M.both d s ∂Measure.pi (fun i => M.stateDist i d) ≤
      ENNReal.ofReal (1 / (1 - x)) * ∫⁻ z, M.lowJoint δ d z * M.cap d (∑ j, z j) ∂(Measure.pi fun _ => M.vol) +
      ENNReal.ofReal ((1 + 1 / √δ) ^ 2 / x) * ∑ j, ∫⁻ s, errAt M j (S j) d s ∂Measure.pi fun i => M.stateDist i d := by
  have := h.1.1.1
  have := h.1.2.2.1
  choose a ha using fun j => exists_lifted h d j (hS j)
  obtain ⟨⟨w, q, -, hw⟩, -⟩ := h2 (Fin T → G) (Fin T → U) (Measure.pi M.key)
    (fun z u => ∏ j, M.piece j d (z j - M.shift d (u j))) δ
    (m_dens h _ measurable_const measurable_fst measurable_snd) hδ hδ1
  have hm : ∀ j, Measurable fun z => ∫⁻ u, ENNReal.ofReal (hell (joint M d z u) (lifted M d j (S j) (a j) z u))
      ∂Measure.pi M.key := fun j =>
    (measurable_hell (m_joint h (d := fun _ => d) measurable_const measurable_fst measurable_snd).coe_nnreal_real
      (m_lifted h d j (hS j) (a j) measurable_fst measurable_snd)).lintegral_prod_right'
  rw [states h d (f := fun s => M.both d s) (m_both h measurable_const measurable_id).coe_nnreal_ennreal]
  have step : ∀ z, ∫⁻ u, (∏ i, M.piece i d (z i - M.shift d (u i)) : ℝ≥0) * (M.both d (back M d z u) : ℝ≥0∞)
      ∂Measure.pi M.key ≤ ENNReal.ofReal (1 / (1 - x)) * (M.lowJoint δ d z * M.cap d (∑ j, z j)) +
      ENNReal.ofReal ((1 + 1 / √δ) ^ 2 / x) *
        ∑ j, ∫⁻ u, ENNReal.ofReal (hell (joint M d z u) (lifted M d j (S j) (a j) z u)) ∂Measure.pi M.key := fun z => by
    refine (point h1 M.key (F := joint M d z) (g := fun j => lifted M d j (S j) (a j) z)
      (m_joint h (d := fun _ => d) (z := fun _ => z) measurable_const measurable_const measurable_id)
      (fun j => m_lifted h d j (hS j) (a j) (z := fun _ => z) measurable_const measurable_id)
      (fun j u b => lifted_update d j _ _ z u b) hδ (hw z).1 hx0 hx hx1).trans' (le_of_eq ?_) |>.trans
      (add_le_add_left (mul_le_mul_right ?_ _) _)
    · simp only [joint, ENNReal.coe_mul]
    · rw [Parties.lowJoint, (hw z).2.1, ← lintegral_mul_const' _ _ ENNReal.coe_ne_top]
      refine lintegral_mono fun u => ?_
      have hb := both_le h d (back M d z u)
      simp only [back, Parties.response, sub_add_cancel] at hb
      rw [joint, ENNReal.coe_mul, mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right (ENNReal.coe_le_coe.2 hb) _) _
  refine (lintegral_mono step).trans ?_
  rw [lintegral_add_right _ ((Finset.measurable_sum _ fun j _ => hm j).const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun j _ => hm j]
  exact add_le_add_right (mul_le_mul_right (Finset.sum_le_sum fun j _ => ha j) _) _

end

end Joint

open MeasureTheory Real Joint
open scoped ENNReal

/-- The bound for checked inputs, from the two facts on weights. -/
theorem checked_of (h1 : WeightedMean) (h2 : Reached) : CheckedInputs := by
  intro T D U G _ _ _ _ _ _ M ε δ h hε hk hδ hδ1 hx1
  set x := gain (T * ε) δ with hxd
  have hx : 0 ≤ x := mul_nonneg (sqrt_nonneg _) (by positivity)
  have hx0 : 0 < x ∨ T = 0 := by
    rcases Nat.eq_zero_or_pos T with hT | hT
    · exact Or.inr hT
    · exact Or.inl (mul_pos (sqrt_pos.2 (by positivity)) (by positivity))
  have hl : (1 + 1 / √δ) ^ 2 / x * (T * ε) = x := by
    have e : (1 + 1 / √δ) ^ 2 * (T * ε) = x ^ 2 := by rw [hxd, gain, mul_pow, sq_sqrt (by positivity)]; ring
    rw [div_mul_eq_mul_div, e]
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · field_simp
  choose S hS herr using hk
  have := h.1.2.1
  have hm : ∀ j, Measurable fun d => ∫⁻ s, errAt M j (S j) d s ∂Measure.pi fun i => M.stateDist i d := fun j =>
    m_mean h (m_errAt h j (hS j) measurable_fst measurable_snd)
  have hp : M.passHonest = ∫⁻ d, ∫⁻ s, M.both d s ∂Measure.pi (fun i => M.stateDist i d) ∂M.data := by
    simp only [Test.passHonest, Test.pass, play_honest h]
  have hp1 : M.passHonest ≤ 1 := by
    rw [hp]
    refine (lintegral_mono (g := fun _ => 1) fun d => ?_).trans (by simp)
    have := fun i => prob_state h i d
    refine (lintegral_mono (g := fun _ => 1) fun s => ?_).trans (by simp)
    exact ENNReal.coe_le_one_iff.2 ((both_le h d s).trans (h.1.2.2.2.2.2.2.2.2 d _))
  have he : ∀ j, ∫⁻ d, ∫⁻ s, errAt M j (S j) d s ∂Measure.pi (fun i => M.stateDist i d) ∂M.data ≤
      ENNReal.ofReal ε * M.passHonest := fun j => by
    have := herr j
    simp only [Test.simError, play_honest h] at this
    exact this
  have total : M.passHonest ≤ ENNReal.ofReal (1 / (1 - x)) * M.kept (M.lowJoint δ) + ENNReal.ofReal x * M.passHonest := by
    refine hp.le.trans ((lintegral_mono (at_data h h1 h2 hS hδ hδ1 hx0 hx hx1)).trans ?_)
    rw [lintegral_add_right _ ((Finset.measurable_sum _ fun j _ => hm j).const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun j _ => hm j]
    refine add_le_add_right ((mul_le_mul_right (Finset.sum_le_sum fun j _ => he j) _).trans (le_of_eq ?_)) _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ (T : ℝ≥0∞),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T), ← ENNReal.ofReal_mul (by positivity), hl]
  have hx2 : 0 < 1 - x := sub_pos.2 hx1
  have fin : ENNReal.ofReal x * M.passHonest ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hp1)
  have split : M.passHonest = ENNReal.ofReal (1 - x) * M.passHonest + ENNReal.ofReal x * M.passHonest := by
    rw [← add_mul, ← ENNReal.ofReal_add hx2.le hx, sub_add_cancel, ENNReal.ofReal_one, one_mul]
  have main : ENNReal.ofReal (1 - x) * M.passHonest ≤ ENNReal.ofReal (1 / (1 - x)) * M.kept (M.lowJoint δ) :=
    (ENNReal.add_le_add_iff_right fin).1 (split.symm.le.trans total)
  rw [sq, ENNReal.ofReal_mul hx2.le, mul_assoc]
  refine (mul_le_mul_right main _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hx2.le, mul_one_div_cancel hx2.ne', ENNReal.ofReal_one, one_mul]

end LowerBounds.Reject.AnyLaw
