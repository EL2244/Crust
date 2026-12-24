import LowerBounds.Squares.Proof.Divergence

/-!
# The last piece keeps its share

Let `N t` be a convolution semigroup on a group `G`. Draw a label `s`, a sum `z` from `N c` and a piece `w` from `N h`,
and reweight by a density `f (s, z + w)` that reads the label and the total alone. Then the divergence of the total
from `N (c + h)`, given the label, is at most `1 + c / h` times the divergence of the piece from `N h`, given the
label and `z`. The proof cuts `z` into pieces as well, adds their conditional divergences by the chain rule, and
shows that a piece leaks more when more is known (Han's inequality for relative entropy).
-/

noncomputable section

namespace LowerBounds.Squares

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-- The arithmetic: increments that grow with the starting point put a fair share on the last one. -/
lemma share_of_increments (D : ℝ≥0 → ℝ≥0∞) (I : ℝ≥0 → ℝ≥0 → ℝ≥0∞) {c h : ℝ≥0} (hh : 0 < h) (h0 : D 0 = 0)
    (hE : ∀ t k, t + k ≤ c + h → D (t + k) = D t + I t k)
    (hM : ∀ t t' k, t ≤ t' → t' + k ≤ c + h → I t k ≤ I t' k) :
    D (c + h) ≤ ENNReal.ofReal (1 + c / h) * I c h := by
  have mono : ∀ t t', t ≤ t' → t' ≤ c + h → D t ≤ D t' := fun t t' h1 h2 => by
    obtain ⟨k, rfl⟩ := exists_add_of_le h1
    rw [hE t k h2]; exact le_self_add
  have up : ∀ δ : ℝ≥0, δ ≤ h → ∀ j : ℕ, j * δ ≤ c → D ((j + 1 : ℕ) * δ) ≤ (j + 1 : ℕ) * I c δ := by
    intro δ hδ j
    induction j with
    | zero =>
      intro _
      have := hE 0 δ (by simpa using hδ.trans le_add_self)
      simp only [zero_add, h0] at this
      simpa [this] using hM 0 c δ zero_le (add_le_add le_rfl hδ)
    | succ j ih =>
      intro hj
      have hj' : (j : ℝ≥0) * δ ≤ c := le_trans (by gcongr; exact_mod_cast Nat.le_succ j) hj
      have e : ((j + 1 + 1 : ℕ) : ℝ≥0) * δ = (j + 1 : ℕ) * δ + δ := by push_cast; ring
      rw [e, hE _ _ (add_le_add hj hδ)]
      calc _ ≤ (j + 1 : ℕ) * I c δ + I c δ := add_le_add (ih hj') (hM _ _ _ hj (add_le_add le_rfl hδ))
        _ = _ := by push_cast; ring
  have upc : ∀ δ : ℝ≥0, 0 < δ → δ ≤ h → D c ≤ (⌊c / δ⌋₊ + 1 : ℕ) * I c δ := by
    intro δ hδ0 hδ
    have h1 : (⌊c / δ⌋₊ : ℝ≥0) * δ ≤ c := (le_div_iff₀ hδ0).mp (Nat.floor_le zero_le)
    have h2 : c ≤ ((⌊c / δ⌋₊ + 1 : ℕ) : ℝ≥0) * δ := by
      rw [← div_le_iff₀ hδ0]; push_cast; exact (Nat.lt_floor_add_one _).le
    refine (mono _ _ h2 ?_).trans (up δ hδ _ h1)
    push_cast; rw [add_mul, one_mul]; exact add_le_add h1 hδ
  have down : ∀ δ : ℝ≥0, ∀ i : ℕ, i * δ ≤ h → D c + i * I c δ ≤ D (c + i * δ) := by
    intro δ i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hi' : (i : ℝ≥0) * δ ≤ h := le_trans (by gcongr; exact_mod_cast Nat.le_succ i) hi
      have e : c + ((i + 1 : ℕ) : ℝ≥0) * δ = c + i * δ + δ := by push_cast; ring
      have e' : c + i * δ + δ ≤ c + h := by rw [← e]; gcongr
      rw [e, hE _ _ e']
      calc _ = D c + i * I c δ + I c δ := by push_cast; ring
        _ ≤ _ := add_le_add (ih hi') (hM _ _ _ le_self_add e')
  by_cases hI : I c h = ∞
  · rw [hI, ENNReal.mul_top]
    · exact le_top
    · have : (0 : ℝ) < 1 + c / h := by positivity
      simpa using this
  have hDc : D c ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hI) (upc h hh le_rfl)
  have hh' : (0 : ℝ) < h := hh
  have key : (D c).toReal ≤ c / h * (I c h).toReal := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨l, hl⟩ := exists_nat_gt ((I c h).toReal / ε)
    have hl0 : (0 : ℝ) < l := lt_of_le_of_lt (by positivity) hl
    have hl1 : (0 : ℝ≥0) < l := by exact_mod_cast hl0
    have hl2 : (1 : ℝ≥0) ≤ l := by exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hl0)
    set δ : ℝ≥0 := h / l with hδ
    have hlδ : (l : ℝ≥0) * δ = h := by rw [hδ]; field_simp
    have d1 := down δ l hlδ.le
    rw [hlδ, hE c h le_rfl, ENNReal.add_le_add_iff_left hDc] at d1
    have hIδ : I c δ ≠ ∞ := by
      intro ht
      rw [ht, ENNReal.mul_top (by exact_mod_cast hl0.ne')] at d1
      exact hI (top_le_iff.mp d1)
    have d2 : (l : ℝ) * (I c δ).toReal ≤ (I c h).toReal := by
      simpa using ENNReal.toReal_mono hI d1
    have u1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hIδ)
      (upc δ (div_pos hh hl1) (div_le_self zero_le hl2))
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at u1
    have u2 : ((⌊c / δ⌋₊ + 1 : ℕ) : ℝ) ≤ c / h * l + 1 := by
      have h1 : ((⌊c / δ⌋₊ : ℝ≥0) : ℝ) ≤ ((c / δ : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr (Nat.floor_le zero_le)
      have h2 : ((c / δ : ℝ≥0) : ℝ) = c / h * l := by rw [hδ]; push_cast; field_simp
      rw [h2, NNReal.coe_natCast] at h1
      push_cast; linarith
    have x0 : 0 ≤ (I c δ).toReal := ENNReal.toReal_nonneg
    have x1 : (I c δ).toReal ≤ ε := by
      rw [div_lt_iff₀ hε] at hl
      nlinarith
    have x2 : (0 : ℝ) ≤ c / h := by positivity
    nlinarith [mul_le_mul_of_nonneg_right u2 x0, mul_le_mul_of_nonneg_left d2 x2]
  rw [hE c h le_rfl, ← ENNReal.ofReal_toReal hDc, ← ENNReal.ofReal_toReal hI,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G]
  (N : ℝ≥0 → Measure G) [∀ t, IsProbabilityMeasure (N t)] (lam : Measure A) [IsFiniteMeasure lam]
  (f : A × G → ℝ≥0∞)

/-- The density `f` averaged over a further draw from `N r`. -/
def smooth (r : ℝ≥0) (p : A × G) : ℝ≥0∞ := ∫⁻ w, f (p.1, p.2 + w) ∂N r

/-- Adds the last piece to the running sum. -/
def absorb (q : (A × G) × G) : A × G := (q.1.1, q.1.2 + q.2)

/-- Label and running sum of size `t`, with `r` still to come. -/
def sumDist (t r : ℝ≥0) : Measure (A × G) := (lam.prod (N t)).withDensity (smooth N f r)

/-- Label, running sum of size `t` and next piece of size `k`, with `r` still to come. -/
def pieceDist (t k r : ℝ≥0) : Measure ((A × G) × G) :=
  ((lam.prod (N t)).prod (N k)).withDensity (smooth N f r ∘ absorb)

variable {N f}

lemma measurable_absorb : Measurable (absorb : (A × G) × G → A × G) := by unfold absorb; fun_prop

lemma measurable_smooth (hf : Measurable f) (r : ℝ≥0) : Measurable (smooth N f r) :=
  Measurable.lintegral_prod_right' (f := fun q : (A × G) × G => f (q.1.1, q.1.2 + q.2)) (by fun_prop)

variable (hN : ∀ s t, ((N s).prod (N t)).map (fun p => p.1 + p.2) = N (s + t)) (hf : Measurable f)
include hN

lemma map_absorb (t k : ℝ≥0) : ((lam.prod (N t)).prod (N k)).map absorb = lam.prod (N (t + k)) := by
  have : (absorb : (A × G) × G → A × G) = Prod.map id (fun p : G × G => p.1 + p.2) ∘ MeasurableEquiv.prodAssoc := by
    funext q; rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.prodAssoc_prod,
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop), hN, Measure.map_id]

include hf

lemma smooth_add (k r : ℝ≥0) (p : A × G) :
    ∫⁻ w, smooth N f r (p.1, p.2 + w) ∂N k = smooth N f (k + r) p := by
  unfold smooth
  rw [← hN, lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop)]
  simp only [add_assoc]

lemma fst_pieceDist (t k r : ℝ≥0) : (pieceDist N lam f t k r).fst = sumDist N lam f t (k + r) := by
  rw [pieceDist, fst_withDensity _ _ ((measurable_smooth hf r).comp measurable_absorb), sumDist]
  congr 1
  funext p
  exact smooth_add hN hf k r p

lemma map_pieceDist (t k r : ℝ≥0) : (pieceDist N lam f t k r).map absorb = sumDist N lam f (t + k) r := by
  rw [pieceDist, map_withDensity_comp _ measurable_absorb (measurable_smooth hf r), map_absorb lam hN, sumDist]

lemma sumDist_univ (t r : ℝ≥0) : sumDist N lam f t r Set.univ = sumDist N lam f 0 (t + r) Set.univ := by
  have h1 := fst_pieceDist lam hN hf 0 t r
  have h2 := map_pieceDist lam hN hf 0 t r
  rw [zero_add] at h2
  rw [← h1, ← h2, Measure.fst_univ, Measure.map_apply measurable_absorb MeasurableSet.univ, Set.preimage_univ]

lemma finite_sumDist {T : ℝ≥0} [IsFiniteMeasure (sumDist N lam f T 0)] {t r : ℝ≥0} (h : t + r = T) :
    IsFiniteMeasure (sumDist N lam f t r) := by
  constructor
  rw [sumDist_univ lam hN hf, h, ← add_zero T, ← sumDist_univ lam hN hf]
  exact measure_lt_top _ _

lemma finite_pieceDist {T : ℝ≥0} [IsFiniteMeasure (sumDist N lam f T 0)] {t k r : ℝ≥0} (h : t + k + r = T) :
    IsFiniteMeasure (pieceDist N lam f t k r) := by
  have := finite_sumDist lam hN hf h
  constructor
  rw [← Set.preimage_univ (f := absorb), ← Measure.map_apply measurable_absorb MeasurableSet.univ,
    map_pieceDist lam hN hf]
  exact measure_lt_top _ _

/-- A piece leaks more when the running sum is longer. -/
lemma piece_mono {T : ℝ≥0} [IsFiniteMeasure (sumDist N lam f T 0)] {t e k r : ℝ≥0} (h : t + e + k + r = T) :
    klDiv (pieceDist N lam f t k (e + r)) ((sumDist N lam f t (k + (e + r))).prod (N k)) ≤
      klDiv (pieceDist N lam f (t + e) k r) ((sumDist N lam f (t + e) (k + r)).prod (N k)) := by
  have hs := measurable_smooth (N := N) hf
  have ha := measurable_absorb (A := A) (G := G)
  set ρ := ((lam.prod (N t)).prod (N e)).prod (N k) with hρ
  have hg : Measurable (Prod.map absorb id : ((A × G) × G) × G → (A × G) × G) := ha.prodMap measurable_id
  have hd : Measurable (Prod.map Prod.fst id : ((A × G) × G) × G → (A × G) × G) := measurable_fst.prodMap measurable_id
  have hρg : ρ.map (Prod.map absorb id) = (lam.prod (N (t + e))).prod (N k) := by
    rw [hρ, ← Measure.map_prod_map _ _ ha measurable_id, map_absorb lam hN, Measure.map_id]
  have hA := map_withDensity_comp ρ hg ((hs r).comp ha)
  have hB := map_withDensity_comp ρ hg ((hs (k + r)).comp measurable_fst)
  have f1 := finite_pieceDist lam hN hf h
  have f2 := finite_sumDist lam hN hf (T := T) (t := t + e) (r := k + r) (by rw [← h]; ring)
  have f3 := finite_pieceDist lam hN hf (T := T) (t := t) (k := e) (r := k + r) (by rw [← h]; ring)
  have eB : (sumDist N lam f (t + e) (k + r)).prod (N k) =
      ((lam.prod (N (t + e))).prod (N k)).withDensity (smooth N f (k + r) ∘ Prod.fst) := by
    rw [sumDist, prod_withDensity_left (hs _)]; rfl
  have eB' : ρ.withDensity ((smooth N f (k + r) ∘ Prod.fst) ∘ Prod.map absorb id) =
      (pieceDist N lam f t e (k + r)).prod (N k) := by
    rw [pieceDist, prod_withDensity_left ((hs _).comp ha)]; rfl
  have f4 : IsFiniteMeasure (ρ.withDensity ((smooth N f r ∘ absorb) ∘ Prod.map absorb id)) := by
    constructor
    rw [← Set.preimage_univ (f := (Prod.map absorb id : ((A × G) × G) × G → (A × G) × G)),
      ← Measure.map_apply hg MeasurableSet.univ, hA, hρg]
    exact f1.measure_univ_lt_top
  have f5 : IsFiniteMeasure (ρ.withDensity ((smooth N f (k + r) ∘ Prod.fst) ∘ Prod.map absorb id)) :=
    eB' ▸ inferInstance
  have suff := klDiv_withDensity_comp ρ hg ((hs r).comp ha) ((hs (k + r)).comp measurable_fst)
  rw [hρg, ← eB] at suff
  have dA : (ρ.withDensity ((smooth N f r ∘ absorb) ∘ Prod.map absorb id)).map (Prod.map Prod.fst id) =
      pieceDist N lam f t k (e + r) := by
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    have m1 : Measurable ((smooth N f r ∘ absorb) ∘ (Prod.map absorb id : ((A × G) × G) × G → (A × G) × G)) :=
      ((hs r).comp ha).comp hg
    have m2 : Measurable fun a : ((A × G) × G) × G => φ (Prod.map Prod.fst id a) := hφ.comp hd
    rw [lintegral_map hφ hd, lintegral_withDensity_eq_lintegral_mul _ m1 m2, pieceDist,
      lintegral_withDensity_eq_lintegral_mul _ ((hs _).comp ha) hφ, hρ,
      lintegral_prod _ (m1.mul m2).aemeasurable,
      lintegral_prod _ (m1.mul m2).lintegral_prod_right'.aemeasurable,
      lintegral_prod _ (((hs _).comp ha).mul hφ).aemeasurable]
    refine lintegral_congr fun p => ?_
    have m3 : Measurable (Function.uncurry fun (x y : G) =>
        ((smooth N f r ∘ absorb) ∘ Prod.map absorb id * fun a : ((A × G) × G) × G => φ (Prod.map Prod.fst id a))
          ((p, x), y)) :=
      (m1.mul m2).comp (by fun_prop : Measurable fun q : G × G => ((p, q.1), q.2))
    rw [lintegral_lintegral_swap m3.aemeasurable]
    refine lintegral_congr fun w => ?_
    simp only [Pi.mul_apply, Function.comp_apply, Prod.map, id, absorb]
    have := hs r
    rw [lintegral_mul_const _ (by fun_prop), ← smooth_add hN hf e r (p.1, p.2 + w)]
    simp only [add_right_comm p.2 _ w]
  have dB : (ρ.withDensity ((smooth N f (k + r) ∘ Prod.fst) ∘ Prod.map absorb id)).map (Prod.map Prod.fst id) =
      (sumDist N lam f t (k + (e + r))).prod (N k) := by
    rw [eB', ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id, add_left_comm k e r,
      ← fst_pieceDist lam hN hf]
    rfl
  rw [← dA, ← dB]
  exact (klDiv_map_le _ _ hd).trans suff.le

variable [StandardBorelSpace G]

/-- The chain rule for one more piece. -/
lemma sum_step {T : ℝ≥0} [IsFiniteMeasure (sumDist N lam f T 0)] {t k r : ℝ≥0} (h : t + k + r = T)
    {b : A → ℝ≥0∞} (hb : Measurable b) [IsFiniteMeasure (lam.withDensity b)] :
    klDiv (sumDist N lam f (t + k) r) ((lam.withDensity b).prod (N (t + k))) =
      klDiv (sumDist N lam f t (k + r)) ((lam.withDensity b).prod (N t)) +
        klDiv (pieceDist N lam f t k r) ((sumDist N lam f t (k + r)).prod (N k)) := by
  have f1 := finite_pieceDist lam hN hf h
  have e1 : ((lam.withDensity b).prod (N t)).prod (N k) =
      ((lam.prod (N t)).prod (N k)).withDensity ((b ∘ Prod.fst) ∘ absorb) := by
    rw [prod_withDensity_left hb, prod_withDensity_left (by fun_prop)]; rfl
  have f2 : IsFiniteMeasure (((lam.prod (N t)).prod (N k)).withDensity ((b ∘ Prod.fst) ∘ absorb)) :=
    e1 ▸ inferInstance
  have f3 : IsFiniteMeasure (((lam.prod (N t)).prod (N k)).withDensity (smooth N f r ∘ absorb)) := f1
  have suff := klDiv_withDensity_comp ((lam.prod (N t)).prod (N k)) measurable_absorb (measurable_smooth (N := N) hf r)
    (hb.comp measurable_fst)
  rw [map_absorb lam hN, ← e1] at suff
  rw [← fst_pieceDist lam hN hf, ← klDiv_prod_chain, prod_withDensity_left hb]
  exact suff.symm

/-- **The last piece keeps its share.** -/
theorem last_piece (hN0 : N 0 = Measure.dirac 0) {c h : ℝ≥0} (hh : 0 < h)
    [IsFiniteMeasure (sumDist N lam f (c + h) 0)] (Ω : Measure (A × G)) [IsFiniteMeasure Ω] :
    klDiv (sumDist N lam f (c + h) 0) ((sumDist N lam f (c + h) 0).fst.prod (N (c + h))) ≤
      ENNReal.ofReal (1 + c / h) * klDiv (pieceDist N lam f c h 0) (Ω.prod (N h)) := by
  set T := c + h with hT
  set b : A → ℝ≥0∞ := fun s => smooth N f T (s, 0) with hb
  have hbm : Measurable b := (measurable_smooth hf T).comp (by fun_prop)
  have hfst : (sumDist N lam f T 0).fst = lam.withDensity b := by
    rw [sumDist, fst_withDensity _ _ (measurable_smooth hf 0)]
    congr 1
    funext s
    simpa using smooth_add hN hf T 0 (s, 0)
  have fb : IsFiniteMeasure (lam.withDensity b) := hfst ▸ inferInstance
  have f1 := finite_pieceDist lam hN hf (T := T) (t := c) (k := h) (r := 0) (by simp [hT])
  have main := share_of_increments
    (fun t => klDiv (sumDist N lam f t (T - t)) ((lam.withDensity b).prod (N t)))
    (fun t k => klDiv (pieceDist N lam f t k (T - (t + k))) ((sumDist N lam f t (k + (T - (t + k)))).prod (N k)))
    (c := c) hh ?_ ?_ ?_
  · simp only [← hT, tsub_self] at main
    rw [hfst]
    refine main.trans (mul_le_mul_right ?_ _)
    rw [klDiv_prod_chain _ Ω, fst_pieceDist lam hN hf]
    exact le_add_self
  · have : sumDist N lam f 0 (T - 0) = (lam.withDensity b).prod (N 0) := by
      rw [tsub_zero, sumDist, prod_withDensity_left hbm, hN0, Measure.prod_dirac,
        ← map_withDensity_comp _ (by fun_prop) (measurable_smooth hf T),
        ← map_withDensity_comp _ (by fun_prop) (by fun_prop)]
      rfl
    simp only [this]
    exact klDiv_self _
  · intro t k htk
    have e : T - t = k + (T - (t + k)) := by
      rw [tsub_eq_iff_eq_add_of_le (le_self_add.trans htk), add_right_comm, add_comm k t, add_tsub_cancel_of_le htk]
    simp only [e]
    exact sum_step lam hN hf (add_tsub_cancel_of_le htk) hbm
  · intro t t' k htt htk
    obtain ⟨e, rfl⟩ := exists_add_of_le htt
    have e1 : T - (t + k) = e + (T - (t + e + k)) := by
      rw [tsub_eq_iff_eq_add_of_le (le_trans (add_le_add le_self_add le_rfl) htk)]
      conv_lhs => rw [← add_tsub_cancel_of_le htk]
      ring
    simp only [e1]
    exact piece_mono lam hN hf (add_tsub_cancel_of_le htk)

end LowerBounds.Squares

end
