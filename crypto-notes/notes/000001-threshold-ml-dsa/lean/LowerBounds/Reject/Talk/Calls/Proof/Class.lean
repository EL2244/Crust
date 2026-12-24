import LowerBounds.Reject.Talk.Calls.Proof.Given
/-! # One class of views at fixed data -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ]

theorem lintegral_tsum_ite {V U Z : Type*} [Countable V] [MeasurableSpace U] [MeasurableSpace Z] (μ : Measure U)
    (ξ : Measure Z) [SFinite μ] (p : V → Prop) [DecidablePred p] {e : V → Z → U → ℝ≥0∞}
    (he : ∀ v, Measurable fun y : Z × U => e v y.1 y.2) :
    ∫⁻ z, ∫⁻ u, ∑' v, (if p v then e v z u else 0) ∂μ ∂ξ = ∑' v, if p v then ∫⁻ z, ∫⁻ u, e v z u ∂μ ∂ξ else 0 := by
  have h1 : ∀ v, Measurable fun y : Z × U => if p v then e v y.1 y.2 else 0 := fun v => by
    split_ifs; exacts [he v, measurable_const]
  have h2 : ∀ z, ∫⁻ u, ∑' v, (if p v then e v z u else 0) ∂μ = ∑' v, ∫⁻ u, (if p v then e v z u else 0) ∂μ :=
    fun z => lintegral_tsum fun v => ((h1 v).comp measurable_prodMk_left).aemeasurable
  simp_rw [h2]
  rw [lintegral_tsum fun v => (h1 v).lintegral_prod_right'.aemeasurable]
  refine tsum_congr fun v => ?_
  split_ifs <;> simp

/-- The bound when the chances are products over `I` at all holdings. -/
theorem Setting.class_at (S : Setting T R n J D Ω) (hS : S.Ok) (h : S.gauss.PiecesOk) {τ K κ η : ℝ} {w : Fin R → ℝ}
    (hτ : 0 < τ) (c : Matrix (Fin n) (Fin n) ℝ) (hc1 : n * τ ≤ ∑ a, ∑ b, c a b ^ 2)
    (hc2 : ∀ v : Fin n → ℝ, ∑ b, (∑ a, c a b * v a) ^ 2 ≤ τ ^ 2 * ∑ a, v a ^ 2) (hw : Weights n τ w)
    (hs : ∀ j r, 0 < w r → S.spread j r ≠ 0) (hK : 0 < K) (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hη : 0 < η) (I : Finset (Fin T))
    {V W : Type} [Countable V] [Countable W] [DecidableEq W] {q : W → (Fin T → Hold R n Ω) → ℝ≥0∞}
    (hq1 : ∀ x, ∑' a, q a x ≤ 1) {r : W → Fin T → Hold R n Ω → ℝ≥0∞} (hr : ∀ a i, Measurable (r a i))
    (hr1 : ∀ a i y, r a i y ≤ 1) (hq : ∀ a x, q a x = ∏ i ∈ I, r a i (x i))
    {t : Fin T → V → (Fin T → Hold R n Ω) → ℝ≥0∞} (ht : ∀ j v, Measurable (t j v)) (ht1 : ∀ j v x, t j v x ≤ 1)
    (proj : Fin T → V → W) (hqt : ∀ j ∈ I, ∀ a x, q a x = ∑' v, if proj j v = a then t j v x else 0)
    {G : Fin T → V → (Fin T → Hold R n Ω) × Vec R n → ℝ} (hG : ∀ j v, Measurable (G j v)) :
    ∑' a, ∫⁻ x, q a x ∂S.play ≤ ∏ j ∈ I, ENNReal.ofReal ((1 + η) * S.gauss.kept j τ K κ w) +
      ∑ j ∈ I, ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * ∑' v, ∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal
        (hell (S.density j c (S.given j (t j v) x) u z) (G j v (x, z))) ∂volume ∂S.gauss.keyDist j ∂S.play := by
  have hcoin := hS.2.1
  have hhold := prob_hold hS
  have hplay := prob_play hS
  choose ν hν1 hν2 using fun j => exists_measure S.gauss j c h hτ hc1 hc2 hw (hs j) hK hκ hκ2
  have hfin : ∀ i : I, IsFiniteMeasure (ν i) := fun i => ⟨(hν1 i).trans_lt ENNReal.ofReal_lt_top⟩
  set lam := ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2)
  let f : Fin T → V → (Fin T → Hold R n Ω) → Vec R n → Vec R n → ℝ := fun j v x u z =>
    S.density j c (S.given j (t j v) x) u z
  let E : Fin T → V → (Fin T → Hold R n Ω) → Vec R n → Vec R n → ℝ≥0∞ := fun j v x u z =>
    ENNReal.ofReal (hell (f j v x u z) (G j v (x, z)))
  have hE : ∀ j v, Measurable fun p : ((Fin T → Hold R n Ω) × Vec R n) × Vec R n => E j v p.1.1 p.1.2 p.2 :=
    fun j v => measurable_err hS j c (ht j v) (hG j v)
  have hEx : ∀ j v, Measurable fun y : Vec R n × Vec R n => ∫⁻ x, E j v x y.2 y.1 ∂S.play := fun j v =>
    measurable_mean_err hS j c (ht j v) (hG j v)
  have hEz : ∀ j v z, Measurable fun u => ∫⁻ x, E j v x u z ∂S.play := fun j v z => by
    simpa only [Function.comp_def] using (hEx j v).comp (measurable_prodMk_left (x := z))
  have hfx : ∀ j v u z, Measurable fun x => f j v x u z := fun j v => measurable_density_left hS j c (ht j v)
  have hGx : ∀ j v z, Measurable fun x => G j v (x, z) := fun j v z => (hG j v).comp measurable_prodMk_right
  let m : W → I → State R n → ℝ≥0∞ := fun a i s => ∫⁻ ω, r a i (s, ω) ∂S.coins i
  have hm : ∀ a i, Measurable (m a i) := fun a i => (hr a i).lintegral_prod_right'
  have hm1 : ∀ a i s, m a i s ≤ 1 := fun a i s => (lintegral_mono fun ω => hr1 a i _).trans (by simp)
  have key : ∀ a (j : I) z u, (1 * ∏ i ∈ univ.erase j, ∫⁻ s, m a i s ∂S.gauss.stateDist i) *
      (ENNReal.ofReal (S.gauss.pieceDensity j (z - S.gauss.mul c u)) * m a j (u, z - S.gauss.mul c u)) =
      ∑' v, if proj j v = a then ∫⁻ x, ENNReal.ofReal (f j v x u z) ∂S.play else 0 := fun a j z u =>
    sum_density hS j c (hr a) (hq a) (ht j) (ht1 j) (fun v => proj j v = a) (hqt j j.2 a) z u
  have main := sum_le (ι := I) (fun i => S.gauss.stateDist i) (fun i => ν i) (a := fun _ => 1) (m := m)
    (fun _ => le_rfl) hm hm1 (sum_states hS hq1 hr hq) (ENNReal.ofReal (1 + η))
    (fun a j => lam * ∑' v, if proj j v = a then ∫⁻ z, ∫⁻ u, ∫⁻ x, E j v x u z ∂S.play ∂S.gauss.keyDist j else 0)
    fun a j => by
      rw [← lintegral_tsum_ite (S.gauss.keyDist j) volume (fun v => proj j v = a)
        (e := fun v z u => ∫⁻ x, E j v x u z ∂S.play) (hEx j)]
      refine hν2 j hη (hm a j) _ (fun z => ∑' v, if proj j v = a then ∫⁻ x, ENNReal.ofReal (G j v (x, z)) ∂S.play else 0)
        (fun z => Measurable.tsum fun v => ?_) (fun z u => ?_) fun z u => ?_
      · split_ifs; exacts [hEz j v z, measurable_const]
      · rw [key]
        refine sqrt_tsum fun v => ?_
        split_ifs
        · exact Gauss.sqrt_mix _ (hfx j v u z) (hGx j v z)
        · exact le_self_add
      · rw [key]
        refine sqrt_tsum fun v => ?_
        split_ifs
        · simp only [E, Gauss.hell_comm (f _ _ _ _ _)]
          exact Gauss.sqrt_mix _ (hGx j v z) (hfx j v u z)
        · exact le_self_add
  have e1 : ∀ a, ∫⁻ x, q a x ∂S.play = 1 * ∏ i : I, ∫⁻ s, m a i s ∂S.gauss.stateDist i := fun a => by
    simp_rw [hq a]
    rw [play, lintegral_prod_on _ I (hr a), ← prod_coe_sort I, one_mul]
    exact prod_congr rfl fun i _ => lintegral_hold hS i (hr a i)
  simp_rw [e1]
  refine main.trans (add_le_add ?_ (le_of_eq ?_))
  · rw [← prod_coe_sort I]
    refine prod_le_prod' fun i _ => ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (hν1 i) _
  · rw [← sum_coe_sort I]
    refine sum_congr rfl fun j _ => ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    refine congrArg _ (tsum_congr fun v => ?_)
    rw [tsum_ite_eq' , ← Gauss.swap_three S.play (S.gauss.keyDist j) volume (h := E j v) (hE j v)]

/-- Views `w` have chances `q w x` given all holdings, which are products over `I` once the holdings outside `I` are fixed.
For `j ∈ I` each `w` is a projection of finer views `v` with chances `t j v x`, which a simulation `G j` produces. -/
theorem Setting.class_le (S : Setting T R n J D Ω) (hS : S.Ok) (h : S.gauss.PiecesOk) {τ K κ η : ℝ} {w : Fin R → ℝ}
    (hτ : 0 < τ) (c : Matrix (Fin n) (Fin n) ℝ) (hc1 : n * τ ≤ ∑ a, ∑ b, c a b ^ 2)
    (hc2 : ∀ v : Fin n → ℝ, ∑ b, (∑ a, c a b * v a) ^ 2 ≤ τ ^ 2 * ∑ a, v a ^ 2) (hw : Weights n τ w)
    (hs : ∀ j r, 0 < w r → S.spread j r ≠ 0) (hK : 0 < K) (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hη : 0 < η) (I : Finset (Fin T))
    {V W : Type} [Countable V] [Countable W] [DecidableEq W] {q : W → (Fin T → Hold R n Ω) → ℝ≥0∞}
    (hq : ∀ a, Measurable (q a)) (hq1 : ∀ x, ∑' a, q a x ≤ 1)
    (hfac : ∀ a x₀, ∃ r : Fin T → Hold R n Ω → ℝ≥0∞, (∀ i, Measurable (r i)) ∧ (∀ i y, r i y ≤ 1) ∧
      ∀ x, q a (I.piecewise x x₀) = ∏ i ∈ I, r i (x i))
    {t : Fin T → V → (Fin T → Hold R n Ω) → ℝ≥0∞} (ht : ∀ j v, Measurable (t j v)) (ht1 : ∀ j v x, t j v x ≤ 1)
    (proj : Fin T → V → W) (hqt : ∀ j ∈ I, ∀ a x, q a x = ∑' v, if proj j v = a then t j v x else 0)
    {G : Fin T → V → (Fin T → Hold R n Ω) × Vec R n → ℝ} (hG : ∀ j v, Measurable (G j v)) :
    ∑' a, ∫⁻ x, q a x ∂S.play ≤ ∏ j ∈ I, ENNReal.ofReal ((1 + η) * S.gauss.kept j τ K κ w) +
      ∑ j ∈ I, ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * ∑' v, ∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal
        (hell (S.density j c (fun s => ∫⁻ ω, t j v (update x j (s, ω)) ∂S.coins j) u z) (G j v (x, z)))
          ∂volume ∂S.gauss.keyDist j ∂S.play := by
  have hplay := prob_play hS
  have hhold := prob_hold hS
  set lam := ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2)
  let E : Fin T → V → (Fin T → Hold R n Ω) → ℝ≥0∞ := fun j v x => ∫⁻ u, ∫⁻ z, ENNReal.ofReal
    (hell (S.density j c (S.given j (t j v) x) u z) (G j v (x, z))) ∂volume ∂S.gauss.keyDist j
  have hE : ∀ j v, Measurable (E j v) := fun j v =>
    (measurable_err hS j c (ht j v) (hG j v)).lintegral_prod_right'.lintegral_prod_right'
  have hpw : ∀ y : Fin T → Hold R n Ω, Measurable fun x => I.piecewise x y := fun y =>
    (measurable_piecewise I).comp measurable_prodMk_right
  have hsec : ∀ {g : (Fin T → Hold R n Ω) → ℝ≥0∞}, Measurable g →
      Measurable fun y => ∫⁻ x, g (I.piecewise x y) ∂S.play := fun hg =>
    (hg.comp (measurable_piecewise I)).lintegral_prod_left'
  have hmix : ∀ {g : (Fin T → Hold R n Ω) → ℝ≥0∞}, Measurable g →
      ∫⁻ x, g x ∂S.play = ∫⁻ y, ∫⁻ x, g (I.piecewise x y) ∂S.play ∂S.play := fun hg => lintegral_piecewise _ I hg
  have hat : ∀ y, ∑' a, ∫⁻ x, q a (I.piecewise x y) ∂S.play ≤
      ∏ j ∈ I, ENNReal.ofReal ((1 + η) * S.gauss.kept j τ K κ w) +
        ∑ j ∈ I, lam * ∑' v, ∫⁻ x, E j v (I.piecewise x y) ∂S.play := fun y => by
    choose r hr hr1 hqr using fun a => hfac a y
    refine (S.class_at hS h hτ c hc1 hc2 hw hs hK hκ hκ2 hη I (q := fun a x => q a (I.piecewise x y))
      (fun x => hq1 _) hr hr1 hqr (t := fun j v x => t j v (I.piecewise x y)) (fun j v => (ht j v).comp (hpw y))
      (fun j v x => ht1 j v _) proj (fun j hj a x => hqt j hj a _)
      (G := fun j v p => G j v (I.piecewise p.1 y, p.2))
      fun j v => (hG j v).comp (((hpw y).comp measurable_fst).prodMk measurable_snd)).trans
      (add_le_add_right (le_of_eq (sum_congr rfl fun j hj => ?_)) _)
    have : ∀ v x, S.given j (fun x => t j v (I.piecewise x y)) x = S.given j (t j v) (I.piecewise x y) := fun v x => by
      funext s; simp only [given, update_piecewise_of_mem _ _ _ hj]
    simp only [this, E, lam]
  simp_rw [fun a => hmix (hq a)]
  rw [← lintegral_tsum fun a => (hsec (hq a)).aemeasurable]
  refine (lintegral_mono hat).trans (le_of_eq ?_)
  have hs2 : ∀ j, Measurable fun y => ∑' v, ∫⁻ x, E j v (I.piecewise x y) ∂S.play := fun j =>
    Measurable.tsum fun v => hsec (hE j v)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ fun j _ => (hs2 j).const_mul _]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  rw [lintegral_const_mul _ (hs2 j), lintegral_tsum fun v => (hsec (hE j v)).aemeasurable]
  exact congrArg _ (tsum_congr fun v => (hmix (hE j v)).symm)

end LowerBounds.Reject.Talk
