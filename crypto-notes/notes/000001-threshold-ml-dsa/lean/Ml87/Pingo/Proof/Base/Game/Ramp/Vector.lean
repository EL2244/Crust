import Ml87.Pingo.Proof.Base.Game.Ramp.Hidden
-- A copy of `Pingo.Game.Ramp.Vector`, cut to what is used here.
/-! The hidden sum on all coefficients at once. -/
noncomputable section
namespace Pingo.Game.Ramp
open Classical Finset Common Common.Gauss Common.Subgaussian Pingo.Ramp JointTest
open scoped ENNReal
variable {ι κ α β : Type} [Fintype ι] [Fintype κ]

theorem indep_eq (p : ι → PMF α) : indep p = pi p := PMF.ext (indep_apply p)
theorem mean_indep_bind (P : ι → PMF α) (f : ι → α → PMF β) (g : (ι → β) → ℝ≥0∞) :
    mean (indep fun c => (P c).bind (f c)) g = mean (indep P) fun x => mean (indep fun c => f c (x c)) g := by
  simp only [indep_eq, pi_bind, mean_bind]
theorem mean_indep_map (P : ι → PMF α) (f : ι → α → β) (g : (ι → β) → ℝ≥0∞) :
    mean (indep fun c => (P c).map (f c)) g = mean (indep P) fun x => g fun c => f c (x c) := by
  simp only [indep_eq, pi_map, mean_map]
theorem mean_indep_swap (p : ι → κ → PMF α) (g : (ι → κ → α) → ℝ≥0∞) :
    mean (indep fun c => indep (p c)) g = mean (indep fun i => indep fun c => p c i) fun s => g fun c i => s i c := by
  simp only [mean, indep_apply]
  rw [← (Equiv.piComm fun _ _ => α).tsum_eq]
  exact tsum_congr fun s => congrArg₂ _ prod_comm rfl
theorem mean_indep_split (p : ι → PMF α) (P : ι → Prop) [DecidablePred P] (g : (ι → α) → ℝ≥0∞) : mean (indep p) g =
    mean (indep fun i : {i // ¬ P i} => p i) fun b => mean (indep fun i : {i // P i} => p i) fun a =>
      g fun i => if h : P i then a ⟨i, h⟩ else b ⟨i, h⟩ := by
  rw [mean_comm]
  simp only [mean, indep_apply, ← ENNReal.tsum_mul_left]
  rw [← (Equiv.piEquivPiSubtypeProd P fun _ => α).symm.tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun a => tsum_congr fun b => ?_
  rw [← mul_assoc, ← Fintype.prod_subtype_mul_prod_subtype P]
  refine congrArg₂ _ (congrArg₂ _ (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun i _ => ?_)) rfl <;>
    simp [Equiv.piEquivPiSubtypeProd, i.2]
theorem ratio_indep {p p' : ι → PMF α} {k : ℝ≥0∞} (h : ∀ i, RatioLe k (p i) (p' i)) :
    RatioLe (k ^ Fintype.card ι) (indep p) (indep p') := fun x => by
  rw [indep_apply, indep_apply, ← card_univ, ← prod_const, ← prod_mul_distrib]
  exact prod_le_prod' fun i _ => h i _

/-- The places of the coefficients of a pair. -/
abbrev Spot := Fin (7 * 256) ⊕ Fin (8 * 256)
theorem mean_spots (p : Spot → PMF ℤ) (g : (Spot → ℤ) → ℝ≥0∞) :
    mean (indep p) g = mean (indep₂ (fun i => p (.inl i)) fun i => p (.inr i)) fun x => g (Sum.elim x.1 x.2) := by
  simp only [mean, indep_apply, indep₂_apply]
  rw [← (Equiv.sumArrowEquivProdArrow _ _ ℤ).symm.tsum_eq]
  exact tsum_congr fun x => congrArg₂ _ (Fintype.prod_sum_type _) rfl
theorem mean_rows (a b : ℝ) (g : (Spot → ι → ℤ) → ℝ≥0∞) :
    mean (indep fun c : Spot => indep fun _ : ι => gauss (c.elim (fun _ => a) fun _ => b)) g =
      mean (indep fun _ : ι => gauss₂ a b) fun s => g fun c i => Sum.elim (s i).1 (s i).2 c := by
  have e : (indep fun c : Spot => gauss (c.elim (fun _ => a) fun _ => b)) =
      (gauss₂ a b).map fun x => Sum.elim x.1 x.2 := ext_mean fun g => by rw [mean_spots, mean_map]; rfl
  rw [mean_indep_swap]
  simp only [e, mean_indep_map]

/-- Pieces and noises that are pairs: the bare estimates with the sum of the pieces, against a fresh Gaussian pair. -/
theorem vector [Nonempty ι] {holds : κ → ι → Prop} [inst : ∀ G V, Decidable (holds G V)] {c r : ℕ} {v w : ℝ × ℝ} (hc : ∀ V, #{G | holds G V} = c)
    (hr : ∀ G, #{V | holds G V} = r) (v1 : 0 < v.1) (v2 : 0 < v.2) (w1 : 0 < w.1) (w2 : 0 < w.2)
    (l1 : 1 / v.1 + c / w.1 ≤ 1 / 32) (l2 : 1 / v.2 + c / w.2 ≤ 1 / 32) (Ψ : (κ → Pair) → Pair → ℝ≥0∞) :
    let H := Fintype.card ι; let M := Fintype.card κ; let k := ENNReal.ofReal (Real.exp (3 * H * delta 4)) ^ 3840
    let run (F : (κ → Pair) → Pair → ℝ≥0∞) := mean (indep fun _ : ι => gauss₂ √v.1 √v.2) fun p =>
      mean (indep fun _ : κ => gauss₂ √w.1 √w.2) fun n => F (fun G => ∑ V with holds G V, p V + n G) (∑ V, p V)
    let fresh := run fun y _ => mean (around (√(spread H M c v.1 w.1), √(spread H M c v.2 w.2))
      (gain H M c v.1 w.1 • (real (∑ G, y G)).1, gain H M c v.2 w.2 • (real (∑ G, y G)).2)) (Ψ y)
    run Ψ ≤ k * fresh ∧ fresh ≤ k * run Ψ := by
  obtain rfl : inst = fun G V => propDecidable _ := Subsingleton.elim _ _
  intro H M k run fresh
  let at' (x : ℝ × ℝ) (s : Spot) : ℝ := s.elim (fun _ => x.1) fun _ => x.2
  let joint (s : Spot) : PMF ((κ → ℤ) × ℤ) := (indep fun _ : ι => gauss √(at' v s)).bind fun p =>
    (indep fun G => (gauss √(at' w s)).map (∑ V with holds G V, p V + ·)).map (·, ∑ V, p V)
  let model (s : Spot) : PMF ((κ → ℤ) × ℤ) := (joint s).bind fun x =>
    (gauss √(spread H M c (at' v s) (at' w s)) (gain H M c (at' v s) (at' w s) * (∑ G, x.1 G : ℤ))).map (x.1, ·)
  have one (s : Spot) : RatioLe (.ofReal (Real.exp (3 * H * delta 4))) (joint s) (model s) ∧
      RatioLe (.ofReal (Real.exp (3 * H * delta 4))) (model s) (joint s) := by
    have p1 : 0 < at' v s := by cases s; exacts [v1, v2]
    have p2 : 0 < at' w s := by cases s; exacts [w1, w2]
    have l : 1 / at' v s + c / at' w s ≤ 1 / 32 := by cases s; exacts [l1, l2]
    have d : delta √((1 / at' v s + c / at' w s)⁻¹ / 2) ≤ delta 4 := delta_antitone four_pos <| Real.le_sqrt_of_sq_le <| by
      have := inv_anti₀ (by positivity) l
      norm_num at this ⊢; linarith
    have d3 : delta 4 ≤ 1 / 10 := (delta_antitone three_pos (by norm_num)).trans <| delta_three_le.trans <|
      (Real.rpow_le_rpow_of_exponent_le one_le_two (show (-255.2 : ℝ) ≤ (-4 : ℤ) by norm_num)).trans (by
        rw [Real.rpow_intCast]; norm_num)
    obtain ⟨h1, h2⟩ := hiddenSum ι κ holds c r _ _ hc hr p1 p2 (d.trans d3)
    exact ⟨h1.mono (by gcongr), h2.mono (by gcongr)⟩
  have sq (x : ℝ × ℝ) (s : Spot) : √(at' x s) = s.elim (fun _ => √x.1) fun _ => √x.2 := by cases s <;> rfl
  let back (x : Spot → (κ → ℤ) × ℤ) : (κ → Pair) × Pair := (fun G => (fun i => (x (.inl i)).1 G, fun i => (x (.inr i)).1 G),
    fun i => (x (.inl i)).2, fun i => (x (.inr i)).2)
  have e (F : (κ → Pair) → Pair → ℝ≥0∞) : mean (indep joint) (fun x => F (back x).1 (back x).2) = run F := by
    simp only [joint, mean_indep_bind, mean_indep_map, sq]
    rw [mean_rows]
    refine congrArg _ (funext fun p => ?_)
    have (P : κ → PMF ℤ) (f : κ → ℤ → ℤ) : (indep fun G => (P G).map (f G)) = (indep P).map fun n G => f G (n G) := by
      simp only [indep_eq, pi_map]
    simp only [this, mean_indep_map]
    rw [mean_rows]
    refine congrArg _ (funext fun n => congrArg₂ _ (funext fun G => ?_) ?_) <;>
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [back, Prod.fst_sum, Prod.snd_sum]
  have e' : mean (indep model) (fun x => Ψ (back x).1 (back x).2) = fresh := by
    simp only [fresh, ← e, model, mean_indep_bind, mean_indep_map]
    refine congrArg _ (funext fun x => (mean_spots ..).trans ?_)
    refine congrArg₂ _ (congrArg₂ _ (funext fun i => ?_) (funext fun i => ?_)) rfl <;>
      simp [at', back, real, Prod.fst_sum, Prod.snd_sum]
  rw [← e, ← e']
  have card : Fintype.card Spot = 3840 := by simp
  exact ⟨(card ▸ ratio_indep fun s => (one s).1).mean_le _, (card ▸ ratio_indep fun s => (one s).2).mean_le _⟩
end Pingo.Game.Ramp
