import Common.Tools.Given
import Nunatak.Engine.Proof.Tools.Given
/-! Uniform draws from the values that pass a test. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Function Classical
open scoped ENNReal
variable {W M D : Type} [Fintype W] [Nonempty W] {K K' : W → Prop}

theorem on_ne (h : ∃ w, K w) : (unif W).toOuterMeasure {w | K w} ≠ 0 :=
  event_ne_zero_iff.2 (h.imp fun w hw => ⟨hw, PMF.mem_support_uniformOfFintype w⟩)
theorem on_passes (h : ∃ w, K w) {w : W} (hw : w ∈ (given (unif W) K).support) : K w := given_passes (on_ne h) hw
theorem on_congr (h : ∀ w, K w ↔ K' w) : given (unif W) K = given (unif W) K' := by
  rw [show K = K' from funext fun w => propext (h w)]
theorem mem_on {w : W} (hw : K w) : w ∈ (given (unif W) K).support := by
  rw [PMF.mem_support_iff, given_apply (on_ne ⟨w, hw⟩), if_pos hw]
  exact mul_ne_zero (PMF.mem_support_uniformOfFintype w) (ENNReal.inv_ne_zero.2 (event_ne_top _ _))

/-- Drawing a value and showing `φ` of it is drawing the shown value first. -/
theorem mean_on_split (h : ∃ w, K w) (φ : W → M) (Ψ : M → W → ℝ≥0∞) :
    mean (given (unif W) K) (fun w => Ψ (φ w) w) =
      mean ((given (unif W) K).map φ) fun m => mean (given (unif W) fun w => K w ∧ φ w = m) (Ψ m) := by
  have := congrArg (mean · fun y : M × W => Ψ y.1 y.2) (Nunatak.Engine.Tools.givenSplit (unif W) K φ (on_ne h))
  simp only [mean_bind, mean_map] at this ⊢
  exact this.symm

theorem mean_on_equiv (e : W ≃ W) (he : ∀ w, K (e w) ↔ K w) (g : W → ℝ≥0∞) :
    mean (given (unif W) K) (fun w => g (e w)) = mean (given (unif W) K) g := by
  by_cases h : ∃ w, K w
  · refine (ENNReal.mul_right_inj (on_ne h) (event_ne_top _ _)).1 ?_
    rw [mul_mean_given, mul_mean_given, ← mean_unif_equiv e fun w => if K w then g w else 0]
    simp only [he]
  · have : (unif W).toOuterMeasure {w | K w} = 0 := by
      rw [show {w | K w} = ∅ from Set.eq_empty_of_forall_notMem fun w hw => h ⟨w, hw⟩]; simp
    rw [given_of_null this, mean_unif_equiv]

/-- If each shift `δ` comes from an involution that keeps the test, the shown value has the law of a shifted value. -/
theorem on_shift [Fintype D] [Nonempty D] (h : ∃ w, K w) (φ : W → M) (e : D → W → W) (inv : ∀ δ, Involutive (e δ))
    (keeps : ∀ δ w, K w → K (e δ w)) (μ : PMF M) (law : ∀ w, K w → (unif D).map (fun δ => φ (e δ w)) = μ) :
    (given (unif W) K).map φ = μ := ext_mean fun g => by
  have one : ∀ δ, mean (given (unif W) K) (fun w => g (φ (e δ w))) = mean (given (unif W) K) fun w => g (φ w) := fun δ =>
    mean_on_equiv (inv δ).toPerm (fun w => ⟨fun k => inv δ w ▸ keeps δ _ k, keeps δ w⟩) fun w => g (φ w)
  rw [mean_map, ← mean_const (unif D) (mean (given (unif W) K) fun w => g (φ w))]
  rw [mean_congr (unif D) fun δ _ => (one δ).symm, mean_comm, ← mean_const (given (unif W) K) (mean μ g)]
  exact mean_congr _ fun w hw => by rw [← law w (on_passes h hw), mean_map]

theorem on_const (h : ∃ w, K w) (φ : W → M) {m : M} (e : ∀ w, K w → φ w = m) : (given (unif W) K).map φ = .pure m :=
  ext_mean fun g => by
    rw [mean_map, mean_pure, ← mean_const (given (unif W) K) (g m)]
    exact mean_congr _ fun w hw => by rw [e w (on_passes h hw)]

end Pingo.Engine.Proof
