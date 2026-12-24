import Ogive.Proof.Terms.Fair
/-! # Terms: bounds under all fair weights, step by step -/
noncomputable section
namespace Ogive.Terms
open Classical Function Common Common.Hop
open scoped ENNReal
variable {𝒯 : Terms} {made : List 𝒯.H} {facts : List 𝒯.Fact} {m : Tab 𝒯.V → ℝ≥0∞} {c : ℝ≥0∞} {F : Tab 𝒯.V → ℝ≥0∞}

/-- Under each fair weight the mean of F is at most c. -/
def Below (made : List 𝒯.H) (facts : List 𝒯.Fact) (c : ℝ≥0∞) (F : Tab 𝒯.V → ℝ≥0∞) : Prop :=
  ∀ m, Fair made facts m → ∑' T, m T * F T ≤ c * ∑' T, m T
theorem Below.draw {β : Type} (p : PMF β) {F : β → Tab 𝒯.V → ℝ≥0∞} (b : ∀ y ∈ p.support, Below made facts c (F y)) :
    Below made facts c fun T => avg p fun y => F y T := fun m f => by
  calc ∑' T, m T * avg p (fun y => F y T) = ∑' y, p y * ∑' T, m T * F y T := by
        simp only [avg, ← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        simp only [mul_left_comm]
    _ ≤ ∑' y, p y * (c * ∑' T, m T) := ENNReal.tsum_le_tsum fun y => by
        by_cases z : p y = 0
        · simp only [z, zero_mul, le_refl]
        · exact mul_le_mul_right (b y z m f) _
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ## Facts that show -/
theorem Fair.restrict (f : Fair made facts m) (new : List 𝒯.Fact) (r : ∀ φ ∈ new, ∀ d ∈ φ.reads, d ∈ made) :
    Fair made (new ++ facts) fun T => m T * ind (∀ φ ∈ new, φ.Holds (fill T)) where
  finite := ne_top_of_le_ne_top f.finite (ENNReal.tsum_le_tsum fun T => mul_le_of_le_one_right' (ind_le_one _))
  dom T z := f.dom T (left_ne_zero_of_mul z)
  fits T z φ hφ := (List.mem_append.1 hφ).elim ((by_contra fun x => right_ne_zero_of_mul z (ind_neg x) : ∀ φ ∈ new, φ.Holds (fill T)) φ)
    (f.fits T (left_ne_zero_of_mul z) φ)
  even e k T := by
    rw [f.even e ⟨k.1, fun φ hφ => k.2 φ (List.mem_append_right _ hφ)⟩]
    by_cases z : m T = 0
    · simp only [z, zero_mul]
    · refine congrArg _ (ind_congr (forall₂_congr fun φ hφ => ?_))
      rw [← k.2 φ (List.mem_append_left _ hφ) (fill T)]
      exact Fact.holds_iff fun d hd => e.fill_lift ((f.dom T z d).2 (r φ hφ d hd))
/-- The facts N a show, and the rest of the run reads the values a through them alone. -/
theorem Below.reveal (N : 𝒯.Vals → List 𝒯.Fact) {F : 𝒯.Vals → Tab 𝒯.V → ℝ≥0∞} (holds : ∀ a, ∀ φ ∈ N a, φ.Holds a)
    (same : ∀ a a', (∀ φ ∈ N a, φ.Holds a') → N a' = N a ∧ F a' = F a) (r : ∀ a, ∀ φ ∈ N a, ∀ d ∈ φ.reads, d ∈ made)
    (b : ∀ a, Below made (N a ++ facts) c (F a)) : Below made facts c fun T => F (fill T) T := fun m f => by
  have split (G : Tab 𝒯.V → ℝ≥0∞) : ∑' T, G T = ∑' y, ∑' T, ind (N (fill T) = y) * G T := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun T => ?_
    rw [tsum_eq_single (N (fill T)) fun y h => by rw [ind_neg h.symm, zero_mul], ind_pos rfl, one_mul]
  rw [split, split m, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases x : ∃ a, N a = y
  · obtain ⟨a, rfl⟩ := x
    have e (T : Tab 𝒯.V) : ind (N (fill T) = N a) = ind (∀ φ ∈ N a, φ.Holds (fill T)) :=
      ind_congr ⟨fun h => h ▸ holds _, fun h => (same a _ h).1⟩
    simp only [e]
    refine le_trans (le_of_eq (tsum_congr fun T => ?_)) ((b a _ (f.restrict _ (r a))).trans_eq (congrArg _ (tsum_congr fun T => mul_comm ..)))
    by_cases h : ∀ φ ∈ N a, φ.Holds (fill T)
    · rw [(same a _ h).2, ind_pos h, one_mul, mul_one]
    · rw [ind_neg h, zero_mul, mul_zero, zero_mul]
  · simp only [fun T => ind_neg (p := N (fill T) = y) fun h => x ⟨_, h⟩, zero_mul, tsum_zero, zero_le]

/-! ## New values -/
/-- The image of a weight under a map to tables. -/
def push {ι : Type} (w : ι → ℝ≥0∞) (u : ι → Tab 𝒯.V) (T : Tab 𝒯.V) : ℝ≥0∞ := ∑' i, w i * ind (u i = T)
section
variable {ι : Type} {w : ι → ℝ≥0∞} {u : ι → Tab 𝒯.V}
theorem tsum_push (F : Tab 𝒯.V → ℝ≥0∞) : ∑' T, push w u T * F T = ∑' i, w i * F (u i) := by
  simp only [push, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun i => ?_
  rw [tsum_eq_single (u i) fun T h => by rw [ind_neg h.symm, mul_zero, zero_mul], ind_pos rfl, mul_one]
theorem mass_push : ∑' T, push w u T = ∑' i, w i := by simpa only [mul_one] using tsum_push (w := w) (u := u) fun _ => 1
theorem mem_push {T : Tab 𝒯.V} (z : push w u T ≠ 0) : ∃ i, w i ≠ 0 ∧ u i = T := by
  by_contra x
  refine z (ENNReal.tsum_eq_zero.2 fun i => ?_)
  by_cases k : w i = 0
  · rw [k, zero_mul]
  · rw [ind_neg fun h => x ⟨i, k, h⟩, mul_zero]
theorem push_lift (e : 𝒯.Move) (σ : ι ≃ ι) (hw : ∀ i, w (σ i) = w i) (hu : ∀ i, u (σ i) = e.lift (u i)) (T : Tab 𝒯.V) :
    push w u (e.lift T) = push w u T := by
  unfold push
  rw [← σ.tsum_eq]
  simp only [hw, hu, e.lift.injective.eq_iff]
end
theorem Fair.dom_update (f : Fair made facts m) {T : Tab 𝒯.V} (z : m T ≠ 0) (h : 𝒯.H) (v : 𝒯.V h) (d : 𝒯.H) :
    (update T h (some v) d).isSome ↔ d ∈ h :: made := by
  by_cases x : d = h
  · subst x; simp
  · simp only [update_of_ne x, f.dom T z, List.mem_cons, x, false_or]
theorem Fair.fits_update (f : Fair made facts m) {T : Tab 𝒯.V} (z : m T ≠ 0) {h : 𝒯.H} (new : h ∉ made)
    (r : ∀ φ ∈ facts, ∀ d ∈ φ.reads, d ∈ made) (v : 𝒯.V h) : ∀ φ ∈ facts, φ.Holds (fill (update T h (some v))) := fun φ hφ =>
  (Fact.holds_iff fun d hd => fill_update_of_ne T (ne_of_mem_of_not_mem (r φ hφ d hd) new) _).2 (f.fits T z φ hφ)
/-- A new handle with a drawn value. -/
theorem Below.touch {h : 𝒯.H} (new : h ∉ made) (r : ∀ φ ∈ facts, ∀ d ∈ φ.reads, d ∈ made) (b : Below (h :: made) facts c F) :
    Below made facts c fun T => avg (𝒯.μ h) fun v => F (update T h (some v)) := fun m f => by
  have mass : ∑' i : Tab 𝒯.V × 𝒯.V h, m i.1 * 𝒯.μ h i.2 = ∑' T, m T := by
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have := b (push (fun i : Tab 𝒯.V × 𝒯.V h => m i.1 * 𝒯.μ h i.2) fun i => update i.1 h (some i.2))
    ⟨by rw [mass_push, mass]; exact f.finite,
      fun T z => by obtain ⟨i, k, rfl⟩ := mem_push z; exact f.dom_update (left_ne_zero_of_mul k) h _,
      fun T z => by obtain ⟨i, k, rfl⟩ := mem_push z; exact f.fits_update (left_ne_zero_of_mul k) new r _,
      fun e k => push_lift e (e.lift.prodCongr (e h)) (fun i => congrArg₂ _ (f.even e k _) (k.1 h _)) fun i => (e.lift_update ..).symm⟩
  rw [tsum_push, mass_push, mass, ENNReal.tsum_prod'] at this
  simpa only [avg, ← ENNReal.tsum_mul_left, mul_assoc] using this
/-- A new handle with a public value. -/
theorem Below.set {h : 𝒯.H} (new : h ∉ made) (r : ∀ φ ∈ facts, ∀ d ∈ φ.reads, d ∈ made) (v : 𝒯.V h)
    (b : Below (h :: made) (.has h v :: facts) c F) : Below made facts c fun T => F (update T h (some v)) := fun m f => by
  have := b (push m fun T => update T h (some v))
    ⟨by rw [mass_push]; exact f.finite,
      fun T z => by obtain ⟨i, k, rfl⟩ := mem_push z; exact f.dom_update k h _,
      fun T z => by obtain ⟨i, k, rfl⟩ := mem_push z; exact List.forall_mem_cons.2 ⟨fill_update_self .., f.fits_update k new r _⟩,
      fun e k => push_lift e e.lift (f.even e ⟨k.1, fun φ hφ => k.2 φ (List.mem_cons_of_mem _ hφ)⟩) fun T => by
        have : e h v = v := by
          have := (k.2 _ (List.mem_cons_self ..) (update 𝒯.blank h v)).2 (update_self ..)
          simpa only [Fact.Holds, Move.act, update_self] using this
        rw [e.lift_update, this]⟩
  rwa [tsum_push, mass_push] at this
end Ogive.Terms
