import Quantum.Proof.RangePlan
/-! # Means over finite types, and maps with one kernel -/
noncomputable section
namespace Quantum.Range
open Classical Finset
variable {A B C W : Type}

theorem avg_equiv [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) : avg (fun a => f (e a)) = avg f := by
  unfold avg; rw [Fintype.card_congr e, e.sum_comp]
theorem avg_prod [Fintype A] [Fintype B] (f : A × B → ℝ) : avg f = avg fun a => avg fun b => f (a, b) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← sum_div, div_div, Nat.cast_mul, mul_comm]
theorem avg_const [Fintype A] [Nonempty A] (c : ℝ) : avg (fun _ : A => c) = c := by
  unfold avg
  have : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
theorem avg_comm [Fintype A] [Fintype B] (f : A → B → ℝ) :
    (avg fun a => avg fun b => f a b) = avg fun b => avg fun a => f a b := by
  rw [← avg_prod (fun w : A × B => f w.1 w.2), ← avg_prod (fun w : B × A => f w.2 w.1), ← avg_equiv (Equiv.prodComm A B)]
  rfl
theorem avg_fst [Fintype A] [Fintype B] [Fintype C] [Nonempty C] (e : A ≃ B × C) (f : B → ℝ) :
    avg (fun a => f (e a).1) = avg f := by
  rw [avg_equiv e fun w => f w.1, avg_prod]; simp only [avg_const]
theorem avg_add [Fintype A] (f g : A → ℝ) : avg (fun a => f a + g a) = avg f + avg g := by
  unfold avg; rw [sum_add_distrib, add_div]
theorem avg_smul [Fintype A] (c : ℝ) (f : A → ℝ) : avg (fun a => c * f a) = c * avg f := by
  unfold avg; rw [← mul_sum, mul_div_assoc]
theorem avg_mono [Fintype A] {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)
theorem avg_mem [Fintype A] [Nonempty A] {f : A → ℝ} (h : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) : avg f ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by rw [← avg_const (A := A) 0]; exact avg_mono fun a => (h a).1,
    by rw [← avg_const (A := A) 1]; exact avg_mono fun a => (h a).2⟩
theorem avg_near [Fintype A] [Nonempty A] {f g : A → ℝ} {e : ℝ} (h : ∀ a, |f a - g a| ≤ e) : |avg f - avg g| ≤ e := by
  have h1 := avg_mono (f := f) (g := fun a => g a + e) fun a => by linarith [(abs_le.1 (h a)).2]
  have h2 := avg_mono (f := g) (g := fun a => f a + e) fun a => by linarith [(abs_le.1 (h a)).1]
  rw [avg_add, avg_const] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Two maps with one kernel on T differ on T by a permutation of the values. -/
theorem exists_perm (T : Finset C) (a a' : C → A) (h : ∀ x ∈ T, ∀ y ∈ T, a x = a y ↔ a' x = a' y) :
    ∃ σ : Equiv.Perm A, ∀ x ∈ T, σ (a x) = a' x := by
  let I := {v // v ∈ T.image a}
  have ex (v : I) : ∃ x ∈ T, a x = v.1 := mem_image.1 v.2
  choose c hc hc' using ex
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (f := fun v : I => v.1) (g := fun v => a' (c v))
    Subtype.val_injective fun v w e => Subtype.ext (by rw [← hc' v, ← hc' w]; exact (h _ (hc v) _ (hc w)).2 e)
  refine ⟨σ, fun x hx => ?_⟩
  let v : I := ⟨a x, mem_image_of_mem a hx⟩
  exact (hσ v).trans ((h _ (hc v) _ hx).1 (hc' v))
/-- A uniform function read through two maps with one kernel on T. -/
theorem avg_fun_ker [Fintype A] [Fintype B] [Fintype W] [Nonempty W] (T : Finset C) (a : C → A) (a' : C → B)
    (h : ∀ x ∈ T, ∀ y ∈ T, a x = a y ↔ a' x = a' y) (g : (C → W) → ℝ) (hg : ∀ u u', (∀ c ∈ T, u c = u' c) → g u = g u') :
    (avg fun H : A → W => g (H ∘ a)) = avg fun H : B → W => g (H ∘ a') := by
  obtain ⟨σ, hσ⟩ := exists_perm T (fun x => (Sum.inl (a x) : A ⊕ B)) (fun x => Sum.inr (a' x)) (by simpa using h)
  rw [← avg_fst (Equiv.sumArrowEquivProdArrow A B W) fun H : A → W => g (H ∘ a),
    ← avg_fst ((Equiv.sumArrowEquivProdArrow A B W).trans (Equiv.prodComm _ _)) fun H : B → W => g (H ∘ a'),
    ← avg_equiv (σ.symm.arrowCongr (Equiv.refl W))]
  congr 1; funext H
  refine hg _ _ fun c hc => ?_
  simp [Equiv.arrowCongr_apply, hσ c hc]
/-- A uniform permutation read through two maps with one kernel on T. -/
theorem avg_perm_ker [Fintype A] (T : Finset C) (a a' : C → A) (h : ∀ x ∈ T, ∀ y ∈ T, a x = a y ↔ a' x = a' y)
    (g : (C → A) → ℝ) (hg : ∀ u u', (∀ c ∈ T, u c = u' c) → g u = g u') :
    (avg fun π : Equiv.Perm A => g (π ∘ a)) = avg fun π : Equiv.Perm A => g (π ∘ a') := by
  obtain ⟨σ, hσ⟩ := exists_perm T a a' h
  rw [← avg_equiv (Equiv.mulRight σ)]
  congr 1; funext π
  refine hg _ _ fun c hc => ?_
  simp [hσ c hc]

/-- A member of the class of x. -/
def rep (E : C → C → Prop) (x : C) : C := @Classical.epsilon C ⟨x⟩ (E x)
theorem rep_spec {E : C → C → Prop} (h : Equivalence E) (x : C) : E x (rep E x) :=
  @Classical.epsilon_spec C (E x) ⟨x, h.refl x⟩
theorem rep_eq_iff {E : C → C → Prop} (h : Equivalence E) (x y : C) : rep E x = rep E y ↔ E x y := by
  refine ⟨fun e => h.trans (rep_spec h x) (e ▸ h.symm (rep_spec h y)), fun e => ?_⟩
  have : E x = E y := funext fun z => propext ⟨h.trans (h.symm e), h.trans e⟩
  unfold rep; rw [this]
theorem rep_eq : rep (Eq : C → C → Prop) = id := funext fun x => (rep_spec eq_equivalence x).symm
theorem ker_equiv (b : C → A) : Equivalence fun x y => b x = b y := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- The degree passes through a map whose values on T read as many cells. -/
theorem Deg.through {C' : Type} {V : C → Type} {V' : C' → Type} {D : ℕ} {P : ((c : C) → V c) → ℝ} (h : Deg D P)
    (Φ : ((c : C') → V' c) → (c : C) → V c) (m : C → C') (hΦ : ∀ c u u', u (m c) = u' (m c) → Φ u c = Φ u' c) :
    Deg D fun u => P (Φ u) := by
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, hT, hg⟩ := hg
    exact Submodule.subset_span ⟨T.image m, card_image_le.trans hT,
      fun u u' e => hg _ _ fun c hc => hΦ c u u' (e _ (mem_image_of_mem m hc))⟩
  | zero => exact Submodule.zero_mem _
  | add f g _ _ hf hg => exact Submodule.add_mem _ hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf
/-- A linear mean over a law that reads kernels alone keeps the degree. -/
theorem Deg.rel {Ω : Type} [Fintype Ω] {D : ℕ} {P : (C → W) → ℝ} (h : Deg (V := fun _ => W) D P) (φ : Ω → C → W)
    (hφ : ∀ (T : Finset C) (a a' : C → C), (∀ x ∈ T, ∀ y ∈ T, a x = a y ↔ a' x = a' y) → ∀ g : (C → W) → ℝ,
      (∀ u u', (∀ c ∈ T, u c = u' c) → g u = g u') → (avg fun w => g (φ w ∘ a)) = avg fun w => g (φ w ∘ a')) :
    RelDeg D fun E => avg fun w => P (φ w ∘ rep E) := by
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, hT, hg⟩ := hg
    exact Submodule.subset_span ⟨T, hT, fun E E' hE hE' e => hφ T _ _ (fun x hx y hy => by
      rw [rep_eq_iff hE, rep_eq_iff hE']; exact e x hx y hy) g hg⟩
  | zero =>
    have : (fun E : C → C → Prop => avg fun w => (0 : (C → W) → ℝ) (φ w ∘ rep E)) = 0 := by funext E; simp [avg]
    rw [this]; exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    have := Submodule.add_mem _ hf hg
    unfold RelDeg; convert this using 1; funext E; exact avg_add _ _
  | smul c f _ hf =>
    have := Submodule.smul_mem _ c hf
    unfold RelDeg; convert this using 1; funext E; exact avg_smul _ _
end Quantum.Range
