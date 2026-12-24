import QuorumLock.Proof.Hiding.Values
/-! # A value is fixed by the rows or uniform given them -/
open Finset
open scoped BigOperators

namespace QuorumLock

variable {F : Type} [Field F] {K D E : ℕ}

def valueMap (a : Fin (K + 1) → Fin D → F) (w : Fin E → F) : Module.Dual F (Fin (K + 1) → Fin D → Fin E → F) where
  toFun φ := value a w φ
  map_add' φ ψ := by simp only [value, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [value, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem valueMap_apply (a : Fin (K + 1) → Fin D → F) (w : Fin E → F) (φ) : valueMap a w φ = value a w φ := rfl

theorem outside_span_uniform {V ι : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ℓ : ι → Module.Dual F V) (k : Module.Dual F V) (h : k ∉ Submodule.span F (Set.range ℓ))
    (y : ι → F) (c c' : F) :
    Nonempty ({φ : V // (∀ i, ℓ i φ = y i) ∧ k φ = c} ≃ {φ : V // (∀ i, ℓ i φ = y i) ∧ k φ = c'}) := by
  set W := Submodule.span F (Set.range ℓ)
  have hW : W.dualCoannihilator.dualAnnihilator = W := Subspace.dualCoannihilator_dualAnnihilator_eq
  rw [← hW, Submodule.mem_dualAnnihilator] at h
  push Not at h
  obtain ⟨u, hu, hku⟩ := h
  rw [Submodule.mem_dualCoannihilator] at hu
  have hl : ∀ i, ℓ i u = 0 := fun i => hu _ (Submodule.subset_span ⟨i, rfl⟩)
  let d := (c' - c) / k u
  refine ⟨{ toFun := fun φ => ⟨φ.1 + d • u, fun i => by simp [hl, φ.2.1 i], by simp [φ.2.2, d, div_mul_cancel₀ _ hku]⟩
            invFun := fun φ => ⟨φ.1 + (-d) • u, fun i => by simp [hl, φ.2.1 i], by simp [φ.2.2, d, div_mul_cancel₀ _ hku]⟩
            left_inv := fun φ => by apply Subtype.ext; show _ + _ + _ = _; rw [add_assoc, ← add_smul]; simp
            right_inv := fun φ => by apply Subtype.ext; show _ + _ + _ = _; rw [add_assoc, ← add_smul]; simp }⟩

open Classical in
theorem fiber_card {V ι : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V] [Fintype F]
    [DecidableEq F] (ℓ : ι → Module.Dual F V) (k : Module.Dual F V) (h : k ∉ Submodule.span F (Set.range ℓ))
    (y : ι → F) (c : F) :
    (univ.filter (fun φ : V => (∀ i, ℓ i φ = y i) ∧ k φ = c)).card * Fintype.card F =
      (univ.filter (fun φ : V => ∀ i, ℓ i φ = y i)).card := by
  classical
  have heq : ∀ c', (univ.filter (fun φ : V => (∀ i, ℓ i φ = y i) ∧ k φ = c')).card =
      (univ.filter (fun φ : V => (∀ i, ℓ i φ = y i) ∧ k φ = c)).card := by
    intro c'
    obtain ⟨e⟩ := outside_span_uniform ℓ k h y c' c
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr e
  rw [Finset.card_eq_sum_card_fiberwise (s := univ.filter (fun φ : V => ∀ i, ℓ i φ = y i)) (f := fun φ => k φ)
    (t := univ) (fun _ _ => Finset.mem_univ _)]
  simp only [Finset.filter_filter]
  rw [Finset.sum_congr rfl (fun c' _ => heq c'), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

def eT (E : ℕ) (τ : Fin E) : Fin E → F := Pi.single τ 1

theorem value_eT (a : Fin (K + 1) → Fin D → F) (τ : Fin E) (φ) :
    value a (eT E τ) φ = ∑ k, ∑ l, a k l * φ k l τ := by
  unfold value eT
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single τ]
  · simp
  · intro τ' _ h; simp [Pi.single_apply, h]
  · simp

theorem tensor_mem {J : Type} [Fintype J] (b : J → Fin (K + 1) → Fin D → F) (a : Fin (K + 1) → Fin D → F)
    (ha : a ∈ Submodule.span F (Set.range b)) (w : Fin E → F) :
    ∃ C : J × Fin E → F, ∀ φ, value a w φ = ∑ p, C p * value (b p.1) (eT E p.2) φ := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 ha
  refine ⟨fun p => c p.1 * w p.2, fun φ => ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [value_eT]
  have ha' : ∀ k l, a k l = ∑ j, c j * b j k l := by
    intro k l; rw [← hc]; simp [Finset.sum_apply]
  unfold value
  simp only [ha', Finset.sum_mul, Finset.mul_sum]
  calc ∑ k, ∑ l, ∑ τ, ∑ j, c j * b j k l * w τ * φ k l τ
      = ∑ k, ∑ l, ∑ j, ∑ τ, c j * b j k l * w τ * φ k l τ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ l, ∑ τ, c j * b j k l * w τ * φ k l τ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ l, ∑ τ, c j * b j k l * w τ * φ k l τ := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ τ, ∑ l, c j * b j k l * w τ * φ k l τ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ τ, ∑ k, ∑ l, c j * b j k l * w τ * φ k l τ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring

theorem tensor_not_mem {J : Type} [Fintype J] (b : J → Fin (K + 1) → Fin D → F) (a : Fin (K + 1) → Fin D → F)
    (ha : a ∉ Submodule.span F (Set.range b)) (w : Fin E → F) (hw : w ≠ 0) :
    valueMap a w ∉ Submodule.span F (Set.range fun p : J × Fin E => valueMap (b p.1) (eT E p.2)) := by
  intro hmem
  obtain ⟨C, hC⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hmem
  obtain ⟨τ0, hτ0⟩ : ∃ τ0, w τ0 ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  apply ha
  have key : ∀ u : Fin (K + 1) → Fin D → F,
      w τ0 * ∑ k, ∑ l, a k l * u k l = ∑ j, C (j, τ0) * ∑ k, ∑ l, b j k l * u k l := by
    intro u
    let φ : Fin (K + 1) → Fin D → Fin E → F := fun k l τ => if τ = τ0 then u k l else 0
    have h1 := congrArg (fun f => f φ) hC
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, valueMap_apply] at h1
    rw [Fintype.sum_prod_type] at h1
    simp only [value_eT, φ] at h1
    unfold value at h1
    have e1 : ∀ k l, ∑ τ, a k l * w τ * (if τ = τ0 then u k l else 0) = w τ0 * (a k l * u k l) := by
      intro k l; rw [Finset.sum_eq_single τ0] <;> simp (config := {contextual := true}) [mul_comm, mul_left_comm]
    simp only [e1] at h1
    have e2 : ∀ j : J, ∑ τ, C (j, τ) * ∑ k, ∑ l, b j k l * (if τ = τ0 then u k l else 0) =
        C (j, τ0) * ∑ k, ∑ l, b j k l * u k l := by
      intro j; rw [Finset.sum_eq_single τ0] <;> simp (config := {contextual := true})
    simp only [e2] at h1
    rw [h1]; simp only [Finset.mul_sum]
  refine (Submodule.mem_span_range_iff_exists_fun F).2 ⟨fun j => C (j, τ0) / w τ0, ?_⟩
  funext k l
  have hd : ∀ f : Fin (K + 1) → Fin D → F, ∑ k', ∑ l', f k' l' * (if k' = k ∧ l' = l then 1 else 0) = f k l := by
    intro f
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro l' _ h; simp [h]
      · simp
    · intro k' _ h; exact Finset.sum_eq_zero fun l' _ => by simp [h]
    · simp
  have := key (fun k' l' => if k' = k ∧ l' = l then 1 else 0)
  simp only [hd] at this
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [eq_comm, ← mul_right_inj' hτ0, this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

end QuorumLock
