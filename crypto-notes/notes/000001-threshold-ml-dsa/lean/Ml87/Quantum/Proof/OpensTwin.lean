import Ml87.Quantum.Proof.OpensKeepsBase
-- A copy of `Quantum.Proof.OpensTwin` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Each step keeps the agreement of the two games -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Opened.Keeping
open Classical Finset Function
variable {Y J K C B B' : Type} [Fintype Y] [Fintype J] [Fintype K] [Nonempty K] [Fintype B] [Fintype B']
variable {c₁ c₀ : Ctx J K Y C} {Φ₁ Φ₀ : Fam J K Y B} {j : J} {n : ℕ} {O : Maps J K Y B B'} {O₀ : (B → ℂ) →ₗ[ℂ] (B' → ℂ)}

/-- A map of the step at secrets with the same cells on a set that holds j. -/
theorem app_twin (hO : Reads c₁ j n O O₀) (ha : Agree c₁ c₀ Φ₁ Φ₀) {Θ : Set J} {T : Finset J} {k y₁ y₀}
    (f₁ : c₁.fit (k, y₁)) (f₀ : c₀.fit (k, y₀)) (s : c₁.same Θ y₁ y₀) (hj : j ∈ Θ) (hT : c₁.shown ∪ T ⊆ Θ) :
    app O Φ₁ T (k, y₁) = app O Φ₀ T (k, y₀) := by
  unfold app
  rw [hO.2.2.2 (k, y₁) (k, y₀) rfl (s j hj), ha T k y₁ y₀ f₁ f₀ (same_mono hT s)]
/-- A one-to-one map of secrets carries one class onto the other. -/
theorem class_sum (hcell : c₁.cell = c₀.cell) {Θ : Set J} {k y₁ y₀} (s : c₁.same Θ y₁ y₀) {π : Y → Y} (hπ : Injective π)
    (h : ∀ y, c₁.same Θ (π y) y ∧ (c₁.fit (k, π y) ↔ c₀.fit (k, y))) {F₁ F₀ : Y → ℂ}
    (hF : ∀ y, c₀.fit (k, y) → F₀ y = F₁ (π y)) :
    ∑ y ∈ univ.filter (fun y => c₀.fit (k, y) ∧ c₀.same Θ y y₀), F₀ y =
      ∑ y ∈ univ.filter (fun y => c₁.fit (k, y) ∧ c₁.same Θ y y₁), F₁ y := by
  refine sum_bijective π (Finite.injective_iff_bijective.1 hπ) (fun y => ?_) fun y hy => hF y (mem_filter.1 hy).2.1
  simp only [mem_filter, mem_univ, true_and, (h y).2]
  refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
  rw [(h y).1 i hi, s i hi, hcell]
theorem cnd_twin (hcell : c₁.cell = c₀.cell) {Θ : Set J} {k y₁ y₀} (f₁ : c₁.fit (k, y₁)) (f₀ : c₀.fit (k, y₀))
    (s : c₁.same Θ y₁ y₀) {g₁ g₀ : Vc J K Y B'} (h : ∀ κ, ∃ π : Y → Y, Injective π ∧
      (∀ y, c₁.same Θ (π y) y ∧ (c₁.fit (k, π y) ↔ c₀.fit (k, y))) ∧
      ∀ y, c₀.fit (k, y) → g₀ (update k j κ, y) = g₁ (update k j κ, π y)) :
    c₁.cnd Θ (E j g₁) (k, y₁) = c₀.cnd Θ (E j g₀) (k, y₀) := by
  funext b
  simp only [Ctx.cnd, if_pos f₁, if_pos f₀, E]
  congr 1
  · rw [← sum_div, ← sum_div, sum_comm, sum_comm (s := univ.filter _)]
    congr 1
    refine sum_congr rfl fun κ _ => ?_
    obtain ⟨π, hπ, h1, h2⟩ := h κ
    exact (class_sum hcell s hπ h1 fun y hy => congrFun (h2 y hy) b).symm
  · obtain ⟨π, hπ, h1, -⟩ := h (Classical.arbitrary K)
    have := class_sum hcell s hπ h1 (F₁ := fun _ => 1) (F₀ := fun _ => 1) fun _ _ => rfl
    simpa using this.symm
theorem ok_eq (hm : c₁.shown = c₀.shown) (hs : c₁.safe = c₀.safe) (T) : c₁.ok T ↔ c₀.ok T := by
  unfold Ctx.ok; rw [hm, hs]
theorem agree_stepI (h₁ : c₁.Ok) (h₀ : c₀.Ok) (hm : Match c₁ c₀) (z₁ : ∀ T, ¬ c₁.ok T → Φ₁ T = 0)
    (z₀ : ∀ T, ¬ c₀.ok T → Φ₀ T = 0) (ha : Agree c₁ c₀ Φ₁ Φ₀) (hO : Reads c₁ j n O O₀) :
    Agree c₁ c₀ (stepI c₁ j n O O₀ Φ₁) (stepI c₀ j n O O₀ Φ₀) := by
  obtain ⟨hcell, hsh, hsafe, hπ⟩ := hm
  intro T k y₁ y₀ f₁ f₀ s
  unfold stepI
  by_cases hj : j ∈ c₁.shown
  · simp only [if_pos hj, if_pos (hsh ▸ hj)]
    exact app_twin hO ha f₁ f₀ s (Or.inl hj) subset_rfl
  have hj0 : j ∉ c₀.shown := hsh ▸ hj
  simp only [if_neg hj, if_neg hj0]
  by_cases hok : c₁.ok T
  swap
  · rw [if_neg hok, if_neg fun x => hok ((ok_eq hsh hsafe T).2 x)]; rfl
  rw [if_pos hok, if_pos ((ok_eq hsh hsafe T).1 hok), Pi.smul_apply, Pi.smul_apply]
  congr 1
  have u₁ (κ : K) (y : Y) : c₁.fit (update k j κ, y) ↔ c₁.fit (k, y) := h₁.2 j hj (k, y) κ
  have u₀ (κ : K) (y : Y) : c₀.fit (update k j κ, y) ↔ c₀.fit (k, y) := h₀.2 j hj0 (k, y) κ
  split_ifs with hT
  · have pair (k') (g₁ : c₁.fit (k', y₁)) (g₀ : c₀.fit (k', y₀)) : (app O Φ₁ (T.erase j) + app O Φ₁ T) (k', y₁) =
        (app O Φ₀ (T.erase j) + app O Φ₀ T) (k', y₀) := by
      rw [Pi.add_apply, Pi.add_apply, app_twin hO ha g₁ g₀ s (Or.inr hT) subset_rfl,
        app_twin hO ha g₁ g₀ s (Or.inr hT) (Set.union_subset_union_right _ (coe_subset.2 (erase_subset j T)))]
    rw [Pi.sub_apply, Pi.sub_apply, pair k f₁ f₀, E_congr fun κ => pair _ ((u₁ κ _).2 f₁) ((u₀ κ _).2 f₀)]
  · rw [Pi.add_apply, Pi.add_apply]
    congr 1
    · unfold app; rw [ha T k y₁ y₀ f₁ f₀ s]
    by_cases hok' : c₁.ok (insert j T)
    swap
    · rw [app_zero O (z₁ _ hok'), app_zero O (z₀ _ fun x => hok' ((ok_eq hsh hsafe _).2 x)), E_zero, cnd_zero, cnd_zero]
      rfl
    rw [← hsh]
    refine cnd_twin hcell f₁ f₀ s fun κ => ?_
    obtain ⟨π, inj, hp⟩ := hπ (update k j κ) _ hok'
    refine ⟨π, inj, fun y => ⟨same_mono (Set.union_subset_union_right _ (coe_subset.2 (subset_insert j T))) (hp y).1, ?_⟩,
      fun y hy => ?_⟩
    · rw [← u₁ κ, ← u₀ κ]; exact (hp y).2
    · have g₀ := (u₀ κ y).2 hy
      exact (app_twin hO ha ((hp y).2.2 g₀) g₀ (hp y).1 (Or.inr (by simp)) subset_rfl).symm
theorem agree_showI {c₁' c₀' : Ctx J K Y C} {P₁ P₀} (ha : Agree c₁ c₀ Φ₁ Φ₀) (n₁ : Next c₁ c₁' P₁) (n₀ : Next c₀ c₀' P₀)
    (hsh : c₁'.shown = c₀'.shown) (hsafe : c₁'.safe = c₀'.safe) : Agree c₁' c₀' (showI c₁' P₁ Φ₁) (showI c₀' P₀ Φ₀) := by
  intro T' k y₁ y₀ f₁ f₀ s
  unfold showI
  by_cases hok : c₁'.ok T'
  swap
  · rw [if_neg hok, if_neg fun x => hok ((ok_eq hsh hsafe T').2 x)]; rfl
  obtain ⟨a₁, p₁⟩ := (n₁.2.2.2.1 _).1 f₁
  obtain ⟨a₀, p₀⟩ := (n₀.2.2.2.1 _).1 f₀
  rw [if_pos hok, if_pos ((ok_eq hsh hsafe T').1 hok)]
  unfold showR
  rw [if_pos p₁, if_pos p₀, ← hsh]
  refine sum_congr rfl fun T hT => ha T k y₁ y₀ a₁ a₀ fun i hi => ?_
  rw [← n₁.1]
  refine s i ?_
  by_cases e : i ∈ c₁'.shown
  · exact Or.inl e
  · rcases hi with hi | hi
    · exact absurd (n₁.2.1 hi) e
    · right; rw [← (mem_filter.1 hT).2]; exact mem_coe.2 (mem_filter.2 ⟨hi, e⟩)
theorem sq_empty (hm : Match c₁ c₀) (z₁ : ∀ T w, ¬ c₁.fit w → Φ₁ T w = 0) (z₀ : ∀ T w, ¬ c₀.fit w → Φ₀ T w = 0)
    (ha : Agree c₁ c₀ Φ₁ Φ₀) (hs : c₁.safe c₁.shown) : sq (Φ₁ ∅) = sq (Φ₀ ∅) := by
  unfold sq
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  obtain ⟨π, inj, hp⟩ := hm.2.2.2 k _ hs
  refine (Fintype.sum_bijective π (Finite.injective_iff_bijective.1 inj) _ _ fun y => ?_).symm
  by_cases f : c₀.fit (k, y)
  · rw [ha ∅ k (π y) y ((hp y).2.2 f) f (by simpa using (hp y).1)]
  · rw [z₀ _ _ f, z₁ _ _ fun x => f ((hp y).2.1 x)]
end Quantum.Opened.Keeping
namespace Quantum.Opened
open Keeping
theorem twinned : Twinned := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₀ hm g₁ g₀ ha =>
  ⟨fun _ _ _ _ hO => agree_stepI h₁ h₀ hm g₁.2.1 g₀.2.1 ha hO, fun _ _ _ _ n₁ n₀ a b => agree_showI ha n₁ n₀ a b,
    sq_empty hm g₁.2.2.1 g₀.2.2.1 ha⟩
end Quantum.Opened
