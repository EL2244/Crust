import GyreHelped.Engine.Statement.KeyCircuit
import Common.Tools.RingSlots
/-! # The test of form is sound

Well-formed points make a subspace, so a functional that vanishes on it separates any point outside it, and the check's
combination lemma bounds the coins that pass. -/
set_option linter.constructorNameAsVariable false
noncomputable section
namespace GyreHelped.Engine.Key
open Classical Finset Function Common Polynomial
open scoped BigOperators

/-- Well-formed points, as a subspace. -/
def formedSub (M h : ℕ) (levels : List ℕ) (J : Finset (Fin M)) : Submodule Fq ((Fin M → Fq) × (ℕ → Fin M → Fq)) where
  carrier := {x | Formed h levels J x}
  zero_mem' := ⟨0, by simp, fun j _ => by simp, fun l _ => ⟨0, by simp, fun j _ => by simp, fun s _ => by simp⟩⟩
  add_mem' := by
    rintro x y ⟨P, hP, hPJ, hQ⟩ ⟨P', hP', hPJ', hQ'⟩
    refine ⟨P + P', (natDegree_add_le _ _).trans (max_le hP hP'), fun j hj => by simp [hPJ j hj, hPJ' j hj],
      fun l hl => ?_⟩
    obtain ⟨Q, hQd, hQJ, hQs⟩ := hQ l hl
    obtain ⟨Q', hQd', hQJ', hQs'⟩ := hQ' l hl
    exact ⟨Q + Q', (natDegree_add_le _ _).trans (max_le hQd hQd'), fun j hj => by simp [hQJ j hj, hQJ' j hj],
      fun s hs => by simp [hQs s hs, hQs' s hs]⟩
  smul_mem' := by
    rintro c x ⟨P, hP, hPJ, hQ⟩
    refine ⟨C c * P, (natDegree_C_mul_le _ _).trans hP, fun j hj => by simp [hPJ j hj], fun l hl => ?_⟩
    obtain ⟨Q, hQd, hQJ, hQs⟩ := hQ l hl
    exact ⟨C c * Q, (natDegree_C_mul_le _ _).trans hQd, fun j hj => by simp [hQJ j hj], fun s hs => by simp [hQs s hs]⟩

theorem mem_formedSub {M h : ℕ} {levels : List ℕ} {J : Finset (Fin M)} {x : (Fin M → Fq) × (ℕ → Fin M → Fq)} :
    x ∈ formedSub M h levels J ↔ Formed h levels J x := Iff.rfl

/-- A point outside a subspace of a vector space over `ℤ/q` is separated from it by a functional. -/
theorem exists_sep {V : Type} [AddCommGroup V] [Module Fq V] {W : Submodule Fq V} {x : V} (hx : x ∉ W) :
    ∃ L : V →ₗ[Fq] Fq, L x ≠ 0 ∧ ∀ w ∈ W, L w = 0 := by
  obtain ⟨f, hf, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  exact ⟨f, hf, fun w hw => LinearMap.mem_ker.1 (LinearMap.le_ker_iff_map.2 hW hw)⟩

/-- The combination lemma for a subspace: if one of `n` values, or a coordinate of the mask, lies outside `W`, at most `n` coins
put every coordinate of the combination inside `W`. -/
theorem combination_sub (hc : Check.Combination) {V : Type} [AddCommGroup V] [Module Fq V] (W : Submodule Fq V)
    (mask : Ext V) (R : ℕ → V) (n : ℕ) (h : (∃ u < n, R u ∉ W) ∨ ∃ k, mask k ∉ W) :
    #{δ : Ext Fq | ∀ k, combine mask R n δ k ∈ W} ≤ n := by
  have hx : ∃ x, x ∉ W ∧ ((∃ u < n, R u = x) ∨ ∃ k, mask k = x) := by
    rcases h with ⟨u, hu, hR⟩ | ⟨k, hk⟩
    · exact ⟨R u, hR, .inl ⟨u, hu, rfl⟩⟩
    · exact ⟨mask k, hk, .inr ⟨k, rfl⟩⟩
  obtain ⟨x, hxW, hxs⟩ := hx
  obtain ⟨L, hLx, hLW⟩ := exists_sep hxW
  refine le_trans (card_le_card fun δ hδ => ?_) (hc L mask R n ?_)
  · simp only [mem_filter, mem_univ, true_and] at hδ ⊢
    exact fun k => hLW _ (hδ k)
  · rcases hxs with ⟨u, hu, rfl⟩ | ⟨k, rfl⟩
    · exact .inl ⟨u, hu, hLx⟩
    · exact .inr ⟨k, hLx⟩

/-- **The test of form is sound.** -/
theorem formSound : FormSound := by
  intro hc M h levels J R mask n hbad
  exact combination_sub hc (formedSub M h levels J) mask R n hbad
end GyreHelped.Engine.Key
