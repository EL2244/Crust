import Sylvanite.Spec.Math.Sample.Defs
import Sylvanite.Spec.Lemmas.Eqns.Math.Sample.Prob
import Sylvanite.Spec.Lemmas.Eqns.Math.Sample.Defs
/-!
Pushforwards of uniform laws under equivalences, same-size injections and projections; distinct bits of `words W` are
fair and independent, so `cbd2` gives i.i.d. `cbd2Law` if n ≤ 16W.
-/
namespace Sylvanite.Sample

open scoped ENNReal
open Sylvanite.Privacy Sylvanite.Spec.Sample PMF Finset

section Uniform
variable {α β : Type} [Fintype α] [Nonempty α]

theorem uniform_map_apply [DecidableEq β] (f : α → β) (b : β) :
    (uniformOfFintype α).map f b = (#{a | f a = b} : ℝ≥0∞) / Fintype.card α := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.div_eq_inv_mul, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by
    by_cases h : f a = b
    · simp [h]
    · simp [h, Ne.symm h]

variable [Fintype β] [Nonempty β]

theorem uniform_map_equiv (e : α ≃ β) : (uniformOfFintype α).map e = uniformOfFintype β := by
  ext b
  rw [Privacy.map_equiv_apply, uniformOfFintype_apply, uniformOfFintype_apply, Fintype.card_congr e]

theorem uniform_map_inj {f : α → β} (hf : Function.Injective f)
    (hc : Fintype.card α = Fintype.card β) : (uniformOfFintype α).map f = uniformOfFintype β :=
  uniform_map_equiv (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩))

theorem uniform_map_fst : (uniformOfFintype (α × β)).map Prod.fst = uniformOfFintype α := by
  classical
  ext a
  have h : (univ.filter fun x : α × β => x.1 = a) = {a} ×ˢ univ := by
    ext x; simp only [mem_filter, mem_univ, mem_product, mem_singleton, true_and, and_true]
  have hb : (Fintype.card β : ℝ≥0∞) ≠ 0 := by simp
  rw [uniform_map_apply, h, uniformOfFintype_apply, card_product, card_singleton, one_mul,
    card_univ, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv,
    ENNReal.mul_inv (by simp) (by simp), mul_left_comm, ENNReal.mul_inv_cancel hb (by simp), mul_one]

end Uniform

/-- Distinct coordinates of a uniform vector form a uniform vector. -/
theorem uniform_comp_inj {I J α : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype α] [Nonempty α] {g : I → J} (hg : Function.Injective g) :
    (uniformOfFintype (J → α)).map (· ∘ g) = uniformOfFintype (I → α) := by
  classical
  let e : I ⊕ {j // j ∉ Set.range g} ≃ J :=
    ((Equiv.ofInjective g hg).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range g))
  let E : (J → α) ≃ (I → α) × ({j // j ∉ Set.range g} → α) :=
    (e.symm.arrowCongr (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have : (fun x : J → α => x ∘ g) = Prod.fst ∘ E := by
    ext x i; simp [E, e]
  rw [this, ← PMF.map_comp, uniform_map_equiv, uniform_map_fst]

theorem card_word : Fintype.card (BitVec 64) = 2 ^ 64 := by
  rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]

/-- Distinct bits of the coin string are independent and fair. -/
theorem words_bits {I : Type} [Fintype I] [DecidableEq I] {W : ℕ} {g : I → ℕ}
    (hg : Function.Injective g) (hW : ∀ i, g i < 64 * W) :
    (words W).map (fun c i => (c.getD (g i / 64) 0).getLsbD (g i % 64)) =
      uniformOfFintype (I → Bool) := by
  let g' : I → Fin W × Fin 64 := fun i =>
    (⟨g i / 64, by have := hW i; omega⟩, ⟨g i % 64, Nat.mod_lt _ (by norm_num)⟩)
  have hg' : Function.Injective g' := fun i j h => hg (by
    simp only [g', Prod.mk.injEq, Fin.mk.injEq] at h; omega)
  have h1 : (uniformOfFintype (Fin W → BitVec 64)).map
      (fun c (x : Fin W × Fin 64) => (c x.1).getLsbD x.2) = uniformOfFintype _ := by
    refine uniform_map_inj (fun c c' h => ?_) ?_
    · funext i
      exact BitVec.eq_of_getLsbD_eq fun t ht => congrFun h (i, ⟨t, ht⟩)
    · rw [Fintype.card_fun, Fintype.card_fun, card_word, ← pow_mul, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, mul_comm]
  rw [← uniform_comp_inj hg', ← h1, words, PMF.map_comp, PMF.map_comp]
  congr 1
  ext c i
  have := (g' i).1.2
  simp [g', List.getD_eq_getElem?_getD] at this ⊢
  simp [this, BitVec.getLsbD_eq_getElem (Nat.mod_lt (g i) (by norm_num : 0 < 64))]

theorem cbd2_law {n W : ℕ} (h : n ≤ 16 * W) :
    (words W).map (fun c => toFn n (cbd2 n c)) = piPMF fun _ => cbd2Law := by
  have h1 := words_bits (I := Fin n × Fin 4) (W := W) (g := fun x => 4 * x.1.val + x.2.val)
    (fun x y hxy => by
      have := x.2.2; have := y.2.2
      simp only at hxy
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    fun x => by have := x.1.2; have := x.2.2; omega
  have h2 := piPMF_map (fun _ : Fin n => uniformOfFintype (Fin 4 → Bool))
    fun _ b => ((b 0).toNat : ℤ) + (b 1).toNat - (b 2).toNat - (b 3).toNat
  rw [cbd2Law, ← h2, piPMF_uniform, ← uniform_map_equiv (Equiv.curry (Fin n) (Fin 4) Bool), ← h1,
    PMF.map_comp, PMF.map_comp]
  congr 1
  ext c i
  simp [toFn, cbd2, bit, List.getD_eq_getElem?_getD]

end Sylvanite.Sample
