import Nunatak.Engine.Proof.Laws.Statement
import Common.Tools.Product
/-! # Uniform laws: products, restrictions and shapes

General facts on uniform draws over finite types, used for the laws of the hidden values. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common
open scoped ENNReal

section General
variable {α β γ δ : Type}

/-- The uniform law on a product of finite types is the product of the uniform laws. -/
theorem unif_eq_pi {κ : Type} [Fintype κ] [DecidableEq κ] {B : κ → Type} [∀ k, Fintype (B k)] [∀ k, Nonempty (B k)] :
    unif (∀ k, B k) = Subgaussian.pi fun k => unif (B k) := by
  ext y
  rw [Subgaussian.pi_apply, unif_apply]
  simp only [unif_apply, Fintype.card_pi, Nat.cast_prod]
  rw [ENNReal.prod_inv_distrib]
  intro a _ b _ _
  left; exact_mod_cast Fintype.card_ne_zero

/-- The first part of a uniform pair is uniform. -/
theorem unif_map_fst [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    (unif (α × β)).map Prod.fst = unif α := by
  rw [unif_prod, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (unif α)]
  congr 1; funext a
  rw [PMF.map_comp]; exact PMF.map_const _ _

/-- A uniform function read along an injection is uniform. -/
theorem unif_map_restrict {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype β] [Nonempty β]
    (ι : Q → P) (hι : Injective ι) : (unif (P → β)).map (fun f => f ∘ ι) = unif (Q → β) := by
  let R : Set P := Set.range ι
  let e : (P → β) ≃ (R → β) × (↥Rᶜ → β) :=
    (Equiv.arrowCongr (Equiv.sumCompl (· ∈ R)).symm (Equiv.refl β)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let e₂ : (R → β) ≃ (Q → β) := Equiv.arrowCongr (Equiv.ofInjective ι hι).symm (Equiv.refl β)
  have h : (fun f : P → β => f ∘ ι) = (fun x => e₂ x.1) ∘ e := by
    funext f; rfl
  have h' : (fun x : (R → β) × (↑Rᶜ → β) => e₂ x.1) = e₂ ∘ Prod.fst := rfl
  rw [h, ← PMF.map_comp, unif_map_equiv, h', ← PMF.map_comp, unif_map_fst, unif_map_equiv]

/-- A uniform draw split in two by a map whose second part has one law for every first part. -/
theorem unif_map_tri [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α → γ) (g : α → β → δ) (ν : PMF δ)
    (hg : ∀ a, (unif β).map (g a) = ν) :
    (unif (α × β)).map (fun x => (f x.1, g x.1 x.2)) = ((unif α).map f).bind fun y => ν.map (y, ·) := by
  rw [unif_prod, PMF.map_bind, PMF.bind_map]
  congr 1; funext a
  simp only [Function.comp_apply, ← hg a, PMF.map_comp]; rfl

/-- A draw whose second part has one law for every first part: that law. -/
theorem unif_map_mix [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (g : α → β → δ) (ν : PMF δ)
    (hg : ∀ a, (unif β).map (g a) = ν) : (unif (α × β)).map (fun x => g x.1 x.2) = ν := by
  have := unif_map_tri (fun _ : α => ()) g ν hg
  have h2 := congrArg (PMF.map Prod.snd) this
  rw [PMF.map_comp, PMF.map_bind] at h2
  simp only [PMF.map_comp] at h2
  rw [show (Prod.snd ∘ fun x : α × β => ((), g x.1 x.2)) = fun x => g x.1 x.2 from rfl] at h2
  rw [h2]
  have : ∀ y : Unit, (Prod.snd ∘ fun z : δ => (y, z)) = id := fun _ => rfl
  simp only [this, PMF.map_id, PMF.bind_const]

/-- **Zero outside a set of places.** A map into functions that is zero outside a set of places, and uniform on the places
of the set when read along a map onto them, has the law of a uniform function set to zero outside the set. -/
theorem unif_map_zeroOut {D P Q : Type} [Fintype D] [Nonempty D] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Zero β] [Fintype β]
    [Nonempty β] (Φ : D → P → β) (ι : Q → P) (hι : Injective ι) (hz : ∀ d p, p ∉ Set.range ι → Φ d p = 0)
    (hu : (unif D).map (fun d => Φ d ∘ ι) = unif (Q → β)) :
    (unif D).map Φ = (unif (P → β)).map fun f p => if p ∈ Set.range ι then f p else 0 := by
  let ext : (Q → β) → P → β := fun g p => if h : p ∈ Set.range ι then g (Equiv.ofInjective ι hι |>.symm ⟨p, h⟩) else 0
  have h1 : Φ = ext ∘ fun d => Φ d ∘ ι := by
    funext d p
    by_cases h : p ∈ Set.range ι
    · obtain ⟨q, rfl⟩ := h
      simp only [ext, Function.comp_apply, dif_pos (Set.mem_range_self q), Equiv.ofInjective_symm_apply]
    · simp only [ext, Function.comp_apply, dif_neg h]; exact hz d p h
  have h2 : (fun f : P → β => fun p => if p ∈ Set.range ι then f p else 0) = ext ∘ fun f => f ∘ ι := by
    funext f p
    by_cases h : p ∈ Set.range ι
    · obtain ⟨q, rfl⟩ := h
      simp only [ext, Function.comp_apply, dif_pos (Set.mem_range_self q), if_pos (Set.mem_range_self q),
        Equiv.ofInjective_symm_apply]
    · simp only [ext, Function.comp_apply, dif_neg h, if_neg h]
  rw [h1, h2, ← PMF.map_comp, ← PMF.map_comp, hu, unif_map_restrict ι hι]
end General
end Nunatak.Engine.Laws
