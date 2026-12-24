import NistP.Formulas.LowerBound.Homogeneous
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Homogeneous programs, weight by weight

What the bounds for homogeneous programs use of a program in which only constants have weight zero (`Grades`): the values
of each weight are spanned by the free values and by products of two values of nonzero weights, and the dimensions gained
add up to at most the number of products. The last section has facts on divisors of homogeneous polynomials, and lets a
homogeneous scale stand for any scale.
-/
namespace NistP.LowerBound

open MvPolynomial Module

variable {K : Type*} [Field K]

section Model
variable {σ M : Type*} [AddCommMonoid M]

/-- `GReach w V₀ k V`: `V` is the space of values known after `k` products from `V₀`, each factor of which is homogeneous
for the weights `w` of the variables. It is `HReach` with any free space and with weights in any commutative monoid, such
as pairs. -/
inductive GReach (w : σ → M) (V₀ : Submodule K (MvPolynomial σ K)) :
    ℕ → Submodule K (MvPolynomial σ K) → Prop
  | base : GReach w V₀ 0 V₀
  | step {k : ℕ} {i j : M} {V : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K} :
      GReach w V₀ k V → f ∈ V → g ∈ V → IsWeightedHomogeneous w f i → IsWeightedHomogeneous w g j →
      GReach w V₀ (k + 1) (V ⊔ Submodule.span K {f * g})

theorem GReach.reach {w : σ → M} {k : ℕ} {V₀ V : Submodule K (MvPolynomial σ K)} (h : GReach w V₀ k V) :
    Reach V₀ k V := by
  induction h with
  | base => exact .base
  | step _ hf hg _ _ ih => exact ih.step hf hg

theorem HReach.gReach {w : σ → ℕ} {k : ℕ} {V : Submodule K (MvPolynomial σ K)} (h : HReach w k V) :
    GReach w (inputs K σ) k V := by
  induction h with
  | base => exact .base
  | step _ hf hg hi hj ih => exact ih.step hf hg hi hj

end Model

section Abstract
variable {M R : Type*} [AddCommMonoid M] [CommRing R] [Algebra K R]

/-- `t` is a product of two values whose weights are not zero and add up to `d`. -/
def IsProd (W : M → Submodule K R) (d : M) (t : R) : Prop :=
  ∃ i j, i ≠ 0 ∧ j ≠ 0 ∧ i + j = d ∧ ∃ f ∈ W i, ∃ g ∈ W j, t = f * g

/-- The dimensions gained at one weight. -/
noncomputable def gain (I W : M → Submodule K R) (d : M) : ℕ := finrank K (W d) - finrank K (I d)

/-- What holds of the free values `I d` and the values `W d` of weight `d` after at most `k` products. -/
structure Grades (I W : M → Submodule K R) (k : ℕ) : Prop where
  le : ∀ d, I d ≤ W d
  fin : ∀ d, Module.Finite K (W d)
  span : ∀ d, W d ≤ I d ⊔ Submodule.span K {p | p ∈ W d ∧ IsProd W d p}
  count : ∀ s : Finset M, ∑ d ∈ s, gain I W d ≤ k

namespace Grades
variable {I W : M → Submodule K R} {k : ℕ} (h : Grades I W k)
include h

theorem le_of {d : M} {J : Submodule K R} (hI : I d ≤ J) (hp : ∀ i j, i ≠ 0 → j ≠ 0 → i + j = d →
    ∀ f ∈ W i, ∀ g ∈ W j, f * g ∈ W d → f * g ∈ J) : W d ≤ J :=
  (h.span d).trans (sup_le hI (Submodule.span_le.2 (by
    rintro _ ⟨hm, i, j, hi, hj, e, f, hf, g, hg, rfl⟩
    exact hp i j hi hj e f hf g hg hm)))

theorem eq_of_gain {d : M} (h0 : gain I W d = 0) : W d = I d := by
  have := h.fin d
  exact (Submodule.eq_of_le_of_finrank_le (h.le d) (Nat.sub_eq_zero_iff_le.1 h0)).symm

omit h in
theorem gain_eq {d : M} (hI : I d = ⊥) : gain I W d = finrank K (W d) := by rw [gain, hI, finrank_bot, Nat.sub_zero]

theorem gain_pos {d : M} (hI : I d = ⊥) {t : R} (ht : t ∈ W d) (h0 : t ≠ 0) : 1 ≤ gain I W d := by
  by_contra hc
  rw [h.eq_of_gain (by omega), hI] at ht
  exact h0 ht

theorem exists_smul {d : M} (hI : I d = ⊥) (h1 : gain I W d ≤ 1) {q : R} (hq : q ∈ W d) (h0 : q ≠ 0)
    {t : R} (ht : t ∈ W d) : ∃ c : K, t = c • q := by
  have := h.fin d
  rw [gain_eq hI] at h1
  have e : Submodule.span K {q} = W d := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).2 hq) (by rwa [finrank_span_singleton h0])
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (e ▸ ht)
  exact ⟨c, rfl⟩

theorem exists_pair {d : M} (hI : I d = ⊥) (h2 : gain I W d ≤ 2) {p q : R} (hp : p ∈ W d) (hq : q ∈ W d)
    (h0 : p ≠ 0) (hn : ∀ c : K, c • p ≠ q) {t : R} (ht : t ∈ W d) : ∃ a b : K, a • p + b • q = t := by
  have := h.fin d
  rw [gain_eq hI] at h2
  have li := finrank_span_eq_card ((LinearIndependent.pair_iff' h0).2 hn)
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at li
  have e : Submodule.span K {p, q} = W d := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.2 (Set.pair_subset hp hq)) (by rwa [li])
  exact Submodule.mem_span_pair.1 (e ▸ ht)

/-- At a weight without free values and with one dimension gained at most, every nonzero value is a product. -/
theorem isProd_of_gain {d : M} (hI : I d = ⊥) (h1 : gain I W d ≤ 1) {t : R} (ht : t ∈ W d) (h0 : t ≠ 0) :
    IsProd W d t := by
  obtain ⟨p, hp, hq, p0⟩ : ∃ p ∈ W d, IsProd W d p ∧ p ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (h.le_of (J := ⊥) hI.le
      (fun i j hi hj e f hf g hg hm => hc _ hm ⟨i, j, hi, hj, e, f, hf, g, hg, rfl⟩) ht)
  obtain ⟨c, rfl⟩ := h.exists_smul hI h1 hp p0 ht
  obtain ⟨i, j, hi, hj, e, f, hf, g, hg, rfl⟩ := hq
  exact ⟨i, j, hi, hj, e, c • f, (W i).smul_mem c hf, g, hg, (smul_mul_assoc ..).symm⟩

/-- At a weight without free values, a space `T` of values of that weight, of dimension at least the gain, is spanned by
the products in it. -/
theorem le_of_finrank {d : M} (hI : I d = ⊥) {T J : Submodule K R} (hT : T ≤ W d)
    (hd : gain I W d ≤ finrank K T) (hp : ∀ p ∈ T, IsProd W d p → p ∈ J) : T ≤ J := by
  have := h.fin d
  have e : T = W d := Submodule.eq_of_le_of_finrank_le hT (by rwa [gain_eq hI] at hd)
  exact hT.trans (h.le_of (hI ▸ bot_le) fun i j hi hj e' f hf g hg hm =>
    hp _ (e ▸ hm) ⟨i, j, hi, hj, e', f, hf, g, hg, rfl⟩)

/-- Let a substitution kill a nonzero value of weight `d₀`, be injective on the free values of that weight, and at each
other weight be injective on them or kill all values. Then the images are `Grades` for one product fewer. -/
theorem map_save {R' : Type*} [CommRing R'] [Algebra K R'] (φ : R →ₐ[K] R') {d₀ : M} {p : R} (hp : p ∈ W d₀)
    (p0 : p ≠ 0) (hφ : φ p = 0) (h₀ : finrank K (I d₀) ≤ finrank K ((I d₀).map φ.toLinearMap))
    (hI : ∀ d, finrank K (I d) ≤ finrank K ((I d).map φ.toLinearMap) ∨ (W d).map φ.toLinearMap = ⊥) :
    ∃ j, k = j + 1 ∧ Grades (fun d => (I d).map φ.toLinearMap) (fun d => (W d).map φ.toLinearMap) j := by
  classical
  have fin := h.fin
  have le : ∀ d, gain (fun d => (I d).map φ.toLinearMap) (fun d => (W d).map φ.toLinearMap) d
      + (if d = d₀ then 1 else 0) ≤ gain I W d := fun d => by
    have h₁ := Submodule.finrank_map_le φ.toLinearMap (W d)
    simp only [gain]
    split_ifs with e
    · subst e
      have h₂ := LinearMap.finrank_range_add_finrank_ker (φ.toLinearMap.domRestrict (W d))
      have h₃ : finrank K (LinearMap.ker (φ.toLinearMap.domRestrict (W d))) ≠ 0 := fun h0 =>
        p0 (congrArg Subtype.val ((Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 h0) ⟨p, hp⟩ hφ))
      have h₄ := Submodule.finrank_mono (Submodule.map_mono (f := φ.toLinearMap) (h.le d))
      rw [LinearMap.range_domRestrict] at h₂
      omega
    · rcases hI d with h₂ | h₂
      · omega
      · have : finrank K ((W d).map φ.toLinearMap) = 0 := by rw [h₂, finrank_bot]
        omega
  have count : ∀ s : Finset M, ∑ d ∈ s, gain (fun d => (I d).map φ.toLinearMap)
      (fun d => (W d).map φ.toLinearMap) d + 1 ≤ k := fun s => by
    have h₁ := (Finset.sum_le_sum fun d _ => le d).trans (h.count (insert d₀ s))
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_insert_self ..)] at h₁
    exact (Nat.succ_le_succ (Finset.sum_le_sum_of_subset (Finset.subset_insert ..))).trans h₁
  refine ⟨k - 1, by have := count ∅; omega, fun d => Submodule.map_mono (h.le d), fun d => inferInstance,
    fun d => (Submodule.map_mono (h.span d)).trans ?_, fun s => by have := count s; omega⟩
  rw [Submodule.map_sup, Submodule.map_span]
  refine sup_le_sup_left (Submodule.span_mono ?_) _
  rintro _ ⟨_, ⟨hm, i, j, hi, hj, e, f, hf, g, hg, rfl⟩, rfl⟩
  exact ⟨⟨_, hm, rfl⟩, i, j, hi, hj, e, _, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, map_mul φ f g⟩

end Grades
end Abstract

section Bridge
variable {σ M : Type*} [AddCommMonoid M] [DecidableEq M] {w : σ → M}

/-- The members of weight `d`. -/
noncomputable def part (w : σ → M) (V : Submodule K (MvPolynomial σ K)) (d : M) :
    Submodule K (MvPolynomial σ K) := V ⊓ weightedHomogeneousSubmodule K w d

omit [DecidableEq M] in
theorem mem_part {V : Submodule K (MvPolynomial σ K)} {d : M} {t : MvPolynomial σ K} :
    t ∈ part w V d ↔ t ∈ V ∧ IsWeightedHomogeneous w t d := Iff.rfl

/-- If `V₀` has finite dimension and holds the parts of its members, and only constants have weight zero, the parts of
`V₀` and `V` are `Grades` for `k`. -/
theorem GReach.grades {V₀ V : Submodule K (MvPolynomial σ K)} {k : ℕ} (hf : Module.Finite K V₀)
    (h₀ : ∀ d, ∀ v ∈ V₀, weightedHomogeneousComponent w d v ∈ V₀)
    (hc : ∀ f : MvPolynomial σ K, IsWeightedHomogeneous w f 0 → ∃ c, f = C c) (h : GReach w V₀ k V) :
    Grades (part w V₀) (part w V) k ∧ ∀ d, ∀ v ∈ V, weightedHomogeneousComponent w d v ∈ V := by
  induction h with
  | base =>
    exact ⟨⟨fun _ => le_rfl, fun d => Submodule.finiteDimensional_of_le (S₂ := V₀) inf_le_left,
      fun _ => le_sup_left, fun s => by simp [gain]⟩, h₀⟩
  | @step k i j V f g _ mf mg hi hj ih =>
    obtain ⟨ih, comp⟩ := ih
    have const : ∀ {f g : MvPolynomial σ K}, g ∈ V → IsWeightedHomogeneous w f 0 → f * g ∈ V :=
      fun {f g} hg hf => by
        obtain ⟨c, rfl⟩ := hc f hf
        exact smul_eq_C_mul g c ▸ V.smul_mem c hg
    by_cases h0 : i = 0 ∨ j = 0
    · have : f * g ∈ V := h0.elim (fun h => const mg (h ▸ hi)) fun h => mul_comm g f ▸ const mf (h ▸ hj)
      rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 this)]
      exact ⟨⟨ih.le, ih.fin, ih.span, fun s => (ih.count s).trans k.le_succ⟩, comp⟩
    obtain ⟨hi0, hj0⟩ := not_or.1 h0
    have hp := hi.mul hj
    have mono : ∀ d, part w V d ≤ part w (V ⊔ Submodule.span K {f * g}) d := fun d =>
      inf_le_inf_right _ le_sup_left
    have new : ∀ d, part w (V ⊔ Submodule.span K {f * g}) d
        ≤ part w V d ⊔ Submodule.span K {if d = i + j then f * g else 0} := fun d t ht => by
      obtain ⟨c, v, hv, e⟩ := mem_step.1 ht.1
      have e' := congrArg (weightedHomogeneousComponent w d) e
      rw [(mem_part.1 ht).2.weightedHomogeneousComponent_same, map_add, map_smul,
        weightedHomogeneousComponent_of_mem hp, add_comm] at e'
      rw [e']
      refine Submodule.add_mem_sup ⟨comp d v hv, weightedHomogeneousComponent_isWeightedHomogeneous ..⟩
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    refine ⟨⟨fun d => (ih.le d).trans (mono d), fun d => ?_, fun d => (new d).trans (sup_le
      ((ih.span d).trans (sup_le_sup_left (Submodule.span_mono ?_) _)) ?_), fun s => ?_⟩, fun d y hy => ?_⟩
    · have := ih.fin d
      exact Submodule.finiteDimensional_of_le (new d)
    · rintro p ⟨hm, a, b, ha, hb, e, f', hf', g', hg', rfl⟩
      exact ⟨mono d hm, a, b, ha, hb, e, f', mono a hf', g', mono b hg', rfl⟩
    · split_ifs with e
      · subst e
        exact le_sup_of_le_right (Submodule.span_mono (Set.singleton_subset_iff.2
          ⟨⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), hp⟩,
            i, j, hi0, hj0, rfl, f, mono i ⟨mf, hi⟩, g, mono j ⟨mg, hj⟩, rfl⟩))
      · simp
    · have one : ∀ d, gain (part w V₀) (part w (V ⊔ Submodule.span K {f * g})) d
          ≤ gain (part w V₀) (part w V) d + if d = i + j then 1 else 0 := fun d => by
        have := ih.fin d
        have h₁ := Submodule.finrank_mono (new d)
        have h₂ := Submodule.finrank_add_le_finrank_add_finrank (part w V d)
          (Submodule.span K {if d = i + j then f * g else 0})
        have h₃ : finrank K (Submodule.span K {if d = i + j then f * g else 0}) ≤ if d = i + j then 1 else 0 := by
          by_cases e : d = i + j
          · rw [if_pos e, if_pos e]
            simpa using finrank_span_le_card (R := K) ({f * g} : Set (MvPolynomial σ K))
          · rw [if_neg e, if_neg e, Submodule.span_zero_singleton, finrank_bot]
        unfold gain
        omega
      refine (Finset.sum_le_sum fun d _ => one d).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      have := ih.count s
      split_ifs <;> omega
    · obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hy
      rw [map_add, map_smul, weightedHomogeneousComponent_of_mem hp]
      split_ifs
      · exact mem_step.2 ⟨c, _, comp d v hv, rfl⟩
      · exact mem_step.2 ⟨0, _, comp d v hv, by simp⟩

theorem component_mem_span {ι : Type*} {e : ι → MvPolynomial σ K} {γ : ι → M}
    (he : ∀ i, IsWeightedHomogeneous w (e i) (γ i)) (d : M) {v : MvPolynomial σ K}
    (hv : v ∈ Submodule.span K (Set.range e)) :
    weightedHomogeneousComponent w d v ∈ Submodule.span K (e '' {i | γ i = d}) := by
  induction hv using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    rw [weightedHomogeneousComponent_of_mem (he i)]
    split_ifs with h
    · exact Submodule.subset_span ⟨i, h.symm, rfl⟩
    · exact zero_mem _
  | zero => simp
  | add f g _ _ hf hg => exact map_add (weightedHomogeneousComponent w d) f g ▸ add_mem hf hg
  | smul c f _ hf => exact map_smul (weightedHomogeneousComponent w d) c f ▸ Submodule.smul_mem _ c hf

omit [DecidableEq M] in
theorem homogeneous_aeval' {τ : Type*} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ i, IsWeightedHomogeneous w' (g i) (w i)) {f : MvPolynomial σ K} {d : M}
    (h : IsWeightedHomogeneous w f d) : IsWeightedHomogeneous w' (aeval g f) d := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add p q _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial s r hs =>
    rw [aeval_monomial, ← hs, Finsupp.weight_apply]
    exact (IsWeightedHomogeneous.prod _ _ _ fun i _ => (hg i).pow _).C_mul r

end Bridge

section Natural
variable {R : Type*} [CommRing R] [Algebra K R]

/-- The dimensions gained below a weight. -/
noncomputable def below (I W : ℕ → Submodule K R) (d : ℕ) : ℕ := ∑ e ∈ Finset.range d, gain I W e

variable {I W : ℕ → Submodule K R} {k : ℕ}

theorem below_succ (d : ℕ) : below I W (d + 1) = below I W d + gain I W d := Finset.sum_range_succ ..

theorem below_mono {d e : ℕ} (h : d ≤ e) : below I W d ≤ below I W e :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem below_add {d e : ℕ} (h : d < e) : below I W d + gain I W d ≤ below I W e :=
  below_succ (I := I) (W := W) d ▸ below_mono h

theorem below_add₂ {c d e f : ℕ} (h₀ : c ≤ d) (h₁ : d < e) (h₂ : e < f) :
    below I W c + gain I W d + gain I W e ≤ below I W f := by
  have := below_mono (I := I) (W := W) h₀
  have := below_add (I := I) (W := W) h₁
  have := below_add (I := I) (W := W) h₂
  omega

namespace Grades
variable (h : Grades I W k)
include h

theorem below_le (d : ℕ) : below I W d ≤ k := h.count _

/-- If nothing free has weight above `m` but a nonzero value does, a dimension is gained at a weight of at most `2 m`: the
first product has two free factors. -/
theorem first {m : ℕ} (hI : ∀ e, m < e → I e = ⊥) {d : ℕ} (hd : m < d) {t : R} (ht : t ∈ W d) (h0 : t ≠ 0) :
    1 ≤ below I W (2 * m + 1) := by
  by_contra hc
  refine h0 ((?_ : ∀ d, m < d → W d ≤ ⊥) d hd ht)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    by_cases h2 : d ≤ 2 * m
    · have := below_add (I := I) (W := W) (show d < 2 * m + 1 by omega)
      rw [h.eq_of_gain (by omega), hI d hd]
    refine h.le_of (hI d hd).le fun i j hi hj e f hf g hg _ => ?_
    rcases lt_or_ge m i with hm | hm
    · simp [(Submodule.mem_bot K).1 (ih i (by omega) hm hf)]
    · simp [(Submodule.mem_bot K).1 (ih j (by omega) (by omega) hg)]

/-- Let nothing free have weight `θ` or more, and `2 θ ≤ d + 1`, so that a product of weight `d` has a factor of weight `θ`
or more. If one dimension at most is gained from `θ` up to `d - 1`, every nonzero value of weight `d` is a product. -/
theorem isProd_of_below {θ d : ℕ} (hI : ∀ e, θ ≤ e → I e = ⊥) (hθ : 2 * θ ≤ d + 1) (hd : θ ≤ d)
    (h1 : below I W d ≤ below I W θ + 1) {t : R} (ht : t ∈ W d) (h0 : t ≠ 0) : IsProd W d t := by
  have big : ∀ {J : Submodule K R}, (∀ i j, i ≠ 0 → j ≠ 0 → i + j = d → θ ≤ i → ∀ f ∈ W i, f ≠ 0 →
      ∀ g ∈ W j, f * g ∈ J) → W d ≤ J := fun {J} H => h.le_of (hI d hd ▸ bot_le)
    fun i j hi hj e f hf g hg _ => by
      by_cases f0 : f = 0
      · simp [f0]
      by_cases g0 : g = 0
      · simp [g0]
      rcases le_or_gt θ i with hm | hm
      · exact H i j hi hj e hm f hf f0 g hg
      · exact mul_comm g f ▸ H j i hj hi (by omega) (by omega) g hg g0 f hf
  obtain ⟨e, he, hed, e0, q, hq, q0⟩ : ∃ e, θ ≤ e ∧ e < d ∧ e ≠ 0 ∧ ∃ q ∈ W e, q ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (big (J := ⊥) (fun i j hi hj e hm f hf f0 _ _ => absurd (hc i hm (by omega) hi f hf) f0) ht)
  have ge := h.gain_pos (hI e he) hq q0
  obtain ⟨v, hv, rfl⟩ := big (J := (W (d - e)).map (LinearMap.mulLeft K q)) (fun i j hi hj e' hm f hf f0 g hg => by
    have gi := h.gain_pos (hI i hm) hf f0
    obtain rfl : i = e := by
      rcases lt_trichotomy i e with hl | hl | hl
      · have := below_add₂ (I := I) (W := W) hm hl hed
        omega
      · exact hl
      · have := below_add₂ (I := I) (W := W) he hl (show i < d by omega)
        omega
    have := below_mono (I := I) (W := W) he
    have := below_add (I := I) (W := W) hed
    obtain ⟨c, rfl⟩ := h.exists_smul (hI i hm) (by omega) hq q0 hf
    exact ⟨c • g, (W _).smul_mem c (by rwa [show d - i = j by omega]), by simp⟩) ht
  exact ⟨e, d - e, e0, by omega, by omega, q, hq, v, hv, rfl⟩

omit h in
/-- Among the nonzero values that a prime divides, one of least weight is no product. -/
theorem exists_least {T : R} (hT : Prime T) {d : ℕ} {t : R} (ht : t ∈ W d) (h0 : t ≠ 0) (hd : T ∣ t) :
    ∃ d₀ ≤ d, (∃ t₀ ∈ W d₀, t₀ ≠ 0 ∧ T ∣ t₀ ∧ ¬IsProd W d₀ t₀) ∧ ∀ e < d₀, ∀ v ∈ W e, T ∣ v → v = 0 := by
  classical
  have ex : ∃ d, ∃ t ∈ W d, t ≠ 0 ∧ T ∣ t := ⟨d, t, ht, h0, hd⟩
  have min : ∀ e < Nat.find ex, ∀ v ∈ W e, T ∣ v → v = 0 := fun e he v hv hd => by
    by_contra v0
    exact Nat.find_min ex he ⟨v, hv, v0, hd⟩
  obtain ⟨t₀, h₁, h₂, h₃⟩ := Nat.find_spec ex
  refine ⟨_, Nat.find_min' ex ⟨t, ht, h0, hd⟩, ⟨t₀, h₁, h₂, h₃, ?_⟩, min⟩
  rintro ⟨i, j, hi, hj, e, f, hf, g, hg, rfl⟩
  rcases hT.dvd_or_dvd h₃ with h | h
  · exact h₂ (by rw [min i (by omega) f hf h, zero_mul])
  · exact h₂ (by rw [min j (by omega) g hg h, mul_zero])

end Grades
end Natural

section Top
variable {σ : Type*} {w : σ → ℕ}

/-- The grading by weight, as a homomorphism to polynomials in one variable. -/
noncomputable def grade (w : σ → ℕ) : MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X ^ w i

theorem coeff_grade (f : MvPolynomial σ K) (d : ℕ) :
    (grade w f).coeff d = weightedHomogeneousComponent w d f := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Polynomial.coeff_add, hp, hq]
  | monomial s c =>
    have e : grade w (monomial s c) = Polynomial.C (monomial s c) * Polynomial.X ^ Finsupp.weight w s := by
      rw [grade, aeval_monomial, monomial_eq, Finsupp.weight_apply, Finsupp.prod, Finsupp.prod, Finsupp.sum,
        ← Finset.prod_pow_eq_pow_sum, map_mul, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, map_pow, ← pow_mul, smul_eq_mul, mul_comm (w i)]
    rw [e, Polynomial.coeff_C_mul_X_pow,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w s c rfl)]

theorem grade_of_homogeneous {f : MvPolynomial σ K} {d : ℕ} (h : IsWeightedHomogeneous w f d) :
    grade w f = Polynomial.C f * Polynomial.X ^ d := by
  ext1 e
  rw [coeff_grade, Polynomial.coeff_C_mul_X_pow, weightedHomogeneousComponent_of_mem h]

theorem grade_ne_zero {f : MvPolynomial σ K} (h : f ≠ 0) : grade w f ≠ 0 := fun h0 => h (by
  have : ((Polynomial.aeval (1 : MvPolynomial σ K)).restrictScalars K).comp (grade w)
      = AlgHom.id K (MvPolynomial σ K) := by
    ext1 i
    simp [grade]
  rw [← AlgHom.id_apply (R := K) f, ← this, AlgHom.comp_apply, h0, map_zero])

theorem homogeneous_top (f : MvPolynomial σ K) :
    IsWeightedHomogeneous w (grade w f).leadingCoeff (grade w f).natDegree := by
  rw [Polynomial.leadingCoeff, coeff_grade]
  exact weightedHomogeneousComponent_isWeightedHomogeneous ..

/-- The cofactor of a homogeneous divisor of a nonzero homogeneous polynomial is homogeneous. -/
theorem homogeneous_cofactor {T q : MvPolynomial σ K} {e d : ℕ} (hT : IsWeightedHomogeneous w T e)
    (h : IsWeightedHomogeneous w (T * q) d) (h0 : T * q ≠ 0) :
    e ≤ d ∧ IsWeightedHomogeneous w q (d - e) := by
  have T0 := left_ne_zero_of_mul h0
  have q0 := grade_ne_zero (w := w) (right_ne_zero_of_mul h0)
  have e₁ := grade_of_homogeneous h
  rw [map_mul, grade_of_homogeneous hT] at e₁
  have e₂ := congrArg Polynomial.natDegree e₁
  have e₃ := congrArg Polynomial.leadingCoeff e₁
  rw [Polynomial.natDegree_mul (by simpa using T0) q0, Polynomial.natDegree_C_mul_X_pow _ _ T0,
    Polynomial.natDegree_C_mul_X_pow _ _ h0] at e₂
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C_mul_X_pow,
    Polynomial.leadingCoeff_C_mul_X_pow] at e₃
  have := homogeneous_top (w := w) q
  rw [mul_left_cancel₀ T0 e₃, show (grade w q).natDegree = d - e by omega] at this
  exact ⟨by omega, this⟩

/-- A factor of a nonzero homogeneous polynomial is homogeneous. -/
theorem homogeneous_of_mul {f g : MvPolynomial σ K} {d : ℕ} (h : IsWeightedHomogeneous w (f * g) d)
    (h0 : f * g ≠ 0) : ∃ i, IsWeightedHomogeneous w f i := by
  have f0 := grade_ne_zero (w := w) (left_ne_zero_of_mul h0)
  have g0 := grade_ne_zero (w := w) (right_ne_zero_of_mul h0)
  have e := grade_of_homogeneous h
  rw [map_mul, Polynomial.C_mul_X_pow_eq_monomial] at e
  have e₁ := congrArg Polynomial.natDegree e
  have e₂ := congrArg Polynomial.natTrailingDegree e
  rw [Polynomial.natDegree_mul f0 g0, Polynomial.natDegree_monomial_eq _ h0] at e₁
  rw [Polynomial.natTrailingDegree_mul f0 g0, Polynomial.natTrailingDegree_monomial h0] at e₂
  have := Polynomial.natTrailingDegree_le_natDegree (grade w f)
  have := Polynomial.natTrailingDegree_le_natDegree (grade w g)
  refine ⟨(grade w f).natDegree, fun s hs => ?_⟩
  have hc : (grade w f).coeff (Finsupp.weight w s) ≠ 0 := fun h => hs (by
    rw [coeff_grade] at h
    simpa [coeff_weightedHomogeneousComponent] using congrArg (·.coeff s) h)
  have := Polynomial.le_natDegree_of_ne_zero hc
  have := Polynomial.natTrailingDegree_le_of_ne_zero hc
  omega

theorem eq_C_of_weight_zero (hw : ∀ i, w i ≠ 0) {f : MvPolynomial σ K} (h : IsWeightedHomogeneous w f 0) :
    ∃ c, f = C c :=
  ⟨_, by rw [← weightedHomogeneousComponent_zero _ hw, h.weightedHomogeneousComponent_same]⟩

theorem smul_of_C_pow {V : Submodule K (MvPolynomial σ K)} {c : K} (hc : (C c : MvPolynomial σ K) ≠ 0)
    {i : ℕ} {T : MvPolynomial σ K} (h : C c ^ i * T ∈ V) : T ∈ V := by
  rwa [← map_pow, ← smul_eq_C_mul, Submodule.smul_mem_iff _ (pow_ne_zero i (C_ne_zero.1 hc))] at h

theorem weight_le_of_dvd {T t : MvPolynomial σ K} {e d : ℕ} (hT : IsWeightedHomogeneous w T e)
    (h : IsWeightedHomogeneous w t d) (h0 : t ≠ 0) (hd : T ∣ t) : e ≤ d := by
  obtain ⟨q, rfl⟩ := hd
  exact (homogeneous_cofactor hT h h0).1

theorem eq_smul_of_dvd (hw : ∀ i, w i ≠ 0) {T t : MvPolynomial σ K} {e : ℕ} (hT : IsWeightedHomogeneous w T e)
    (h : IsWeightedHomogeneous w t e) (h0 : t ≠ 0) (hd : T ∣ t) : ∃ c : K, c ≠ 0 ∧ t = c • T := by
  obtain ⟨q, rfl⟩ := hd
  obtain ⟨c, rfl⟩ := eq_C_of_weight_zero hw (Nat.sub_self e ▸ (homogeneous_cofactor hT h h0).2)
  exact ⟨c, by rintro rfl; simp at h0, by rw [smul_eq_C_mul, mul_comm]⟩

/-- In a homogeneous program a scale `u ≠ 0` of homogeneous targets may be replaced by a homogeneous `v ≠ 0` (in the
proof, the part of `u` of highest weight). -/
theorem HReach.top {k : ℕ} {V : Submodule K (MvPolynomial σ K)} (h : HReach w k V) {u : MvPolynomial σ K}
    (hu : u ≠ 0) : ∃ v d, v ≠ 0 ∧ IsWeightedHomogeneous w v d ∧
      ∀ i T e, IsWeightedHomogeneous w T e → u ^ i * T ∈ V → v ^ i * T ∈ V := by
  refine ⟨_, _, Polynomial.leadingCoeff_ne_zero.2 (grade_ne_zero hu), homogeneous_top u, fun i T e hT hm => ?_⟩
  have := h.component_mem (grade w (u ^ i * T)).natDegree _ hm
  rwa [← coeff_grade, ← Polynomial.leadingCoeff, map_mul, map_pow, grade_of_homogeneous hT,
    Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_C_mul_X_pow] at this

theorem HReach.grades [Finite σ] (hw : ∀ i, w i ≠ 0) {k : ℕ} {V : Submodule K (MvPolynomial σ K)}
    (h : HReach w k V) : Grades (part w (inputs K σ)) (part w V) k :=
  (h.gReach.grades (Module.Finite.span_of_finite K ((Set.finite_range _).insert _))
    (fun d _ hv => (component_mem_inputs hv d).1) fun _ => eq_C_of_weight_zero hw).1

theorem part_inputs_le {d : ℕ} (hd : d ≠ 0) :
    part w (inputs K σ) d ≤ Submodule.span K (X '' {i | w i = d}) := fun _ hv =>
  mem_span_of_mem_inputs hv.1 hv.2 hd

theorem part_inputs_eq_bot {d : ℕ} (hd : d ≠ 0) (h : ∀ i, w i ≠ d) : part w (inputs K σ) d = ⊥ :=
  le_bot_iff.1 ((part_inputs_le hd).trans (by
    rw [Set.eq_empty_of_forall_notMem (s := {i | w i = d}) h, Set.image_empty, Submodule.span_empty]))

end Top

end NistP.LowerBound
