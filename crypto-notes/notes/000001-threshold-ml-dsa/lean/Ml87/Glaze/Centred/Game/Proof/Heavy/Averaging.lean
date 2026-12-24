import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Stewart
-- A copy of `Glaze.Centred.Game.Proof.Heavy.Averaging` at the constants of ML-DSA-87.
/-! # Averages over the isometries that fix a set -/
noncomputable section
namespace Glaze.Game.Heavy.Orbit
open MeasureTheory ProbabilityTheory Real Classical Pingo.Scores
open scoped ENNReal RealInnerProductSpace
variable {n : ℕ}

abbrev Isom (n : ℕ) := Vec n ≃ₗᵢ[ℝ] Vec n
/-- The map fixes each point of `S`. -/
def Pins (S : Set (Vec n)) (Q : Isom n) : Prop := ∀ s ∈ S, Q s = s

theorem Pins.trans {S : Set (Vec n)} {Q R : Isom n} (h : Pins S Q) (h' : Pins S R) : Pins S (Q.trans R) := fun s hs => by
  rw [LinearIsometryEquiv.trans_apply, h s hs, h' s hs]

theorem exists_pins {S : Set (Vec n)} {x x' : Vec n} (hn : ‖x‖ = ‖x'‖) (hi : ∀ s ∈ S, ⟪x, s⟫ = ⟪x', s⟫) :
    ∃ Q, Pins S Q ∧ Q x = x' :=
  ⟨Twist.house (x - x'), fun s hs => Twist.house_of_inner (by rw [inner_sub_left, hi s hs, sub_self]), Submodule.reflection_sub hn⟩

/-- Two reflections move a pair to any pair with the same norms and inner products. -/
theorem exists_pins₂ {S : Set (Vec n)} {x x' y y' : Vec n} (hx : ‖x‖ = ‖x'‖) (hy : ‖y‖ = ‖y'‖) (hxy : ⟪y, x⟫ = ⟪y', x'⟫)
    (ix : ∀ s ∈ S, ⟪x, s⟫ = ⟪x', s⟫) (iy : ∀ s ∈ S, ⟪y, s⟫ = ⟪y', s⟫) : ∃ Q, Pins S Q ∧ Q x = x' ∧ Q y = y' := by
  obtain ⟨Q, hQ, e⟩ := exists_pins hx ix
  obtain ⟨R, hR, e'⟩ := exists_pins (S := insert x' S) (x := Q y) (x' := y') (by rw [Q.norm_map, hy]) fun s hs => by
    rcases hs with rfl | hs
    · rw [← hxy, ← e, Q.inner_map_map]
    · rw [← iy s hs, ← Q.inner_map_map y s, hQ s hs]
  exact ⟨Q.trans R, hQ.trans fun s hs => hR s (.inr hs), by rw [LinearIsometryEquiv.trans_apply, e, hR _ (.inl rfl)], e'⟩

/-- The unitary operators that fix each point of `S`. -/
def fixer (S : Set (Vec n)) : Subgroup (Witness.Rot n) where
  carrier := {U | Pins S (Unitary.linearIsometryEquiv U)}
  mul_mem' {U V} hU hV := by rw [Set.mem_ofPred_eq, map_mul]; exact hV.trans hU
  one_mem' s _ := by rw [map_one]; rfl
  inv_mem' {U} hU s hs := by
    rw [map_inv]; conv_lhs => rw [← hU s hs]
    exact (Unitary.linearIsometryEquiv U).symm_apply_apply s

instance (S : Set (Vec n)) : CompactSpace (fixer S) := by
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  have : (fixer S : Set (Witness.Rot n)) = ⋂ s ∈ S, {U : Witness.Rot n | (U : Vec n →L[ℝ] Vec n) s = s} := by
    ext U; simp only [Set.mem_iInter]; rfl
  rw [this]
  exact isClosed_biInter fun s _ => isClosed_eq (continuous_subtype_val.clm_apply continuous_const) continuous_const

/-- Two invariant measures are equal if they agree on all invariant tests. -/
theorem eq_of_invariant {X : Type} [MeasurableSpace X] (S : Set (Vec n)) (act : Isom n → X → X)
    (hm : Measurable fun p : Witness.Rot n × X => act (Unitary.linearIsometryEquiv p.1) p.2)
    (hmul : ∀ Q R x, Pins S Q → Pins S R → act (Q.trans R) x = act R (act Q x)) {μ μ' : Measure X} [SFinite μ] [SFinite μ']
    (inv : ∀ Q, Pins S Q → μ.map (act Q) = μ) (inv' : ∀ Q, Pins S Q → μ'.map (act Q) = μ')
    (h : ∀ φ : X → ℝ≥0∞, Measurable φ → (∀ Q x, Pins S Q → φ (act Q x) = φ x) → ∫⁻ x, φ x ∂μ = ∫⁻ x, φ x ∂μ') : μ = μ' := by
  let τ : Measure (fixer S) := (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (fixer S))).inv
  have : IsProbabilityMeasure τ := ⟨by
    rw [Measure.inv_apply, Set.inv_univ]
    simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (fixer S)))⟩
  let rot (U : fixer S) : Isom n := Unitary.linearIsometryEquiv U.1
  have mr : Measurable fun p : fixer S × X => act (rot p.1) p.2 :=
    hm.comp (f := fun p : fixer S × X => (p.1.1, p.2)) ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have avg (ν : Measure X) [SFinite ν] (hν : ∀ Q, Pins S Q → ν.map (act Q) = ν) :
      ∫⁻ x, f x ∂ν = ∫⁻ x, ∫⁻ U, f (act (rot U) x) ∂τ ∂ν := by
    have : ∀ U, ∫⁻ x, f (act (rot U) x) ∂ν = ∫⁻ x, f x ∂ν := fun U => by
      have m : Measurable (act (rot U)) := mr.comp (f := fun x => (U, x)) measurable_prodMk_left
      rw [← lintegral_map hf m, hν _ U.2]
    rw [← lintegral_lintegral_swap (f := fun U x => f (act (rot U) x)) (hf.comp mr).aemeasurable]
    simp [this]
  rw [avg μ inv, avg μ' inv']
  refine h _ (hf.comp mr).lintegral_prod_left' fun Q x hQ => ?_
  let V : fixer S := ⟨Unitary.linearIsometryEquiv.symm Q, by
    change Pins S _; rwa [MulEquiv.apply_symm_apply]⟩
  have e (U : fixer S) : rot (U * V) = Q.trans (rot U) := by
    simp only [rot, V, Subgroup.coe_mul]; rw [map_mul, MulEquiv.apply_symm_apply]; rfl
  rw [← lintegral_mul_right_eq_self (fun U => f (act (rot U) x)) V]
  exact lintegral_congr fun U => by rw [e, hmul _ _ _ hQ U.2]

/-- Two invariant measures are equal if some coupling of them almost always stays in one orbit. -/
theorem eq_of_orbit {X L : Type} [MeasurableSpace X] [MeasurableSpace L] (S : Set (Vec n)) (act : Isom n → X → X)
    (hm : Measurable fun p : Witness.Rot n × X => act (Unitary.linearIsometryEquiv p.1) p.2)
    (hmul : ∀ Q R x, Pins S Q → Pins S R → act (Q.trans R) x = act R (act Q x)) {μ μ' : Measure X} [SFinite μ] [SFinite μ']
    (inv : ∀ Q, Pins S Q → μ.map (act Q) = μ) (inv' : ∀ Q, Pins S Q → μ'.map (act Q) = μ') {Λ : Measure L} {f f' : L → X}
    (hf : MeasurePreserving f Λ μ) (hf' : MeasurePreserving f' Λ μ') (h : ∀ᵐ l ∂Λ, ∃ Q, Pins S Q ∧ act Q (f' l) = f l) : μ = μ' :=
  eq_of_invariant S act hm hmul inv inv' fun φ hφ hi => by
    rw [← hf.lintegral_comp hφ, ← hf'.lintegral_comp hφ]
    exact lintegral_congr_ae (h.mono fun l ⟨Q, hQ, e⟩ => by simp only [← e, hi Q _ hQ])

end Glaze.Game.Heavy.Orbit
