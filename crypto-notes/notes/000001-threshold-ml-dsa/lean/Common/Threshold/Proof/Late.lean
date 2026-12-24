import Common.Threshold.Statement.Late
import Common.Threshold.Proof.Serve
/-! # Proof that a label fixed first hides the secret, with facts on the oracle and the search -/
noncomputable section
namespace Common.Threshold.Late
open Classical Finset Function Common Common.Threshold.Witness

variable {p k : ℕ} [NeZero p]

/-- The toy's oracle is `Env.random` with uniform values. -/
theorem oracle_eq : oracle p k = Env.random fun _ => unif (Value p k) := by
  unfold oracle Env.random host; congr 1
  funext x T
  cases h : T x with
  | some v => rfl
  | none =>
    dsimp only
    congr 1; funext v; congr 2; exact Subsingleton.elim _ _
omit [NeZero p] in
theorem search_calls : ∀ (n i : ℕ), (search (p := p) (k := k) n i).Calls (fun _ => true) n
  | 0, _ => trivial
  | n + 1, i => ⟨by simp, fun a => by
      show (if a = 0 then pure i else search n (i + 1)).Calls _ (n + 1 - 1)
      split_ifs
      · trivial
      · exact search_calls n (i + 1)⟩

/-- The uniform distribution does not move under a bijection. -/
theorem unif_bind_equiv {α β : Type} [Fintype α] [Nonempty α] (e : α ≃ α) (f : α → PMF β) :
    (PMF.uniformOfFintype α).bind f = (PMF.uniformOfFintype α).bind (f ∘ e) := by
  ext b; simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Function.comp_apply]
  exact (e.tsum_eq fun a => (Fintype.card α : ENNReal)⁻¹ * f a b).symm

/-- For a nonzero value, the masked message has a distribution that does not depend on the secret. -/
theorem masked_free [Fact p.Prime] (a : Value p k) (ha : a ≠ 0) (x₀ x₁ : ZMod p) :
    ((PMF.uniformOfFintype (Value p k)).bind fun r => PMF.pure (a, x₀ + dot a r)) =
      (PMF.uniformOfFintype (Value p k)).bind fun r => PMF.pure (a, x₁ + dot a r) := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by by_contra h; push Not at h; exact ha (funext h)
  let s : Value p k := Pi.single i ((x₁ - x₀) / a i)
  rw [unif_bind_equiv (Equiv.addRight s)]
  congr 1; funext r
  simp only [Function.comp_apply, Equiv.coe_addRight, dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 2
  have : ∑ j, a j * s j = x₁ - x₀ := by
    rw [Finset.sum_eq_single i]
    · simp only [s, Pi.single_eq_same]; field_simp
    · intro j _ hj; simp [s, Pi.single_eq_of_ne hj]
    · simp
  rw [this]; ring

theorem om_le_one {α : Type} (q : PMF α) (s : Set α) : q.toOuterMeasure s ≤ 1 := by
  rw [← (PMF.toOuterMeasure_apply_eq_one_iff q Set.univ).mpr (Set.subset_univ _)]
  exact MeasureTheory.measure_mono (Set.subset_univ _)

theorem hides : Hides := by
  intro p k _ x₀ x₁ view E
  set u := PMF.uniformOfFintype (Value p k) with hu
  let f (x : ZMod p) (a : Value p k) : ENNReal := (u.bind fun r => PMF.pure (a, x + dot a r)).toOuterMeasure E
  have hv : ∀ x, (view x).toOuterMeasure E = ∑ a, u a * f x a := by
    intro x
    show (u.bind fun a => u.bind fun r => PMF.pure (a, x + dot a r)).toOuterMeasure E = _
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
  have hA : (view x₀).toOuterMeasure E ≤ (view x₁).toOuterMeasure E + u 0 := by
    rw [hv, hv, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Value p k)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Value p k))]
    have hrest : ∑ a ∈ Finset.univ.erase 0, u a * f x₀ a = ∑ a ∈ Finset.univ.erase 0, u a * f x₁ a :=
      Finset.sum_congr rfl fun a ha => by simp only [f]; rw [hu, masked_free a (Finset.ne_of_mem_erase ha) x₀ x₁]
    rw [hrest, add_comm (u 0 * f x₁ 0 + _) (u 0), ← add_assoc]
    gcongr
    calc u 0 * f x₀ 0 ≤ u 0 * 1 := by gcongr; exact om_le_one _ _
      _ ≤ u 0 + u 0 * f x₁ 0 := by rw [mul_one]; exact le_self_add
  have hu0 : (u 0).toReal = (p : ℝ)⁻¹ ^ k := by
    rw [hu, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp [Value, ZMod.card, inv_pow]
  have hfin : (view x₁).toOuterMeasure E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [← (PMF.toOuterMeasure_apply_eq_one_iff (view x₁) Set.univ).mpr (Set.subset_univ _)]
    exact MeasureTheory.measure_mono (Set.subset_univ _))
  have hu_fin : u 0 ≠ ⊤ := PMF.apply_ne_top _ _
  rw [← hu0, sub_le_iff_le_add, add_comm (u 0).toReal, ← ENNReal.toReal_add hfin hu_fin]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, hu_fin⟩) hA
end Common.Threshold.Late
