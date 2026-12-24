import Graupel.Seeded.Proof.Points
/-! # No cheaper seeded noise -/
noncomputable section
namespace Graupel.Seeded
open Classical Finset Polynomial MeasureTheory ProbabilityTheory
variable {N M e n : ℕ}

theorem abs_form_le [NeZero M] (u : Fin n → ℝ) (c : Fin n → (ZMod M)[X]) : |form u c| ≤ ∑ a, |u a| * M := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h := (ZMod.natAbs_valMinAbs_le (valueAt c 0 a)).trans (Nat.div_le_self M 2)
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

/-- The variance of a sum of some of the independent terms is the sum of their variances. -/
theorem variance_terms {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {b : ℝ}
    (hm : ∀ k, Measurable (X k)) (hb : ∀ k ω, |X k ω| ≤ b) (hi : iIndepFun X μ) (s : Finset ι) :
    Var[fun ω => ∑ k ∈ s, X k ω; μ] = ∑ k ∈ s, Var[X k; μ] := by
  rw [← IndepFun.variance_sum (fun k _ => MemLp.of_bound (hm k).aestronglyMeasurable b (.of_forall (hb k)))
    fun _ _ _ _ h => hi.indepFun h]
  congr 1
  funext ω
  simp

theorem noCheaperNoise : NoCheaperNoise := by
  intro N M e f n _ Ω ι _ μ _ _ c lack u v hM hc hm hi hv
  have split := variance_terms hm (fun k ω => abs_form_le u (c k ω)) hi
  simp only [split] at hv ⊢
  -- A term is hidden from at most C(e, f) sets, or it is zero.
  have each : ∀ k, (#{C ∈ powersetCard f (univ : Finset (Fin N)) | C ⊆ lack k} : ℝ) * Var[fun ω => form u (c k ω); μ] ≤
      e.choose f * Var[fun ω => form u (c k ω); μ] := fun k => by
    by_cases hk : #(lack k) ≤ e
    · refine mul_le_mul_of_nonneg_right ?_ (variance_nonneg _ _)
      have : {C ∈ powersetCard f (univ : Finset (Fin N)) | C ⊆ lack k} = powersetCard f (lack k) := by
        ext C; simp [mem_powersetCard, and_comm]
      rw [this, card_powersetCard]
      exact_mod_cast Nat.choose_le_choose f hk
    · have : (fun ω => form u (c k ω)) = 0 := funext fun ω => by
        have : c k ω = 0 := funext fun a =>
          hM.eq_of_places (hc k ω a).1 (by simp) (lack k) (by omega) fun i hi => by simpa using (hc k ω a).2 i hi
        simp [this, form, valueAt]
      simp [this]
  calc v * N.choose f = ∑ _C ∈ powersetCard f (univ : Finset (Fin N)), v := by simp [mul_comm]
    _ ≤ ∑ C ∈ powersetCard f univ, ∑ k with C ⊆ lack k, Var[fun ω => form u (c k ω); μ] :=
        sum_le_sum fun C hC => hv C (mem_powersetCard.1 hC).2
    _ = ∑ k, ∑ C ∈ powersetCard f univ with C ⊆ lack k, Var[fun ω => form u (c k ω); μ] :=
        sum_comm' fun C k => by simp
    _ ≤ ∑ k, e.choose f * Var[fun ω => form u (c k ω); μ] := sum_le_sum fun k _ => by
        rw [sum_const, nsmul_eq_mul]; exact each k
    _ = _ := by rw [mul_sum]
end Graupel.Seeded
