import LowerBounds.Rounds.Statement.Prepared
import LowerBounds.Rounds.Proof.Level
/-! Many prepared commitments: list a uniform one. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

section
variable {Ω V M W Y C Z : Type} {K' : ℕ} (S : Scheme Ω (V × (Fin K' → W)) M W Y C Z)

/-- The lister that names the drawn commitment. -/
def preparedLister : Lister (S.withIndex K') 1 1 where
  prog := prepared
  calls _ _ _ := by simp [prepared, Tree.tr]
  size _ _ _ := by simp [prepared, Tree.run]
  queried _ _ R e he := by
    simp only [prepared, Tree.run, List.mem_singleton] at he
    subst he
    simp [prepared, Tree.tr]

theorem ends_prepared [Fintype Ω] [Fintype W] [Fintype Y] (hK : 0 < K') (ν : M) :
    pr (fun x : Ω × (W → Y) => ∃ i, (S.fmt (S.view x.1)).Lands x.2 (S.session x.1 ν x.2) ((S.view x.1).2 i)) / K' ≤
      ends (preparedLister S) (plainAt (C := C) (Z := Z)) ν := by
  have hK' : (0 : ℝ) < K' := by exact_mod_cast hK
  calc _ ≤ pr fun x : (Ω × Fin K') × (W → Y) =>
        (S.fmt (S.view x.1.1)).Lands x.2 (S.session x.1.1 ν x.2) ((S.view x.1.1).2 x.1.2) := by
        rw [pr_eq, pr_eq, avg_prod, avg_prod (α := Ω × Fin K'), avg_prod (α := Ω), div_eq_mul_inv, ← avg_mul_right]
        refine avg_mono fun ω => ?_
        rw [avg_comm, ← avg_mul_right]
        refine avg_mono fun R => ?_
        rw [avg, Fintype.card_fin, ← div_eq_mul_inv]
        refine div_le_div_of_nonneg_right ?_ hK'.le
        simpa using ind_exists_le univ fun i : Fin K' => (S.fmt (S.view ω)).Lands R (S.session ω ν R) ((S.view ω).2 i)
    _ ≤ _ := by
        unfold ends
        refine pr_mono ?_
        intro x hx
        refine ⟨(S.view x.1.1).2 x.1.2, hx, ?_, ?_⟩
        · obtain ⟨z, ho, hc⟩ := hx
          exact ⟨(), _, z, ho, by simp [plainAt, Scheme.withIndex], by simpa [plainAt, Scheme.withIndex] using hc⟩
        · simp [preparedLister, prepared, Tree.run, Scheme.withIndex]
end

theorem many_prepared_proof : ManyPrepared := by
  intro Ω V M W Y C Z _ _ _ _ _ _ K' Q S p B m m' μ μ' hinj hB hK hQ hp hσ hbits
  have hK' : (0 : ℝ) < K' := by exact_mod_cast hK
  have : Nonempty (Fin K') := ⟨⟨0, hK⟩⟩
  have hi : (m : ℝ) * (p / K') ≤ ∑ j, ends (preparedLister S) (plainAt (C := C) (Z := Z)) (μ j) :=
    calc (m : ℝ) * (p / K') = ∑ _j : Fin m, p / K' := by simp
      _ ≤ _ := sum_le_sum fun j _ => (div_le_div_of_nonneg_right (hσ (μ j)) hK'.le).trans (ends_prepared S hK (μ j))
  have hl := levels_proof.1 _ _ M W Y C Z Unit (S.withIndex K') 1 1 Q (preparedLister S) plainAt (p / K') μ μ' hinj
    (fun v => hB v.1) one_pos le_rfl hQ (div_pos hp hK') hi (by
      rw [Fintype.card_unit, div_pow, Nat.cast_one, mul_one, mul_one, one_div_div, ← div_pow]; exact hbits)
  exact ⟨preparedLister S, rfl, by simpa only [Fintype.card_unit, Nat.cast_one] using hl⟩

end LowerBounds.Rounds
