import Aggregate.Statement.Faithful
import Aggregate.Proof.Bounds
/-! The inner game of a faithful relation is empty. -/
namespace Aggregate.Proof
open Classical Common Form
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}

omit [Fintype Place] in
theorem innerEmpty : InnerEmpty Γ Place D F := by
  intro narrow hb hf Z
  refine (wins_mono Z ?_).trans (wins_wide Z narrow)
  rintro h y ⟨T₀, hz, hT⟩ ⟨⟨ha, hr, he⟩, hp, hv⟩ hn
  obtain ⟨h1, h2, X, hX, hV⟩ := hf _ _ _ _ _ _ ha hr he
  rw [hT, Equiv.symm_apply_apply] at hn
  rw [hT, ← hp] at hX hv
  exact no_opening hb hz hn h1 h2 hv hX hV

theorem paidOnce [Inhabited Γ.Sig] (M : F.Machine U) : PaidOnce Γ Place D F U M := fun addr hp narrow hb hf =>
  (twoLayer M addr hp).trans (add_le_add_right (Finset.sum_le_sum fun _ _ =>
    add_le_add_right (innerEmpty narrow hb hf _) _) _)
end Aggregate.Proof
