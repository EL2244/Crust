import Ogive.Proof.Plan.AttemptForms
import RimeCapped.Proof.Rows.GridNum
/-! # A check on numbers that makes a grid a law, and the rows of two pairs -/
namespace Ogive
open Real Common
open RimeCapped.Rows (wave lattice invUp invDown normaliser_le_lattice le_invUp invDown_le kept_often)

/-- The check on the number L of a grid, the variance V and the constant c. -/
def GridOk (L V c : ℕ) : Prop := let d := 523776 / L
  0 < V ∧ 0 < c ∧ L ∣ 523776 ∧ wave d V < 1 ∧ lattice d V / d * invUp c V ≤ 1 ∧ 0.998171 ≤ 16 * L / 8380417 * invDown c V
instance (L V c : ℕ) : Decidable (GridOk L V c) := by unfold GridOk; infer_instance
theorem gridded_of (ρ : Row) (h : ρ.L = 0 ∨ GridOk ρ.L ρ.V ρ.c) : ρ.Gridded := by
  refine h.imp_right fun ⟨V0, c0, dv, hw, h1, h2⟩ => ⟨dv, ?_⟩
  have m : ρ.step * ρ.L = 523776 := Nat.div_mul_cancel dv
  have d0 : 0 < ρ.step := Nat.pos_of_ne_zero fun z => by simp [z] at m
  have dq : ρ.step ∣ q - 1 := ⟨16 * ρ.L, by rw [mul_left_comm, m]; rfl⟩
  have v0 : (0 : ℚ) < ρ.V := by exact_mod_cast V0
  have v0' : (0 : ℝ) < ρ.V := by exact_mod_cast V0
  have c0' : (0 : ℝ) < ρ.c := by exact_mod_cast c0
  have a := le_invUp ρ.c v0
  have b := invDown_le ρ.c v0
  have eN : ρ.norm = (ρ.c * √(2 * π * ρ.V) / 2 ^ 64)⁻¹ := by rw [inv_div, Row.norm]
  have p : 0 < ρ.c * √(2 * π * ρ.V) / 2 ^ 64 := by positivity
  have qq : ((q : ℕ) : ℝ) = 8380417 := by norm_num [q]
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  have n (x) := normaliser_le_lattice d0 dq v0 hw x
  rw [Rat.cast_natCast] at a b
  simp only [Rat.cast_natCast] at n
  rw [eN, qq]
  generalize (ρ.c * √(2 * π * ρ.V) / 2 ^ 64 : ℝ) = y at a b p
  push_cast at h1' h2'
  refine ⟨fun x => ?_, kept_often ?_⟩
  · have n0 := RimeCapped.Rows.normaliser_nonneg ρ.step ρ.V x
    rw [← one_div, le_div_iff₀ p]
    exact (mul_le_mul (n x) a p.le (n0.trans (n x))).trans h1'
  · rw [← div_div, div_inv_eq_mul]
    exact le_trans (by norm_num at h2' ⊢; exact h2') (mul_le_mul_of_nonneg_left b (by positivity))
theorem Pairs.grids : Pairs.Grids := fun x hx =>
  gridded_of x.1 ((by decide +kernel : ∀ x ∈ Pairs.rows, x.1.L = 0 ∨ GridOk x.1.L x.1.V x.1.c) x hx)
end Ogive
