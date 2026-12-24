import Rime.Mldsa87.Masked.Proof.Figures.Defs
import Rime.Proof.Figures.Cell
open Common
set_option exponentiation.threshold 2100
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Constants
open Classical Finset Shared.Games
open scoped ENNReal
open Rime.Constants (Beside ph beside_of beside_mod count_low count_high chance_boxes moved_counts ofReal_two_zpow)
theorem flip_cases (near off m p) : flip near off m p = 0 ∨ flip near off m p = 1 ∨ flip near off m p = -1 := by
  unfold flip; split_ifs <;> simp
def added (A : Mat) (κ : Fin 4096) (p : Fin (8 * 256)) : ZMod (2 ^ 16) :=
  turn ((phases A 0).a1[·]) (κ / 512) p + (phases A 0).b κ p + 2048
theorem w1_beside (A : Mat) (hidden : ℕ) (W : Vec 8 Fq) (j : Fin 8) (p : Fin (8 * 256)) :
    Beside (phase W p + added A ((phases A W).best hidden) p).val ((cells A hidden W).w1 j p).val := by
  set κ := (phases A W).best hidden
  have e : phase W p + added A κ p = (phases A W).a κ p + (phases A W).b κ p + 2048 := by
    simp only [added, Phases.a, Phases.b, phases, Fin.getElem_fin, Vector.getElem_ofFn]; ring
  rw [e]
  obtain ⟨near, off, h⟩ : ∃ near off, (cells A hidden W).w1 j p =
      ((((phases A W).a κ p + (phases A W).b κ p + 2048).val / 4096 : ℕ) : ZMod 16) + (flip near off j p : ℤ) :=
    ⟨_, _, by simp only [cells, Fin.getElem_fin, Vector.getElem_ofFn]; rfl⟩
  exact beside_of (flip_cases near off j p) h.symm
theorem numbers : 4096 * 3375104 ^ (8 * 256) * 2 ^ 2600 ≤ 8380417 ^ (8 * 256) := by decide +kernel
theorem cell_eq : ENNReal.ofReal (2 ^ (-2600 : ℤ)) = (((2 ^ 2600 : ℕ) : ℝ≥0∞))⁻¹ := by
  have e : (-2600 : ℤ) = -((2600 : ℕ) : ℤ) := by norm_num
  rw [e, ofReal_two_zpow]
theorem numbers' : Fintype.card (Fin 4096) * 3375104 ^ Fintype.card (Fin (8 * 256)) * 2 ^ 2600 ≤
    Fintype.card Fq ^ Fintype.card (Fin (8 * 256)) :=
  moved_counts (Fintype.card_fin _) (Fintype.card_fin _) (ZMod.card _) numbers
end Rime.Mldsa87.MaskedForm.Constants
