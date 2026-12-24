import Graupel.Proof.RowsRing
import Graupel.Proof.RowsSpec
noncomputable section
namespace Graupel.Proof.Rows
open Finset Function Polynomial
open Graupel.RingOk (X zeta7 zeta11)
open Graupel (prim_mul)

theorem ring_held : Ring := ⟨elt_bijective, rank_eq, elt_parts, fun y => by
  rw [← one_mul (RingSk.ofOk _), ← five_neg_one, ← elt_outer]; simp, cut_elt_iff⟩
instance : NeZero ((39424 : ℕ) : RingSk) := ⟨by norm_num⟩
instance : NeZero ((197120 : ℕ) : RingSk) := ⟨by norm_num⟩
theorem up_prim {y : RingOk} {n : ℕ} (h : IsPrimitiveRoot y n) : IsPrimitiveRoot (RingSk.ofOk y) n := h.map_of_injective up_injective

theorem times_TP (x : Zeta5) : zeta5Mul Graupel.tp x = ![9 * x 0 - 25 * x 1 + 25 * x 2, -16 * x 1 + 25 * x 2 - 25 * x 3,
    25 * x 0 + 9 * x 2 - 25 * x 3, 25 * x 0 - 25 * x 1 - 16 * x 3] := by
  rw [times5_eq]; funext a; fin_cases a <;> simp [Graupel.tp] <;> ring
end Graupel.Proof.Rows
