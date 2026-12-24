import Graupel.Proof.NoiseSlotLook
import Graupel.Trace.Statement.List.Tables
/-! # The three tables hold the coefficients of the look-up polynomials

Each list has the values of its polynomial at all nodes, which the kernel checks, so it holds the coefficients. -/
namespace Graupel.Trace.Copy
open Finset Polynomial Graupel.Proof.Noise.Slots

/-- Horner's rule modulo 769. -/
noncomputable def along (c : List ℕ) (z : ℕ) : ℕ := c.rec 0 fun k _ y => Nat.mod (Nat.add (Nat.mul y z) k) 769
noncomputable def spelt (c : List ℕ) : ZP[X] := c.foldr (fun k y => y * X + C (k : ZP)) 0
theorem spelt_eval (z : ℕ) : ∀ c, (spelt c).eval (z : ZP) = along c z
  | [] => by simp [spelt, along]
  | k :: c => by
    show (spelt c * X + C (k : ZP) : ZP[X]).eval (z : ZP) = (((along c z * z + k) % 769 : ℕ) : ZP)
    rw [eval_add, eval_mul, eval_X, eval_C, spelt_eval z c, ZMod.natCast_mod]; push_cast; rfl
theorem spelt_coeff : ∀ c i, (spelt c).coeff i = (c.getD i 0 : ℕ)
  | [], _ => by simp [spelt]
  | k :: c, 0 => by simp [spelt]
  | k :: c, i + 1 => by simpa [spelt, coeff_C] using spelt_coeff c i
theorem spelt_degree (c : List ℕ) : (spelt c).degree < c.length :=
  (degree_lt_iff_coeff_zero ..).2 fun m hm => by rw [spelt_coeff, List.getD_eq_default _ _ hm, Nat.cast_zero]
def Cell (t : Fin 2) : Prop := (cellList t).length = 384 ∧
    (List.range' 1 384).all fun a => a * along (cellList t) (a * a) % 769 == cellOf t a
theorem cell_zero : Cell 0 := by unfold Cell; decide +kernel
theorem cell_one : Cell 1 := by unfold Cell; decide +kernel
theorem cell_values : ∀ t, Cell t := Fin.forall_fin_two.2 ⟨cell_zero, cell_one⟩
theorem sign_values : signList.length = 385 ∧
    (List.range 385).all fun a => along signList (a * a) == 707 ^ ((a - 1) / 96) % 769 := by decide +kernel
theorem cell_coeff (t : Fin 2) (i : ℕ) : (cellPoly t).coeff i = ((cellList t).getD i 0 : ℕ) := by
  have inj : Set.InjOn (fun a : ℕ => (a : ZP) ^ 2) (Icc 1 384 : Finset ℕ) :=
    squares_differ.mono fun a ha => by simp at ha ⊢; omega
  rw [← spelt_coeff, cellPoly, ← Lagrange.eq_interpolate_of_eval_eq _ inj
    ((spelt_degree _).trans_eq (by rw [(cell_values t).1, Nat.card_Icc])) fun a ha => ?_]
  have ha := mem_Icc.1 ha
  have h := List.all_eq_true.1 (cell_values t).2 a (List.mem_range'_1.2 (by omega))
  have ne : (a : ZP) ≠ 0 := fun z => by
    have : 769 ≤ a := Nat.le_of_dvd ha.1 ((ZMod.natCast_eq_zero_iff ..).1 z)
    omega
  rw [sq, ← Nat.cast_mul, spelt_eval, ← beq_iff_eq.1 h, ZMod.natCast_mod, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ ne, one_mul]
theorem sign_coeff (i : ℕ) : signPoly.coeff i = (signList.getD i 0 : ℕ) := by
  rw [← spelt_coeff, signPoly, ← Lagrange.eq_interpolate_of_eval_eq _ squares_differ
    ((spelt_degree _).trans_eq (by rw [sign_values.1, card_range])) fun a ha => ?_]
  have h := List.all_eq_true.1 sign_values.2 a (List.mem_range.2 (mem_range.1 ha))
  rw [sq, ← Nat.cast_mul, spelt_eval, beq_iff_eq.1 h, ZMod.natCast_mod]; push_cast; rfl
end Graupel.Trace.Copy
