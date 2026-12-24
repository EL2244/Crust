import Refine.GlazeJoined.Proof.Sizes
import Refine.Glaze.Proof.Wide
import Rust.GlazeJoinedKeys.Funs
/-! # The sizes of the rows -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)

/-- The sizes of the rows. -/
structure RowSizes (r : rows.Row) : Prop where
  (signers : 5 ≤ r.core.t.val ∧ r.core.t.val ≤ r.core.signers.val ∧ r.core.signers.val ≤ r.core.n.val ∧ r.core.n.val ≤ 25 ∧ r.core.n.val - r.core.t.val ≤ 8)
  (per : 2 ≤ r.core.per_block.val ∧ r.core.per_block.val ≤ 306) (bits : r.core.cell_bits.val = 11 ∧ r.centrings.val = 5 ∧ r.moves.val = 10)
  (dev : 0 < r.core.dev2.val ∧ r.core.dev2.val ≤ 31000 ∧ 0 < r.core.dev1.val ∧ r.core.dev1.val < 2 ^ 18 ∧ 0 < r.core.dev0.val ∧ r.core.dev0.val < 2 ^ 16)
  (pool : 8 ≤ r.core.chain.val ∧ r.core.chain.val ≤ 22 ∧ (r.comb.val = 64 ∨ r.comb.val = 128)) (number : r.core.number.val ≠ 0)
  (scale : scaleOf r = 1 ∨ scaleOf r = 12 ∨ scaleOf r = 420 ∨ scaleOf r = 2520) (level : 0 < level r ∧ level r + window < 2 ^ 43)
  (numbers : let n := numbers r; 0 < n.m0 ∧ n.m0 < 2 ^ 7 ∧ 0 ≤ n.m1 ∧ n.m1 < 2 ^ 11 ∧ 0 < n.b ∧ n.b ≤ 45200 ∧ |n.C| < 2 ^ 40 ∧ 0 < n.slack ∧ n.slack < 2 ^ 32)
  (widened : let x := followOf r; 0 ≤ x.inverse ∧ x.inverse < 2 ^ 108 ∧ 0 ≤ x.t ∧ x.t < 2 ^ 112 ∧ |x.square / 2 + x.Ct| < 2 ^ 119)
/-- The same on the columns of a row. -/
def Base.Good (x : List ℤ) : Prop := let f := follow x[11]! x[12]! x[13]!; let v := Glaze.units (x[15]! * 2 ^ 64 / 1000)
  (5 ≤ x[4]! ∧ x[4]! ≤ x[6]! ∧ x[6]! ≤ x[5]! ∧ x[5]! ≤ 25 ∧ (x[5]! - x[4]! = 0 ∨ x[5]! - x[4]! = 3 ∨ x[5]! - x[4]! = 6 ∨ x[5]! - x[4]! = 8)) ∧
  (2 ≤ x[17]! ∧ x[17]! ≤ 306 ∧ x[7]! = 11 ∧ x[19]! = 5 ∧ x[20]! = 10) ∧
  (0 < x[9]! ∧ x[9]! ≤ 31000 ∧ 0 < x[8]! ∧ x[8]! < 2 ^ 18 ∧ 0 < x[10]! ∧ x[10]! < 2 ^ 16) ∧
  (8 ≤ x[16]! ∧ x[16]! ≤ 22 ∧ (x[18]! = 64 ∨ x[18]! = 128) ∧ x[0]! ≠ 0) ∧ (0 < v ∧ v + window < 2 ^ 43) ∧
  (0 < f.m0 ∧ f.m0 < 2 ^ 7 ∧ 0 ≤ x[12]! ∧ x[12]! < 2 ^ 11 ∧ 0 < f.b ∧ f.b ≤ 45200 ∧ |Glaze.units (Glaze.roundedUp f.Ct 56)| < 2 ^ 40 ∧ 0 < x[14]! ∧ x[14]! < 2 ^ 32) ∧
  0 ≤ f.inverse ∧ f.inverse < 2 ^ 108 ∧ 0 ≤ f.t ∧ f.t < 2 ^ 112 ∧ |f.square / 2 + f.Ct| < 2 ^ 119
instance (x : List ℤ) : Decidable (Base.Good x) := by unfold Base.Good; infer_instance
theorem Base.good : ∀ y ∈ allRows, Base.Good y.1 := by decide +kernel
theorem row_sizes {r} (h : IsRow r) : RowSizes r := by
  have g := Base.good _ h.1
  obtain ⟨a, b, e⟩ : ∃ a b, ints r.core.widths.val = [a, b] := List.length_eq_two.1 (by simp [ints])
  simp only [Base.Good, columns, e, List.cons_append, List.nil_append, List.getElem!_cons_zero, List.getElem!_cons_succ] at g
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := g
  refine ⟨by omega, by omega, by omega, g3, by omega, by omega, ?_, g5, g6, g7⟩
  unfold scaleOf
  have : r.core.n.val - r.core.t.val = 0 ∨ r.core.n.val - r.core.t.val = 3 ∨ r.core.n.val - r.core.t.val = 6 ∨ r.core.n.val - r.core.t.val = 8 := by omega
  rcases this with c | c | c | c <;> rw [c] <;> decide
theorem grid_bits_spec {r : rows.Row} (h : Plain r.form) : grid.bits r ⦃ b => b.val = 0 ⦄ := by
  have := h.1
  unfold grid.bits form.LATE
  rw [if_neg (by scalar_tac)]; simp
theorem scale_spec {r : rows.Row} (h : IsRow r) (p : Plain r.form) : rows.scale r ⦃ d => d.val = scaleOf r ⦄ := by
  have s := (row_sizes h).signers
  unfold rows.scale
  step with Glaze.Wide.scale_spec r.core (by omega) (by omega) as ⟨d, h1, h2⟩
  step with grid_bits_spec p as ⟨b, hb⟩
  step as ⟨x, hx⟩
  rw [hx, hb, Int.shiftLeft_zero, scaleOf, ← h1]
  exact Int.bmod_eq_of_le (by simp [I64.size, I64.numBits]; omega) (by simp [I64.size, I64.numBits]; omega)

end Refine.GlazeJoined
