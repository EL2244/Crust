import Refine.GlazeSamples.Statement.Pool
import Refine.GlazeSamples.Statement.Check
import Refine.GlazeLasting.Statement.Late
import Refine.GlazeSamples.Statement.Desk
import Refine.GlazeLasting.Statement.Calls
import Refine.GlazeSamples.Witness.Load
import Refine.GlazeSamples.Proof.Pool
import Refine.GlazeLasting.Witness.Signer
/-! # The proof takes the numbers of each row -/
noncomputable section
namespace Refine.GlazeSamples.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples GlazeLasting Classical
open GlazeLasting.Sign (Premises group_met rows_fit encode_short slice_of tossing)
open Glaze (Words64 cshake strs digest)
open GlazeJoined hiding Layout LayoutIs Premises need

theorem slacks : ∀ x ∈ allRows, 2 ^ 28 ≤ x.1[14]! := by decide +kernel
/-- The proof takes the numbers of each row. -/
theorem row_taken [glaze_joined.Ext] {g A Φ} (h : Built g A Φ) : (Pool.rowOf (setting g A Φ)).Taken := by
  have s := slacks _ h.row.1.1
  obtain ⟨a, b, e⟩ : ∃ a b, ints g.row.core.widths.val = [a, b] := List.length_eq_two.1 (by simp [ints])
  simp only [columns, e, List.cons_append, List.nil_append, List.getElem!_cons_zero, List.getElem!_cons_succ] at s
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, -, n9⟩ := (row_sizes h.row.1).numbers
  refine ⟨n1, n2, n3, n4, n5, n6, ?_, n7, s, n9⟩
  show ((Mldsa.par (Glaze.setOf g.public.format)).tau : ℤ) = 49 ∨ ((Mldsa.par (Glaze.setOf g.public.format)).tau : ℤ) = 60
  cases g.public.format <;> decide
end Refine.GlazeSamples.Sign
