import Graupel.Trace.Proof.Coded
import Graupel.Trace.Proof.Constants
import Graupel.Trace.Proof.Counted
import Graupel.Trace.Proof.Digest
import Graupel.Trace.Proof.Fit
/-! # The claims on the list of calls hold -/
namespace Graupel.Trace
open Graupel.Trace.Copy
attribute [local irreducible] lines

theorem each_line : ∀ c ∈ lines, c.special = c.due ∧ c.call.drop < c.level := fun c hc =>
  (Bool.and_eq_true_iff.1 (List.all_eq_true.1 lines_counts.2.1 c hc)).imp Nat.eq_of_beq_eq_true Nat.blt_eq.mp
theorem listed : Listed :=
  ⟨Same.reads, ⟨lines_counts.1, numbered, steps_length⟩, fun c hc => (each_line c hc).1, fitted⟩
theorem claims : Claims := ⟨⟨listed, ⟨lines_sums, Same.reads.2 ▸ front_sums⟩,
  fun l => list_of_code l _ fun c hc => (each_line c hc).2⟩, ⟨passed, taken, joined Same.reads.1⟩, numbers⟩
end Graupel.Trace
