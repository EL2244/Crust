import Gyre.Async.Proof.Signing.Check
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L]

def Setup.flat (p : Setup L) : V L →ₗ[Fq] V L := Algebra.linearMap Fq (V L) ∘ₗ p.ways.sc
theorem flat_scalar (p : Setup L) {y : V L} (h : y ∈ Set.range (algebraMap Fq (V L))) : p.flat y = y := by
  obtain ⟨a, rfl⟩ := h
  exact congrArg (algebraMap Fq (V L)) (sc_alg p a)
theorem flat_mem (p : Setup L) (y : V L) : p.flat y ∈ Set.range (algebraMap Fq (V L)) := ⟨_, rfl⟩
end Gyre.Async.Base
