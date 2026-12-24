import Chains.Model
import Indifferentiability.Plan
/-! The two worlds for distinguishers that measure. -/
open Finset Matrix Classical SpongeIndiff
open QueryEngine (pm)
noncomputable section
namespace ChainIndiff

variable {M X R C W Ω N : Type} [AddCommGroup R] [Fintype R] [DecidableEq R] [AddCommGroup C] [Fintype C] [DecidableEq C]
  [Fintype W] [Fintype Ω] [Fintype N] {c : Chain M X C} {J : ℕ}
/-- The final state from the start state i, when construction queries go to f ω and primitive queries to S ω, whose memory starts in m. -/
def world (p : Plan (Regs W R C J) (Query c W J)) (i : Regs W R C J → ℂ) (f : Ω → c.Inp → R × C)
    (S : Ω → Option X → Matrix ((R × C) × N) ((R × C) × N) ℂ) (m : N) : Matrix (Regs W R C J) (Regs W R C J) ℂ :=
  p.state (fun ω q => q.mat (f ω) fun ad => atAddr ad (S ω)) fun _ x => if x.2 = m then i x.1 else 0
/-- One query to f: add f at the point that the memory names, if any, to the output register. -/
def query {I : Type} (f : I → R × C) (name : N → Option I) : Matrix ((R × C) × N) ((R × C) × N) ℂ :=
  pm fun x => (x.1 + ((name x.2).map f).getD 0, x.2)

end ChainIndiff
