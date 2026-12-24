import Target.Terms
import Prob.ReadsFacts
/-! The step to one oracle for classical solvers that read the table of SampleInBall entry by entry. -/
namespace MlDsa.Target
open Skel Classical
open Quant.Cnt (Key Str)
open Problems (Y Mat Sol unifT askH)
open FinSum (univ card)

/-- Solvers that ask H and read entries of the table. -/
abbrev Reader := Mat → List Modular.Fq → Skel.Reads Key Str Bytes Y Sol
/-- Values of H and entries are drawn when first asked. If a new value of H at μ ‖ w1Encode(w1) names a new entry, the entry is made
to give the challenge of the oracle. -/
noncomputable def answer (τ : Table Bytes Y × Table Key Str) : Bytes ⊕ Key → Prog Pt Ball ((Y ⊕ Str) × Table Bytes Y × Table Key Str)
  | .inr k => .coin (lazy (univ Str) τ.2 k) fun r => .ret (.inr r.1, τ.1, r.2)
  | .inl x => .coin (lazy (univ Y) τ.1 x) fun r => match look τ.1 x, parse x, look τ.2 (cut r.1) with
    | none, some g, none => .ask g fun c => .coin (unifT Str) fun s => .ret (.inl r.1, r.2, (cut r.1, replant s c) :: τ.2)
    | _, _, _ => .ret (.inl r.1, r.2, τ.2)
/-- **The reduction.** -/
noncomputable def direct (B : Reader) (A : Wide) : Prog Pt Ball ((Nat → Int) × Octets) :=
  (((B (left A) (right A)).bind fun x => (Skel.Reads.up (askH (input x))).map (x, ·)).via answer ([], [])).bind fun r => finish r.1.1
/-- The loss for q queries and r reads. -/
noncomputable def lossD (q r : Nat) : Rat := loss q + (q + 1) * (q + r + 1) / card Key
end MlDsa.Target
