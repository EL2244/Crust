import Moulin.Proof.Gauss.Core.Built
import Moulin.Proof.Signer.U.Spec
open Common.Hop
noncomputable section
namespace Moulin.Proof.Firm.Built
open Classical Finset Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
open Shared.Gauss.Core (calls_recompute)
attribute [local irreducible] least moved first

section Hash
variable {Q : Type} {R : Q → Type} {c : Q → Bool} {H : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (H y) 1)
include h
theorem calls_point (pk m s) : Law.Calls c (point H pk m s) 7 :=
  calls_add (n := 4) (m := 3) (calls_add (n := 3) (m := 1) (calls_recompute h ..) fun ⟨_, _, _⟩ =>
    calls_add (m := 0) (h _) fun _ => trivial) fun _ => calls_add (m := 0) (calls_recompute h ..) fun _ => trivial
theorem calls_spots (pk f) : Law.Calls c (spots H pk f) 14 :=
  calls_add (n := 7) (m := 7) (calls_point h ..) fun _ => calls_add (m := 0) (calls_point h ..) fun _ => trivial
end Hash

end Moulin.Proof.Firm.Built
