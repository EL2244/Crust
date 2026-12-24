import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Inner.Proof.Machine.Wit
import Aggregate.Inner.Proof.Verifier.Mass
import Aggregate.Inner.Statement.VerifierBase
open Aggregate.Iop.Decode

open Finset Aggregate.Circuit Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open scoped Classical

namespace Aggregate.Iop.Inner.TopWit

open Aggregate.Iop.Fields (K E4)
open Aggregate.Iop.Inner.MachWit

def absent : Decode.InnerStmt := ⟨fun _ _ _ _ => 16, {1}, fun _ => [], fun _ _ => 0⟩

noncomputable def digested (P : Pins) (S : Shape) : Statement :=
  ⟨P, Inner.MachWit.mk Fields.β S (fun _ _ => 0) {1} 17, range 64, absent, fun _ k => Slot.sw [] k⟩

theorem plane_le (L : ℕ → BitVec 64) (x u : ℕ) : 0 ≤ plane L x u ∧ plane L x u ≤ 1 := by
  unfold plane
  cases (L (16 * (x / 4) + u / 16)).getLsbD (4 * (u % 16) + x % 4) <;> decide

noncomputable def stuck : Statement :=
  { digested pins8 sh8 with M := { (digested pins8 sh8).M with ck := 3072 } }

end Aggregate.Iop.Inner.TopWit
