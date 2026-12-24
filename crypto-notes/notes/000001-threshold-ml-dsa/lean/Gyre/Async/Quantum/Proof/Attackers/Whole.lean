import Gyre.Async.Quantum.Proof.Attackers.Enters
import Gyre.Async.Quantum.Proof.Attackers.Joined
import Gyre.Async.Quantum.Proof.Attackers.Made
import Gyre.Async.Quantum.Statement
open Gyre.Async.Hashed Gyre.Async.Rule Common Quantum
namespace Gyre.Async.Quantum
open Gyre.Async.Arith Gyre.Async Gyre.Async.Game
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]
instance : Nonempty Forgery := ⟨⟨[], [], 0, fun _ => false⟩⟩
theorem Ideal.whole_of (u : Ideal.Unforgeable L) : Ideal.Whole L := ⟨Ideal.enters, Async.Quantum.made.1, fun p H Ex A j q d h a passes hp hB hL n =>
  A.joined (j := j) (fun f => _root_.Quantum.Stream Rule.oracle Rule.stem j f) n (fun _ _ s => s.2)
    fun B c _ nB pl => u p H Ex B c j q d h a passes hp hB hL nB pl⟩
theorem Real.whole_of (u : Real.Unforgeable L) : Real.Whole L := ⟨Real.enters, Async.Quantum.made.2, fun p H Ex A j q d h a passes hp hL n =>
  A.joined (j := j) (fun f => _root_.Quantum.Stream Hashed.oracle Hashed.stem j f ∧
    Marked (Hashed.oracle (L := L)) (· matches .hash _) f) n (fun _ _ s => s.1.2)
    fun B c _ nB pl => u p H Ex B c j q d h a passes hp hL nB pl⟩
end Gyre.Async.Quantum
