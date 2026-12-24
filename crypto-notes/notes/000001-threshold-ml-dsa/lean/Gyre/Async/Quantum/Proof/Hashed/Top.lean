import Gyre.Async.Quantum.Proof.Hashed.Count
import Gyre.Async.Quantum.Proof.Hashed.Doom
import Gyre.Async.Quantum.Proof.Hashed.Eager
import Gyre.Async.Quantum.Proof.Hashed.Follow
import Gyre.Async.Quantum.Proof.Hashed.MapInj
import Gyre.Async.Quantum.Proof.Hashed.MaskHost
import Gyre.Async.Quantum.Proof.Hashed.Room
import Gyre.Async.Quantum.Proof.Hashed.Stage
open Common
namespace Gyre.Async.Hashed
open Gyre.Async.Arith
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]
theorem doomed : Doomed L := Doom.doomed_from lifting lifts
theorem mapped : Mapped L := mapped_of lifts lifting follows fixed
theorem engine : Engine L := Top.engine local_ doomed mapped (masked _ (named_ _ mapped)) room eager rule_of
theorem claims : Engine L ∧ Unforgeable L ∧ Hosts L ∧ Classical L :=
  ⟨engine, Top.unforgeable engine counts, hosts, classical⟩
end Gyre.Async.Hashed
