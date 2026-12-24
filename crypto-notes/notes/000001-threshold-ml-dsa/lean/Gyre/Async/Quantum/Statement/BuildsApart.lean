import Gyre.Async.Quantum.Statement.BuiltApart
/-! # Bound on classical oracle calls in the quantum program

This module states how the count of classical reads carries over to the quantum program that the code builds from an
adversary. It defines `BuildsApart`, which bounds the number of classical calls that this program makes to the
solver's own oracles on live branches. -/
namespace Quantum
open Common
/-- On live branches, the quantum program that the wrapper `w` builds from the adversary `A` makes at most `r + k * h`
classical calls to the solver's own oracles. The term `k * h` accounts for the classical calls of `A` itself. The
bound holds whenever `w.Ok o a k` and `A.Caps o j q d h` hold, each `p i` is alike to `A.shadow i`, and `w.Reads o p
r` holds. -/
def BuildsApart : Prop := ∀ (I Q G α β : Type) (R : Q → Type) (RG : G → Type) (K : Keeps R RG) (w : Wrap K I α β)
  (A : Attacker I Q R α) (p : I → Prog Q R α) o a j k q d h r, w.Ok o a k → A.Caps o j q d h → (∀ i, Alike (p i) (A.shadow i)) →
  w.Reads o p r → ((A.wrap w).tree ()).Live Sum.isRight A.start (r + k * h)
end Quantum
