import Sylvanite.Proof.Impl.ProtoDefs
import Sylvanite.Spec.WireGames
import Sylvanite.Proof.Math.Oracle.Split
import Sylvanite.Proof.Defs.Rejects
/-!
Helpers for the games of the Rust functions: `underHash`, the outcome of a game with the hash function as its oracle,
and `inRom`, its outcome with a random oracle. The outcome `none` means that a call panicked or did not terminate.
-/
open Aeneas Aeneas.Std sylvanite_core PMF
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite

namespace Impl.Rust
open Seeding Bridge

/-- The outcome of a game with the hash function as its oracle. It is never a crash. -/
noncomputable def underHash {α : Type} (G : Comp Bytes (RB Bytes Block) α) : PMF (Option α) :=
  (G.eval hashFn).map some

/-- The outcome of a game with a random oracle. -/
noncomputable def inRom {α : Type} (G : Comp Bytes (RB Bytes Block) α) : PMF α :=
  (G.run (ro (unif (RB Bytes Block))) []).map Prod.fst

end Impl.Rust
end Sylvanite
