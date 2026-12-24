import Nunatak.Engine.Keygen.Proof.Coupling.Main
import Nunatak.Engine.Keygen.Proof.Coupling.HopIdeal
import Nunatak.Engine.Keygen.Proof.Coupling.Counts
import Nunatak.Engine.Keygen.Proof.Coupling.Early
/-! # The simulator's game is the ideal game, up to a false statement that passes

Both games pass to games over one lazily drawn table, in which a call under a key of the honest pair is answered from a
table of its own and the keys are never read; this loses the chance of a call that hits such a key. There the two games are
coupled exactly, for each value of the names, keys, digests and coins that the runs fix by their end: a change of variables
on the honest pair's record keeps all that the corrupt party sees and ties the record's digits and seed to the ideal key.
The coupling holds until a false statement passes or a keyed hash under a key of the honest pair is forged. -/
noncomputable section
namespace Nunatak.Engine.Keygen
open Couple

theorem coupling : CouplingClaim :=
  coupling_of fun _ _ _ _ _ F c expandA A hE =>
    ⟨simHop F c expandA A, main F c expandA hE A, early F c expandA A, idealHop F c expandA A,
      fun _ _ hn hq => counts F c expandA hn hq⟩

end Nunatak.Engine.Keygen
