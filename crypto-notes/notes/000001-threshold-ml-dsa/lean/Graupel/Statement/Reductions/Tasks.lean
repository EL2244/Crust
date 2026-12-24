import Graupel.Proof.WeightsSpec
import Graupel.Statement.Reductions.Ciphertexts
import Graupel.Statement.Reductions.Commitments
/-! # Graupel's reductions: tasks and participants

The game on single attempts names a batch to prepare by the data below. The second type serves the reductions across
resharing alone. -/
noncomputable section
namespace Graupel.Proof.Whole
open Classical Finset Function Common Graupel.Proof.Up
open Graupel (Key)
open Graupel.Proof.Sign (Engine)

/-- The public data of a task: a digest of the committee, the signers, the name of the run that made the stored keys, a digest of the key,
and the kind. The reductions set `roster` to 0, `key` to the handle of the sharing, and `kind` to the number of blocks
less one. They set `record` to 0, apart from the reductions across resharing. -/
structure Task where (roster : Dig) (set : Finset Graupel.Party) (record key : Dig) (kind : Fin 8 ⊕ Dig)
/-- A participant of a resharing: a party of the old committee or a party of the new one. -/
abbrev Party := Graupel.Party ⊕ Graupel.Party

end Graupel.Proof.Whole
