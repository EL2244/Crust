import Refine.RimeEarned.Witness.Keys.Fixed
import Refine.RimeEarned.Witness.Keys.Pieces
import Refine.RimeEarned.Witness.Keys.Groups
import Refine.RimeEarned.Proof.Groups.Records
import Refine.RimeEarned.Proof.Groups.Deals
import Refine.RimeEarned.Proof.Groups.Runs
import Refine.RimeEarned.Proof.Groups.Relays
/-! # The witnesses on keys

Nearly all outside hashes are zero and signatures always verify. The samplers, the key checks and ExpandA on SHAKE128 are those of
the rows. -/
namespace Refine.RimeEarned
theorem FixedSet.keysRun : FixedSet.KeysRun := Witness.Keys.Fixed.keys_run
theorem Pieces.keysRun : Pieces.KeysRun := Pieces.Toy.keys_run
theorem Groups.keysBegin : Groups.KeysBegin :=
  Witness.Keys.Small.keys_begin Groups.loads_all Groups.deals_all Groups.runs_all Groups.relays_all
end Refine.RimeEarned
