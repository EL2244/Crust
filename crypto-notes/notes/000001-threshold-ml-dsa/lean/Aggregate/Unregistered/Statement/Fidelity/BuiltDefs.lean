import Aggregate.Circuit.Statement.Fidelity.Small
import Aggregate.Unregistered.Statement.Fidelity.AllDefs
/-! # Size test for the hash inputs of the outer circuit for unregistered keys

This module defines one executable test, `small`, on the outer circuit of the form for unregistered keys (section 6 of
specs/unregistered-keys.md). The test records the circuit of a system and bounds the sizes of what the circuit passes
to the inner hash: descriptors, transcripts, and opened rows with their paths. It reads the lengths of the recorded
lists and no value. It uses the tests `shortLog` and `shortPath` of the modules it imports. -/

namespace Aggregate.Iop.Fidelity.Built.Any

/-- The test returns false if `All.Any.circuitOf` gives no circuit for the system byte `byte`, and otherwise records that
circuit by `All.Any.whole` on `ts`. It requires that the transcript of the fold of claims passes `shortLog`. For each
inner proof it also requires that the hashed descriptor passes `shortPath` with no siblings, that the transcript
passes `shortLog`, and that the two lists of opened rows hold at most 512 rows together, each passing `shortPath` with
its siblings. -/
def small (ts : List Nat) (byte : Nat) : Bool :=
  match All.Any.circuitOf byte with
  | some x =>
    let r := (All.Any.whole ops Q.limb ts x {}).1
    shortLog r.2 && r.1.all fun l =>
      let os := l.left.rest.1.opened ++ l.left.rest.1.rest.opened
      shortPath l.hashed [] && shortLog l.left.rest.2.2 && decide (os.length ≤ 512) &&
        os.all fun o => shortPath o.row o.kids
  | none => false

end Aggregate.Iop.Fidelity.Built.Any
