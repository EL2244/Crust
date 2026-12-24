import Aggregate.Circuit.Statement.Fidelity.Instance
import Aggregate.Flat.Statement

/-! # A valid signature fills a slot of the inner proof -/

noncomputable section
namespace Aggregate.Built
open Common Aggregate.Iop Aggregate.Iop.Mod Aggregate.Circuit.Rounds.Circ.Slot
open Fips204 (real Bound ml65 verifyInternal)

/-- **The converse of the slot theorem.** Take a signature that the standard's verifier accepts on a string of up to 207
bytes, with SampleInBall within the cap of that string: 264 bytes up to a length of 71, and 136 above. It gives a slot that
meets the circuit of the string, the seven ring rows of its key at any index of a list, and the first six in transformed
form. The slot is zero after the hash of the key and unpacks to that signature. -/
def Fills : Prop := ∀ (pk M sig : Bytes) (b : Bound), M.length ≤ 207 → b.ball ≤ capOf M →
  verifyInternal ml65 real b pk M sig = some true → ∃ z, (slotCirc M).check z ∧
    (∀ (S : Shard) i, i < S.nKeys → S.pk i = pk → Decode.RingRows (Fidelity.End.rowsOf expand S 0 i) (Decode.blk z)) ∧
    (∀ y s key mu j, j < s → key j = pk → (Flat.pub y s key mu).Ring j z) ∧ (∀ i, 8184 ≤ i → z i = 0) ∧
    signatureOf real pk M (.of fun c g => .of fun u => Decode.digit (Decode.blk z) (g + 6 * c) u) = sig
/-- Such a signature exists. -/
def Fillable : Prop := ∃ (pk M sig : Bytes) (b : Bound), M.length ≤ 207 ∧ b.ball ≤ capOf M ∧
  verifyInternal ml65 real b pk M sig = some true

end Aggregate.Built
