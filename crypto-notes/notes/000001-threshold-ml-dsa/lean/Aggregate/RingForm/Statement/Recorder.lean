import Aggregate.Circuit.Statement.Fidelity.Small
import Aggregate.Circuit.Statement.Fidelity.Stack
import Aggregate.Circuit.Statement.Fidelity.Whole
open Aggregate.Iop.Fidelity.All

/-!
# The outer circuit of the ring form, as a program that records its rows

The circuit of the version byte 0x77 checks one or four inner proofs, each on its own list of messages, ties their bitmaps,
shards and message digests to the statement, and folds their claims. This file imports no library, so that a driver can run it on machine words.
-/

namespace Aggregate.RingForm.Rec
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Pins

variable {R : Type} [Add R] [Mul R] (O : Ops R)

/-- The three classes of inner proof, with the keys of this form. -/
def ring8 : Cls := { c8 with vk := [0xa8bf7225bf62b14e, 0xfa563d9a6761ce33, 0xd9f2f4695dcb28ec,
  0x2556807bd521fe0c, 0x2beaa163ff8af449, 0xb4a40274eb55458e, 0xb41160aa347bd514] }
@[inherit_doc ring8] def ring10 : Cls := { c10 with vk := [0x72b7435abc924c72, 0x46b047dcf1bdc018, 0x76c4c7c071d81823,
  0x71eca080b6a1f688, 0x4f8bc2a4339a5645, 0x89d785b3382efa90, 0xb1e1abed4874772] }
@[inherit_doc ring8] def ring12 : Cls := { c12 with vk := [0xe81b7a274243e242, 0xd0d6e17900a010c9, 0x50b685f6e33e628b,
  0x64045cd8e225e6fe, 0x52e2d2218333423c, 0xb73ada99ccea8a02, 0x93a8d334ab82b165] }

/-- The six circuits: one or four inner proofs of each class. -/
def circuits : List All.Circuit :=
  [⟨ring8, 0, 1, 212, 20, 18, 4⟩, ⟨ring8, 0, 4, 232, 22, 21, 4⟩, ⟨ring10, 0, 1, 216, 20, 19, 4⟩,
    ⟨ring10, 0, 4, 232, 22, 21, 4⟩, ⟨ring12, 2, 1, 220, 21, 19, 4⟩, ⟨ring12, 2, 4, 232, 22, 21, 4⟩]

/-- The twelve system bytes, two for each circuit. -/
def bytes : List Nat := ringBytes.flatMap fun b => [b.1, b.2]

/-- The circuit of a system byte. -/
def circuitOf (byte : Nat) : Option All.Circuit :=
  ((ringBytes.zip circuits).find? fun y => y.1.1 = byte || y.1.2 = byte).map (·.2)

variable (lb : R → Nat → R)
/-- The whole circuit, and its recording for a system byte. -/
def whole (x : All.Circuit) := wholeRing O lb x
@[inherit_doc whole]
def recording (byte : Nat) : Sh R := (circuitOf byte).elim { bad := true } fun x => (whole O lb x {}).2

/-- The layouts of the twelve systems. -/
def lays : List (Nat × Tie.Lay) := [
  (17, ⟨20, 6, 0, 128, 1, 13, 8, 393216, 20, 18, 4⟩),
  (19, ⟨20, 6, 0, 128, 1, 13, 8, 393216, 20, 18, 4⟩),
  (21, ⟨22, 6, 0, 510, 2, 16, 9, 1572864, 22, 21, 4⟩),
  (23, ⟨22, 6, 0, 510, 2, 16, 9, 1572864, 22, 21, 4⟩),
  (113, ⟨20, 6, 0, 149, 1, 14, 8, 294912, 20, 19, 4⟩),
  (115, ⟨20, 6, 0, 149, 1, 14, 8, 294912, 20, 19, 4⟩),
  (117, ⟨22, 6, 0, 593, 2, 16, 9, 1179648, 22, 21, 4⟩),
  (119, ⟨22, 6, 0, 593, 2, 16, 9, 1179648, 22, 21, 4⟩),
  (25, ⟨20, 6, 0, 179, 1, 14, 9, 131072, 21, 19, 4⟩),
  (27, ⟨20, 6, 0, 179, 1, 14, 9, 131072, 21, 19, 4⟩),
  (121, ⟨22, 6, 0, 713, 2, 16, 10, 589824, 22, 21, 4⟩),
  (123, ⟨22, 6, 0, 713, 2, 16, 10, 589824, 22, 21, 4⟩)]

/-- The test that the recording `s` stands in the matrices of a list. -/
def tie (byte : Nat) (bytes : List UInt8) (P : Tie.Cert) (s : Sh Q) : Bool :=
  match lays.lookup byte, Tie.read bytes with
  | some ly, some L => Tie.check Tie.valQ L ly P s
  | _, _ => false

/-- The test that a list holds the tables `W` of inner proofs with 2^ln slots. -/
def stackTest (W : List Stack.Want) (ln byte : Nat) (l : List UInt8) : Bool :=
  match lays.lookup byte, circuitOf byte, Tie.read l with
  | some ly, some x, some L => x.c.n = ln && x.S.mu = ly.MU && x.S.m = ly.M && Stack.listOk W ly ln x.cz L
  | _, _, _ => false

open Aggregate.Iop.Fidelity.Built (shortLog shortPath) in
/-- The test that the circuit hashes short inputs: each inner proof has a short path, a short transcript and at most 512
opened rows with short paths, and the fold has a short transcript. -/
def small (byte : Nat) : Bool :=
  match circuitOf byte with
  | some x =>
    let r := (whole ops Q.limb x {}).1
    shortLog r.2 && r.1.all fun l =>
      let os := l.left.rest.1.opened ++ l.left.rest.1.rest.opened
      shortPath l.hashed l.kids && shortLog l.left.rest.2.2.2 && decide (os.length ≤ 512) &&
        os.all fun o => shortPath o.row o.kids
  | none => false

end Aggregate.RingForm.Rec
