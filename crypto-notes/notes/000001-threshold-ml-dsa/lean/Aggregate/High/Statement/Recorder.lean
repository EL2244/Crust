import Aggregate.Circuit.Statement.Fidelity.Lists
import Aggregate.Circuit.Statement.Fidelity.Small
import Aggregate.Circuit.Statement.Fidelity.Whole

/-!
# The outer circuit near category 3, as a program that records its rows

The circuit checks one inner proof on the statement's message, ties its bitmap and the shown words of its digest to the
statement, and folds its five claims. This file imports no library, so that a driver can run it on machine words.
-/

namespace Aggregate.High.Rec
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Pins

variable {R : Type} [Add R] [Mul R] (O : Ops R) {α β : Type}

/-- The place of shown word `i` among the 2,928 digest words. -/
def place (i : Nat) : Nat :=
  if i < 1536 then 128 * (i / 96) + 32 + i % 96 else 2080 + 80 * ((i - 1536) / 48) + (i - 1536) % 48

/-- What the circuit holds of the inner proof: the descriptor's words and digest, the bitmap and what the verifier leaves. -/
structure Held (R β : Type) where
  hashed : List (Lc R)
  root : Nat → Lc R
  bits : List (Lc R)
  left : Left R β

/-- The circuit. `verify` takes the words of the message, the commitment and the bitmap, `clear` gives the digest words
that it absorbed, and `fold` takes the level, the key and the claims. -/
def root (D : Dims) (verify : (lanes com bits : List (Lc R)) → M R (Left R β)) (clear : Left R β → List (Lc R))
    (fold : Lc R → List (Lc R) → List (Claim R) → M R α) : M R (Held R β × α) := do
  eqK O (var O (stmt 1)) (const O 65535)
  let h ← hashIn O (salt O) 0x1d (D.pre.map (fun x => some (const O x)) ++ List.replicate D.coms none)
  let _ ← seq (fun i => eqK O (var O (stmt (9 + i))) (h.2 i)) (List.range 7)
  let bits ← seq (fun _ => hintK O) (List.range D.words)
  let o ← verify (lanesOf O D) (h.1.drop D.pre.length) bits
  let _ ← each O (List.range D.words) fun i => eqK O (var O (stmt (D.payload + i))) (bits.getD i [])
  let _ ← each O (List.range 2064) fun i =>
    eqK O (var O (stmt (D.payload + D.words + 27 + i))) ((clear o).getD (place i) [])
  let a ← fold (const O 65535) ((List.range 7).map fun i => var O (stmt (2 + i))) o.claims
  flush O
  pure (⟨h.1, h.2, bits, o⟩, a)

/-- The two classes of inner proof, with the keys of this form. -/
def high8 : Cls := { c8 with vk := [0x6731129ed2ceebc9, 0x4aab0811e3693c4b, 0x4fcfe2c8b85b153c, 0x715be9bb39979c52,
  0x685b29e88447a59a, 0x8cd1eb2ffe11ab75, 0x16d4ab8a2ae3e80e] }
@[inherit_doc high8]
def high10 : Cls := { c10 with vk := [0xfb365a3be6a980d8, 0x4bc7e5fea1c66057, 0xee3c02aa9f23c173, 0x20d3d9b9d61e8c37,
  0xc9aede897b036736, 0xb368049219e9b2fe, 0x13b5ef53a4ebaff6] }

/-- The circuit of a system byte. -/
def circuitOf (byte : Nat) : Option All.Circuit :=
  if byte = 61 ∨ byte = 63 then some ⟨high8, 0, 1, 212, 20, 18, 4⟩
  else if byte = 93 ∨ byte = 95 then some ⟨high10, 0, 1, 216, 20, 19, 4⟩ else none

variable (lb : R → Nat → R)
/-- The whole circuit, and its recording for a system byte. -/
def whole (x : All.Circuit) := root O x.dims (All.verifyRing O lb x 0) (·.rest.1.clear) (Fold.fold O x.S x.cz)
@[inherit_doc whole]
def recording (byte : Nat) : Sh R := (circuitOf byte).elim { bad := true } fun x => (whole O lb x {}).2

/-- The layouts of the four systems. -/
def lays : List (Nat × Tie.Lay) := [
  (61, ⟨20, 6, 0, 128, 1, 13, 12, 393216, 20, 18, 4⟩), (63, ⟨20, 6, 0, 128, 1, 13, 12, 393216, 20, 18, 4⟩),
  (93, ⟨20, 6, 0, 149, 1, 14, 12, 294912, 20, 19, 4⟩), (95, ⟨20, 6, 0, 149, 1, 14, 12, 294912, 20, 19, 4⟩)]

/-- The test that the recording `s` stands in the matrices of a list. -/
def tie (byte : Nat) (bytes : List UInt8) (P : Tie.Cert) (s : Sh Q) : Bool :=
  match lays.lookup byte, Tie.read bytes with
  | some ly, some L => Tie.check Tie.valQ L ly P s
  | _, _ => false

open Aggregate.Iop.Fidelity.Built (shortLog shortPath) in
/-- The test that the circuit hashes short inputs. -/
def small (byte : Nat) : Bool :=
  match circuitOf byte with
  | some x =>
    let r := (whole ops Q.limb x {}).1
    let os := r.1.left.rest.1.opened ++ r.1.left.rest.1.rest.opened
    shortLog r.2 && shortPath r.1.hashed [] && shortLog r.1.left.rest.2.2.2 && decide (os.length ≤ 512) &&
      os.all fun o => shortPath o.row o.kids
  | none => false

end Aggregate.High.Rec
