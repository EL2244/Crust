import Refine.MoulinMajorityFull.Proof.ClaimCarried
import Refine.MoulinMajorityFull.Proof.ClaimSpec
import Rust.MoulinMajorityFull.Models.Ring
import MoulinMajority.Model.Bytes.Combined
/-! # The premises of the bound on the translated Signer hold together

TopMet says that the premises of bound_signer (Main.Signer) hold together at 2^52 - 1 messages of the attacker, apart
from the word size. A message is a move that calls no oracle. That words have 64 bits is a fact of the build, which
Lean does not prove, so the claim keeps it as a premise.

The setup big takes the largest caps on runs, batches, key generations and attempts that the combined game on bytes
allows. The cap of 2^60 attempts is what limits the messages to 2^52 - 1 in Reach. The game's caps leave the number of
resharings free, and 2^20 is a choice of this witness. So is the cap of 2^20 ciphertexts, where the game allows 2^39.
It lets 4,096 starts or joins of key generations and resharings pass.

The scheme kem2 has the lengths of ML-KEM-1024 and no security. Its Decaps never fails, and two of its ciphertexts
agree only if their coins do. The bound pays for the KEM by a term that this witness does not bound. TopMet also
leaves out that two host keys collide with chance at most 2^-200, which the numbers for the stops take as a premise.
Witness.Top.Start proves it for this kit. -/
open MoulinMajority
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.TopWitness
open Classical Finset Function Shared.Games Moulin.Proof Common

/-- Three parties on one committee with threshold 3, of which party 0 is corrupt. The caps are 2^64 runs, 2^23 key
generations, 2^64 batches, 2^20 resharings and 2^60 attempts. -/
def big : Setup := ⟨3, 2 ^ 64, 2 ^ 23, 2 ^ 64, 2 ^ 20, 2 ^ 60, {0}, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32⟩
/-- A stand-in for ML-KEM-1024 with no security. A host key is its seed and 1,504 zero bytes, a ciphertext is its 32 coins
and 1,536 zero bytes, and the secret is the coins. Each string passes the test of keys, and a ciphertext passes its
test if it has 1,568 bytes. -/
def kem2 : Kem := ⟨fun d => (List.ofFn d ++ List.replicate 1504 0, []), fun _ m => (List.ofFn m ++ List.replicate 1536 0, m),
  fun _ c => fun i => c.getD i.val 0, fun _ => True, fun c => c.length = 1568⟩
/-- The stand-in kem2 on big. Each party is its own host, and ciphertexts to honest hosts are capped at 2^20. -/
def kitB : Kit big := ⟨kem2, id, 2 ^ 20⟩
/-- The instance of the outside class at the tables g, whose two reductions give the centred residue mod P. -/
def extOf (g : Tables) : MoulinMajority.Rust.Ext :=
  { toTables := g, heldTimes := fun a b => ring.center (a * b), heldLeast := ring.center, calls := .of _ }
/-- The premises of bound_signer but the word size hold for extOf and kitB at 2^52 - 1 messages. -/
def TopMet : Prop := (∀ g, (extOf g).toTables = g) ∧ (∀ g, ring.HeldLaws (extOf g)) ∧ kitB.Ok ∧ kitB.Takes ∧
  OnBytes.Caps kitB (sent (2 ^ 52 - 1)) ∧ Reach kitB (2 ^ 52 - 1)
end Refine.MoulinMajorityFull.TopWitness
