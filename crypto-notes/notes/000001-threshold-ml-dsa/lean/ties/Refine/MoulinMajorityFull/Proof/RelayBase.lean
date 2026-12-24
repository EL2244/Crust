import Refine.MoulinMajorityFull.Proof.KeyShareForm
import Refine.MoulinMajorityFull.Proof.StreamKept
/-! # What the relay calls, and what it reads from public bytes

The relay of Proof.RelayLayer stands between the attacker on code and the layer of approvals, which lies below it. A
call below is an operator's call, a move on bytes or an oracle call. The definitions here make these calls. They read
committees, tasks and signatures from public bytes alone, as the code reads them, and form the hash of a key by calls
below. -/
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Common (Nothing)
open Moulin.Engine (nth)
variable {G : Setup}

/-- The code of the relay: programs that call the layer of approvals and have no oracle of their own. -/
abbrev Dn (G : Setup) := Prog (Call G ⊕ Empty) (Two (Reply (G := G)) Nothing)
/-- A call of the layer of approvals. -/
def below (x : Call G) : Dn G (Reply x) := .ask (.inl x) .ret
/-- An operator's call below. The reply none is a refusal. -/
def saying (w : OperatorCall G) : Dn G (Option Unit) := below (.inl w)
/-- A move on bytes below. -/
def real (x : ByteMove G) : Dn G (ByteMove.Reply x) := below (.inr x)
/-- The hash under the label s on the encoded parts, by an oracle call below. -/
def hashing (s : String) (parts : List Bytes) : Dn G Bytes :=
  (fun d => List.ofFn d) <$> real (G := G) (.fn (.hash (encode (label s :: parts))))

/-- The tests of Committee::from_bytes: the bytes read as a committee (CommitteeFits), and each host key passes the kit's
test of a key. -/
def KeysOk (k : Kit G) (d : Bytes) : Prop := CommitteeFits d ∧ ∀ p < committeeSize d, k.K.key (hostAt d p)
/-- The hash that names a key (Tables.keyHash), by one call of ExpandA and two of the hash. -/
def keyHashing (rho : Shared.Gauss.Key) (T : Vec 6 Fq) : Dn G Bytes := do
  let A ← real (G := G) (.ora (.a rho))
  let image ← hashing "image" [packT (A.app fun n => (ofQ (nth T) n).2)]
  hashing "key" [List.ofFn rho, packT T, image]
/-- The party of committee ρ with the index s, if the setup has one. -/
def partyAt (ρ s : ℕ) : Option (Party G) := (List.finRange G.n).find? fun j => G.committee j = ρ ∧ G.point j = s
/-- The parts of a task that the relay reads. -/
structure TaskOf where
  /-- 1 for a key generation, 2 for a batch, 3 for a resharing and 4 for a packed batch. -/
  (kind : ℕ)
  /-- committee is the hash of the committee, keyShare the name of the stored share, and new the hash of the new committee
  in a resharing, else empty. -/
  (committee keyShare new : Bytes)
/-- Reads these parts, if the bytes decode and the kind is one byte from 1 to 4. It makes no other test of the task's
form. -/
def readTask (d : Bytes) : Option TaskOf := (decodeParts d).bind fun p => match p.getD 1 [] with
  | [k] => if k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 then some ⟨k.val, p.getD 3 [], p.getD 5 [], if k.val = 3 then p.getD 6 [] else []⟩
    else none
  | _ => none
/-- The first 48 bytes of a signature, the hash c~. -/
def Sig'.c (d : Bytes) : Bytes := d.take 48
/-- Coefficient i of z: 2^19 less word i of 20 bits in the next 3,200 bytes. -/
def Sig'.z (d : Bytes) (i : ℕ) : ℤ := 2 ^ 19 - ((integer ((d.drop 48).take 3200) / 2 ^ (20 * i)) % 2 ^ 20 : ℕ)
/-- The 55 bytes that hold the places of the hints. -/
def Sig'.places (d : Bytes) : List ℕ := ((d.drop 3248).take 55).map (·.val)
/-- The byte that ends the hints of row r among these places. -/
def Sig'.ends (d : Bytes) (r : ℕ) : ℕ := ((d.drop 3303).getD r 0).val
/-- The start of the hints of row r, which is the end of the row before. -/
def Sig'.from (d : Bytes) (r : ℕ) : ℕ := if r = 0 then 0 else Sig'.ends d (r - 1)
/-- The hints of row r: the places from its start to its end. -/
def Sig'.own (d : Bytes) (r : ℕ) : List ℕ := ((Sig'.places d).take (Sig'.ends d r)).drop (Sig'.from d r)
/-- The tests on bytes that verified of fips.rs makes. The signature has 3,309 bytes, the ends do not fall and stay within
55, the places of each row rise, and those after the last end are zero. Each coefficient of z lies below γ1 - β in
size. -/
def Sig'.Formed (d : Bytes) : Prop := d.length = 3309 ∧
  (∀ r < 6, Sig'.from d r ≤ Sig'.ends d r ∧ Sig'.ends d r ≤ 55 ∧ (Sig'.own d r).Pairwise (· < ·)) ∧
  (∀ b ∈ (Sig'.places d).drop (Sig'.ends d 5), b = 0) ∧ ∀ i < 1280, |Sig'.z d i| < 2 ^ 19 - 196
/-- The decoded signature, if the bytes pass these tests. This is sigDecode of FIPS 204 with the test on z. -/
def readSig (d : Bytes) : Option Sig := if Sig'.Formed d then
    some ⟨Sig'.c d, fun i => (Sig'.z d i.val : Fq), fun i => decide (i.modNat.val ∈ Sig'.own d i.divNat.val)⟩ else none
end Refine.MoulinMajorityFull
