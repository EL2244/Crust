import Refine.Graupel.Statement.Hash
import Rust.GraupelStored.Funs
/-! # Records at rest, the mark and the test of a key file

The claims are on src/stored.rs and src/mark.rs, with the crate's own hashes and the verifier of FIPS 204. They take strings of up
to 2 ^ 24 bytes. The checksum has no key, so it stops damage and no writer. No game runs these calls: the bounds speak of machines
that never load a record, so each reload, of an older record too, lies outside them. No claim prices a collision of the checksum or a forged
mark. The mark is a value under the coin key, which also keys the PRF, and no term on the PRF counts it. -/
noncomputable section
namespace Refine.Graupel.Stored
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel Fips204.Keccak
open Hash (hashBytes parts two start own hashInput prfInput)

/-- The checksum of a record: the first 32 bytes of its hash. -/
def check (r : Bytes) : Bytes := (sha3 64 (hashBytes ("graupel/stored", [r]))).take 32
def sealed (r : Bytes) : Bytes := r ++ check r
/-- **The seal.** seal appends the checksum, and open takes exactly a record that is followed by its checksum. -/
def Seals : Prop := (∀ a b : Slice U8, stored.equal a b ⦃ r => (r ↔ a.val = b.val) ⦄) ∧
  (∀ r : Slice U8, r.length ≤ 2 ^ 24 → stored.seal r ⦃ y => bytes y.val.val = sealed (bytes r.val) ⦄) ∧
  ∀ x : Slice U8, x.length ≤ 2 ^ 24 → stored.open x ⦃ out => match out with
    | .Ok r => sealed (bytes r.val) = bytes x.val
    | .Err e => e = .Malformed ∧ ∀ r, sealed r ≠ bytes x.val ⦄

/-- The call takes exactly the sealed bytes of a share in range that is Unerased and meets P. -/
def Loads (f : Slice U8 → Result (core.result.Result key.KeyShare Abort)) (P : key.KeyShare → Prop) : Prop :=
  ∀ x : Slice U8, x.length ≤ 2 ^ 24 → f x ⦃ out => match out with
    | .Ok k => ShareOk k ∧ Unerased k ∧ P k ∧ sealed (shareBytes k) = bytes x.val
    | .Err e => e = .Malformed ∧ ∀ k, ShareOk k → Unerased k → P k → sealed (shareBytes k) ≠ bytes x.val ⦄
/-- The shape that a dealer writes. It does not show who wrote the record. -/
def Dealt (k : key.KeyShare) : Prop := k.group.handle = k.group.table ∧ k.order.val = 0 ∧ AllZero k.origin.val
/-- **Shares at rest.** -/
def Shares : Prop := (∀ k, ShareOk k → stored.KeyShare.sealed k ⦃ y => bytes y.val.val = sealed (shareBytes k) ⦄) ∧
  Loads stored.KeyShare.unseal (fun _ => True) ∧ Loads stored.KeyShare.unseal_dealt Dealt

/-- **Damage.** Other bytes under the checksum of a record r open only if they have this checksum. With zeros over its last m bytes, a
sealed record opens only if these bytes were zero, or if the damaged record has the checksum zero. -/
def Damage : Prop := ∀ r (x y : Slice U8), x.length ≤ 2 ^ 24 → stored.open x = .ok (.Ok y) →
  (∀ r', bytes x.val = r' ++ check r → bytes y.val = r' ∧ check r' = check r) ∧
  ∀ m ≤ (sealed r).length, bytes x.val = (sealed r).take ((sealed r).length - m) ++ .replicate m 0 →
    bytes x.val = sealed r ∨ check (bytes y.val) = .replicate 32 0

/-- The name of a record: the hash of its group key, the hash of its committee and the party's number. -/
def keyId (g : key.GroupKey) : Bytes := sha3 64 (hashBytes ("graupel/key", [groupBytes g]))
def nameOf (k : key.KeyShare) : Bytes := keyId k.group ++ bytes k.committee.val ++ [byte k.party]
/-- The name, then a value of KMACXOF256 under the coin key. -/
def markOf (k : key.KeyShare) : Bytes := nameOf k ++ List.ofFn (start (kmacXof256 (bytes k.coin_key.val.val)
  (parts [keyId k.group, bytes k.committee.val, two k.party.val]) (ascii "graupel/mark")) 32)
/-- **The mark.** Only a marked share gives its mark, and restore marks a share on these bytes alone. A record that is sealed with its
mark set loads marked, and set_mark is public. -/
def Marks : Prop := ∀ k, @mark.name own k ⦃ a => bytes a.val = nameOf k ⦄ ∧
  @mark.to_store own k ⦃ out => if k.mark then ∃ a, out = .Ok a ∧ bytes a.val = markOf k else out = .Err .NotMarked ⦄ ∧
  ∀ x : Slice U8, @mark.restore own k x ⦃ out =>
    out = if bytes x.val = markOf k then (.Ok (), { k with mark := true }) else (.Err .NotMarked, k) ⦄

/-- A key file: a report of 2,218 bytes that names the public key and the table, then a signature on its hash that FIPS 204 accepts at the code's bounds on loops. -/
def IsKeyFile (pk table file : Bytes) : Prop := file.length = 2218 + 3309 ∧ (file.drop 138).take 1952 = pk ∧
  (file.drop 2090).take 64 = table ∧ Fips204.verifyInternal Fips204.ml65 Fips204.real Refine.Mldsa.used pk
    (255 :: sha3 64 (hashBytes ("graupel/report", [file.take 2218]))) (file.drop 2218) = some true
/-- **Erasure.** A key file gives its order, and retires a share that has a committee and a lower order. -/
def Retires : Prop :=
  (∀ pk table (x : Slice U8), @stored.file_order own pk table x ⦃ o => o.map (·.val) =
    if IsKeyFile (bytes pk.val) (bytes table.val) (bytes x.val) then some (number ((bytes x.val).take 8)) else none ⦄) ∧
  ∀ k (x : Slice U8), @stored.KeyShare.retired_by own k x ⦃ b => (b ↔
    IsKeyFile (bytes k.group.public_key.val) (bytes k.group.table.val) (bytes x.val) ∧ k.order.val < number ((bytes x.val).take 8) ∧
    bytes k.committee.val ≠ sha3 64 (hashBytes ("graupel/committee", [two k.group.threshold.val, two 0, le 8 0]))) ⦄

/-- **Labels.** The labels of the checksum and of the mark differ from those of the model's hash (on inputs other than sharings and blocks) and PRF. -/
def Apart : Prop := (∀ E (x : _root_.Graupel.HashInput E), ∀ y ∈ hashInput x, ascii y.1 ≠ ascii "graupel/stored") ∧
  ∀ x, ascii (prfInput x).1 ≠ ascii "graupel/mark"

def AtRest : Prop := Seals ∧ Shares ∧ Damage
def Marked : Prop := Marks ∧ Retires ∧ Apart
end Refine.Graupel.Stored
