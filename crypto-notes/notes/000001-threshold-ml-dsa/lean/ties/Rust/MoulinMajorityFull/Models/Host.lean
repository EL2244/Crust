import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Secret
import Rust.Std.SpecFuns
/-! # The model of participant/host.rs

Each call reads or changes the model's host. The calls of ML-KEM-1024 read the tables of the class: valid is the
tables' check of a key, and encapsulation takes 32 fresh bytes. The KEM of the tables reads no table of the hashes,
though ML-KEM is built from the same Keccak. No law here ties valid to the input check of FIPS 203 or to keys of 1,568
bytes. The claims take the lengths as a premise, and that the crate ml-kem makes the check of FIPS 203 is trusted.

*Marks.* The model's disk holds stored shares alone. Rust keeps the mark on a report as a further file of 65 public
bytes, and writes it once it has read the share of the report back whole. The model takes both answers, whether the
mark was written and whether it stands, from the fault that also confirms the write of a share, which the attacker
names at each call. One bit serves, since no call both stores a share and asks for a mark. Other calls cannot tell
that marks are missing: each read goes to KeyShare::read, which refuses fewer than 67 bytes, and a name that a mark
takes acts as the faults on a taken name. So the attacker gets each answer that a disk can give. No claim says where a
mark stands, and that these two calls return is trusted.

*Left out.* A read of the disk gives the bytes whenever they stand, so the model has no run in which a call is refused
because a read failed on a file that stands. The question whether a file is missing never errs, and gets one answer
within one call of the party, where a real disk could answer each question apart. The attacker's runs that rest on
these cases are missing from the model. A source that panics and a poisoned lock have no model. -/
open Refine.MoulinMajorityFull Rust
open Aeneas Aeneas.Std Result Refine.MoulinMajorityFull

namespace moulin_majority_full.participant.host
variable [X : MoulinMajority.Rust.Ext]
/-- Whether these bytes pass the tables' check of a host key. -/
def kem_valid (key : Slice U8) : Result Bool := ok (X.valid (bytes key.val))
/-- A ciphertext and its secret on these 32 fresh bytes, or none if the key fails the check. -/
def encapsulate (key : Slice U8) (fresh : Std.Array U8 32#usize) :
    Result (Option (secret.Secret (alloc.vec.Vec U8) × secret.Secret (Std.Array U8 32#usize))) :=
  if X.valid (bytes key.val) then do
    let out := X.K.enc (bytes key.val) (fixed 32 fresh.val)
    let ciphertext ← vec out.1
    ok (some (ciphertext, arr 32#usize out.2))
  else ok none
namespace Host
/-- Ok unless the source has failed. -/
def sound (h : participant.host.Host) : Result (core.result.Result Unit End) :=
  ok (if Refine.MoulinMajorityFull.Host.sound h then .Ok () else .Err .Source)
/-- Marks the source as failed. -/
def fail (h : participant.host.Host) : Result participant.host.Host := ok (Refine.MoulinMajorityFull.Host.fail h)
/-- Whether the disk is known to hold no stored share under this hash of a committee. -/
def lacks (h : participant.host.Host) (committee : Std.Array U8 64#usize) : Result Bool := ok (Refine.MoulinMajorityFull.Host.lacks h (fixed 64 committee.val))
/-- The bytes on the disk under this hash of a committee, whole or damaged, if any. -/
def read (h : participant.host.Host) (committee : Std.Array U8 64#usize) : Result (Option (secret.Secret (alloc.vec.Vec U8))) :=
  match Refine.MoulinMajorityFull.Host.files h (fixed 64 committee.val) with
  | some x => do let v ← vec x; ok (some v)
  | none => ok none
/-- Whether the share of a report stands and the disk confirms the write of its mark. -/
def mark (h : participant.host.Host) (_report : Slice U8) : Result Bool := ok (h.fault 2)
/-- Whether the disk says that the mark on a report stands. -/
def marked (h : participant.host.Host) (_report : Slice U8) : Result Bool := ok (h.fault 2)
/-- The public host key, as a committee lists it. -/
def own_key (h : participant.host.Host) : Result (alloc.vec.Vec U8) := vec (Refine.MoulinMajorityFull.Host.ek X.toTables h)
/-- Sets the count that the next stream of the source takes. -/
def count_from (h : participant.host.Host) (calls : U64) : Result participant.host.Host := ok { h with calls := calls.val }
end Host
end moulin_majority_full.participant.host
