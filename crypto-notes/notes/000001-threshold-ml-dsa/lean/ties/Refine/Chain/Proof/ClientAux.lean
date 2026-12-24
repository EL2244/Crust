import Refine.Chain.Statement
import Consensus.Proof.Bytes
import Rust.Std.Spec
/-! # Small facts on the readings, for the client and for evidence -/
namespace Refine.Chain.Reading
open Aeneas Aeneas.Std Aeneas.Std.WP Classical chain_core
open _root_.Consensus (Suite Header Term Member Cert Subject Proposal Setting Log Call Reason Allowed Accepted Link ascii
  be faults quorum digest message Passes Evidence Conflict Follows IsLast epochOf)

/-- Two digests are equal exactly when their arrays are. -/
theorem dig_eq {a b : Array Std.U8 48#usize} : dig a = dig b ↔ a.val = b.val :=
  ⟨fun h => Rust.bytes_injective (congrArg Subtype.val h), fun h => Subtype.ext (by simp [dig, h])⟩

theorem dig_val (a : Array Std.U8 48#usize) : (dig a).1 = Rust.bytes a.val := rfl

theorem num_eq {x y : Std.U64} : num x = num y ↔ x = y := by
  simp only [num, Fin.mk.injEq, UScalar.eq_equiv]

theorem num_val (x : Std.U64) : ((num x : _root_.Consensus.U64) : ℕ) = x.val := rfl

theorem num_ofNat (x : Std.U64) : (Fin.ofNat _ x.val : _root_.Consensus.U64) = num x :=
  Fin.ext (Nat.mod_eq_of_lt (num x).2)

theorem size_eq (K : committee.Committee) : (toCommittee K).length = K.members.val.length := by simp [toCommittee]

theorem ids_eq (K : committee.Committee) : (toCommittee K).map (·.id) = K.members.val.map fun m => dig m.id := by
  simp [toCommittee, toMember, Function.comp_def]

theorem keys_len (K : committee.Committee) : ∀ m ∈ toCommittee K, m.key.length = 1952 := by
  intro m hm
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hm
  simp [toMember]

theorem seat (K : committee.Committee) (i : ℕ) (h : i < K.members.val.length) :
    (toCommittee K)[i]? = some (toMember (K.members.val[i]'h)) := by
  simp [toCommittee, List.getElem?_eq_getElem h]

/-- The length of a body: 17 bytes for a nullify vote, else 25 and the payload. -/
theorem body_length (s : vote.Subject) : (toSubject s).body.length ≤ payloadLength s + 25 := by
  cases s <;> simp [toSubject, toProposal, Subject.body, payloadLength, _root_.Consensus.length_be] <;> omega

end Refine.Chain.Reading
