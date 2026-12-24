import Proof.Common.EventLists
import Proof.Model.Events

/-!
# The loads and the stores of a list of events inside regions

A safety theorem of a routine says that each load among the events of a call is inside a region
that it lists for loads, and each store inside one that it lists for stores. The lemmas here prove
that of a list one event at a time. `trace_within` of `Proof/Model/Events.lean` is one definition
for both models, so the four list lemmas here are those of `Proof/Common/EventLists.lean` at their
arguments.
-/

namespace FrodoAsm.X86

open trace_event

/-- The empty list of events is in bounds. -/
theorem trace_within_nil (rr wr : List (BitVec 64 × Nat)) :
    trace_within [] rr wr :=
  Arm.trace_within_nil rr wr

/-- The events with a jump before them are in bounds where they are. -/
theorem trace_within_jump {es : List trace_event} {rr wr : List (BitVec 64 × Nat)}
    (src dst : BitVec 64) (h : trace_within es rr wr) :
    trace_within (Jumps src dst :: es) rr wr :=
  Arm.trace_within_jump src dst h

/-- The events with a load before them are in bounds where they are and the load is of `k`
bytes at offset `off` of a region of `n` bytes of `rr`, inside it. -/
theorem trace_within_load {es : List trace_event} {rr wr : List (BitVec 64 × Nat)}
    {a b : BitVec 64} {n : Nat} (off k : Nat) (hr : (b, n) ∈ rr)
    (ha : a = b + BitVec.ofNat 64 off) (hle : off + k ≤ n) (h : trace_within es rr wr) :
    trace_within (Loads a k :: es) rr wr :=
  Arm.trace_within_load off k hr ha hle h

/-- The events with a store before them are in bounds where they are and the store is of `k`
bytes at offset `off` of a region of `n` bytes of `wr`, inside it. -/
theorem trace_within_store {es : List trace_event} {rr wr : List (BitVec 64 × Nat)}
    {a b : BitVec 64} {n : Nat} (off k : Nat) (hr : (b, n) ∈ wr)
    (ha : a = b + BitVec.ofNat 64 off) (hle : off + k ≤ n) (h : trace_within es rr wr) :
    trace_within (Stores a k :: es) rr wr :=
  Arm.trace_within_store off k hr ha hle h

/-- The address of word `i` of `b`, the words of `c` bytes each, is `b` and the offset `c * i`.
The product is of two words, so the equation holds where it wraps too. -/
theorem add_ofNat_mul_ofNat (b : BitVec 64) (c i : Nat) :
    b + BitVec.ofNat 64 c * BitVec.ofNat 64 i = b + BitVec.ofNat 64 (c * i) :=
  congrArg (b + ·) (BitVec.ofNat_mul_ofNat c i)

end FrodoAsm.X86
