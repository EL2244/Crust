import Proof.X86.Routines.Sha3KeccakF1600X1Avx512

/-!
# The events of the one-state AVX-512 Keccak in the working model

A call has 100 events: 25 loads of the state, 24 loads of a constant
and 24 jumps of the loop, 25 stores, the load of the return address and the jump of `ret`.
The events at the two ends of a call, and of the last pass of the loop, are checked at any
pointers. The list of events holds the latest event first.
-/

namespace FrodoAsm.X86

open trace_event

/-- The number of the events of a call. -/
theorem x1_call_events_length : (x1_call_events 0x1000#64 0x3000#64 4 0x2000#64 0x4000#64).length = 100 := by
  decide +kernel

/-- The last five events of a call: the jump of `ret`, the load of the return address, and the
stores of the last three words. -/
theorem x1_call_last_events (a rc sp ra : BitVec 64) (pc : Nat) :
    (x1_call_events a rc pc sp ra).take 5 =
      [Jumps (BitVec.ofNat 64 pc + 1388#64) ra, Loads sp 8, Stores (a + 192#64) 8,
        Stores (a + 184#64) 8, Stores (a + 176#64) 8] :=
  rfl

/-- The events of the last pass of the loop and of the load before it: the jump to the code after
the loop, and the load of the constant of round 23. -/
theorem x1_call_last_loop_pass (a rc sp ra : BitVec 64) (pc : Nat) :
    ((x1_call_events a rc pc sp ra).drop 27).take 2 =
      [Jumps (BitVec.ofNat 64 pc + 1080#64) (BitVec.ofNat 64 pc + 1080#64),
        Loads (rc + 184#64) 8] :=
  rfl

/-- The first events of a call: the loads of the first two words, the latest first. -/
theorem x1_call_first_loads (a rc sp ra : BitVec 64) (pc : Nat) :
    ((x1_call_events a rc pc sp ra).drop 98) =
      [Loads (a + 8#64) 8, Loads (a + 0#64) 8] :=
  rfl

end FrodoAsm.X86
