import Proof.Common.MemFrame

/-!
# Memory that changes inside a part of a region of a list

A lemma of `agrees_outside` of `Proof/Common/MemFrame.lean`, for a proof whose segments are at a
list of regions and whose stores are each inside one region of the list. It is in a file of its
own because most modules import `Proof/Common/MemFrame.lean`, and a lemma there rebuilds each
of them.
-/

namespace FrodoAsm

/-- Two memories that agree outside `k` bytes at offset `off` of a region of `rs` agree outside
the regions `rs`, where the bytes end inside the region. -/
theorem agrees_outside_of_part {rs : List (BitVec 64 × Nat)} {a b : BitVec 64} {n off k : Nat}
    (ha : a = b + BitVec.ofNat 64 off) (hr : (b, n) ∈ rs) (hle : off + k ≤ n) {mem mem' : Memory}
    (hag : agrees_outside [(a, k)] mem mem') : agrees_outside rs mem mem' := by
  subst ha
  -- The part grows to its region by `agrees_outside_append_part_le` at a list of that one
  -- region, which is a region of `rs`.
  exact agrees_outside_mono (agrees_outside_append_part_le (pre := []) (post := []) hag hle)
    fun (r : BitVec 64 × Nat) (hr' : r ∈ [(b, n)]) => List.mem_singleton.mp hr' ▸ hr

end FrodoAsm
