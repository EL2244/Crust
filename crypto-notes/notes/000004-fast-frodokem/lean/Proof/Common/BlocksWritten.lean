import Proof.Common.MemFrame

/-!
# The memory of a call with some blocks of its output written

The memory of a call that writes blocks of sixteen bytes in order, when the first `jt` blocks are
written: it is the memory before them outside those blocks, and each block written holds its
value. It imports no machine model, so proofs over both models can use it.
-/

namespace FrodoAsm.Arm

/-- The memory `mem` of a call when `jt` blocks of the output are written: it is `mem1` outside
them, and block `i` of them is `y i`. -/
structure blocks_mem (out : BitVec 64) (y : Nat → BitVec 128) (mem1 : Memory) (jt : Nat)
    (mem : Memory) : Prop where
  /-- The memory is `mem1` outside the first `jt` blocks of the output. -/
  frame : agrees_outside [(out, 16 * jt)] mem1 mem
  /-- Block `i` of the output is `y i`. -/
  done : ∀ i : Nat, i < jt → load128 (out + BitVec.ofNat 64 (16 * i)) mem = y i

variable {out : BitVec 64} {y : Nat → BitVec 128} {mem1 mem : Memory} {jt : Nat}

/-- With no block written the memory is `mem1`. -/
theorem blocks_mem_zero (out : BitVec 64) (y : Nat → BitVec 128) (mem1 : Memory) :
    blocks_mem out y mem1 0 mem1 :=
  ⟨agrees_outside_refl _ _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- A store of `y jt` to block `jt` of the output gives the memory of `jt + 1` blocks
written. The `jt + 1` blocks do not wrap around the address space, so the block stored is
outside those before it. The address `a` and the word `v` are variables with an equation each,
so that a caller gives them in the terms that a run leaves. -/
theorem blocks_mem.store (h : blocks_mem out y mem1 jt mem) (hfit : 16 * (jt + 1) ≤ 2 ^ 64)
    (a : BitVec 64) (ha : a = out + BitVec.ofNat 64 (16 * jt)) (v : BitVec 128)
    (hv : v = y jt) : blocks_mem out y mem1 (jt + 1) (store128 a v mem) := by
  subst ha hv
  constructor
  · -- The first `jt` blocks are inside the first `jt + 1`, and so is the block stored.
    have hwithin : agrees_outside [(out, 16 * (jt + 1))] mem1 mem :=
      agrees_outside_within h.frame fun r hr b hb => by
        rw [List.mem_singleton.1 hr] at hb
        obtain ⟨i, hi, rfl⟩ : ∃ i, i < 16 * jt ∧ b = out + BitVec.ofNat 64 i := hb
        have hi' : i < 16 * (jt + 1) := by omega
        exact ⟨_, List.Mem.head _, i, hi', rfl⟩
    have hblock : 16 * jt + 16 ≤ 16 * (jt + 1) := by omega
    have hin : ∀ i : Nat, i < 16 →
        in_region (out + BitVec.ofNat 64 (16 * jt) + BitVec.ofNat 64 i) (out, 16 * (jt + 1)) :=
      in_region_offset out (16 * (jt + 1)) (16 * jt) 16 hblock
    exact agrees_outside_write hwithin _ 16 _ (List.Mem.head _) hin
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · -- A block before the one stored: it ends where the block stored starts or before, and
      -- the block stored ends inside the address space, by `hfit`.
      have hbefore : 16 * i + 16 ≤ 16 * jt := by omega
      have hin : 16 * jt + 16 ≤ 2 ^ 64 := by omega
      rw [← h.done i hlt]
      show BitVec.ofNat 128 (load_nat _ 16 (store_nat _ 16 _ mem)) =
        BitVec.ofNat 128 (load_nat _ 16 mem)
      rw [load_store_nat_of_no_overlap _ _ 16 16 _ mem
        (no_overlap_of_offsets_le hbefore hin)]
    · exact load_store128 _ _ _

end FrodoAsm.Arm
