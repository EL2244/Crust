import Witness.ArmSites

/-! # Routines that the aarch64 claims refuse -/

namespace FrodoAsm.Witness.ArmRefused

open FrodoAsm.Arm Spec.Arm Frodo Keccak Isa.Core Caller Start Faulty ArmCalls
open Isa (W stepM runM)

variable {ws : List Nat}

/-! ## A secret in a branch or in an address -/

theorem leaks_refused (k : Nat) (h : ∀ x ∈ sites, shows arm k (x.state (words ws) 0) fun _ a =>
    shows arm k (x.state (words ws) 1) fun _ b => a != b) (hl : fits (words ws) := by decide) :
    refused safe ws :=
  refused_safe (hl := hl) fun x hx ⟨_, _, c⟩ =>
    not_returns k _ (h x hx) (fun _ _ ha _ _ _ e =>
      not_returns k _ ha (fun _ _ hb _ _ _ e' => bne_iff_ne.1 hb (e.trans e'.symm))
        (c 1 (.tail _ (.head _)))) (c 0 (.head _))

/-- `ldr x9, [x0]; cbz x9, #8; nop; ret` -/
theorem secret_branch : refused safe [0xf9400009, 0xb4000049, 0xd503201f, 0xd65f03c0] :=
  leaks_refused 5 (by decide +kernel)

/-- `ldr x9, [x0]; ubfiz x9, x9, #3, #1; add x9, x0, x9; ldr x10, [x9]; ret`, whose loads are inside
the first 16 bytes at `x0`. -/
theorem secret_address :
    refused safe [0xf9400009, 0xd37d0129, 0x8b090009, 0xf940012a, 0xd65f03c0] :=
  leaks_refused 6 (by decide +kernel)

/-! ## An access out of bounds -/

/-- The 16 bytes before page 6 are in no region. -/
theorem before : ∀ x ∈ sites, ∀ r ∈ (stack, 0) :: (x.rd ++ x.ws),
    r.1.toNat + r.2 ≤ 0x5ffff0 ∨ 0x600000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64 := by
  decide +kernel

theorem strays_refused (st : Bool) (h : ∀ x ∈ sites, shows arm 3 (x.state (words ws) 0)
    fun _ es => es.contains ⟨page 1, 0x5ffff0, 16, st, []⟩) (hl : fits (words ws) := by decide) :
    refused safe ws :=
  refused_safe (hl := hl) fun x hx ⟨_, b, c⟩ =>
    not_returns 3 _ (h x hx) (fun _ _ he _ _ _ e =>
      not_inbounds _ (e ▸ List.contains_iff_mem.1 he) 0 (Nat.succ_pos 15) (fun r hr j hj e => by
        have := before x hx r (by
          cases st
          · exact (List.mem_append_left x.ws hr :)
          · exact .tail _ (List.mem_append_right _ hr))
        replace e := congrArg BitVec.toNat e
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat] at e
        omega) b) (c 0 (.head _))

/-- `ldp x9, x10, [x0, #-16]; ret` -/
theorem load_outside : refused safe [0xa97f2809, 0xd65f03c0] :=
  strays_refused false (by decide +kernel)

/-- `stp xzr, xzr, [x0, #-16]; ret`, on a memory that has zeros there already. -/
theorem silent_store_outside : refused safe [0xa93f7c1f, 0xd65f03c0] :=
  strays_refused true (by decide +kernel)

/-- The call returns with a byte before page 6, the stack pointer or a register of the caller
changed. -/
def spoils (s : State) : Bool := shows arm 3 s fun t _ =>
  t.mem 0x5ffff1 != s.mem 0x5ffff1 || t.reg arm.sp != stack || arm.kept.any fun l => t.reg l != s.reg l

theorem spoils_refused (h : ∀ x ∈ sites, spoils (x.state (words ws) 0))
    (hl : fits (words ws)) : refused all ws := by
  refine refused_all (fun _ s => spoils s) (fun x hx s Q hs => ?_) h hl
  refine not_returns 3 _ hs fun t _ hf a b c _ => ?_
  simp only [Bool.or_eq_true, bne_iff_ne, List.any_eq_true] at hf
  obtain (hf | hf) | ⟨l, hl, hf⟩ := hf
  · refine hf (c _ fun r hr ⟨i, hi, e⟩ => ?_)
    have := before x hx r (by simp [hr])
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat] at this
    omega
  · exact hf (a.trans (BitVec.add_zero _))
  · exact hf (b l hl)

/-- `stp x30, x30, [x0, #-16]; ret` -/
theorem store_outside : refused all [0xa93f781e, 0xd65f03c0] :=
  spoils_refused (by decide +kernel) (by decide)

/-! ## A register of the caller -/

/-- `add xr, xr, #1; ret`, for `x18` to `x29` and `sp`. -/
theorem general_register : ∀ r ∈ [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31],
    refused all [0x91000400 + 33 * r, 0xd65f03c0] := fun r hr =>
  spoils_refused (by revert r; decide +kernel) (by revert r; decide)

/-- `movi vr.2d, #0; ret`, for `v8` to `v15`. -/
theorem vector_register : ∀ r ∈ [8, 9, 10, 11, 12, 13, 14, 15],
    refused all [0x6f00e400 + r, 0xd65f03c0] := fun r hr =>
  spoils_refused (by revert r; decide +kernel) (by revert r; decide)

/-! ## No return -/

/-- The call stops after `k` steps, and is never at the return address. -/
def strands (k : Nat) (s : State) : Bool :=
  (go arm k s).isSome && (go arm (k + 1) s).isNone && (endings arm (k + 1) s).isEmpty

theorem strands_refused (k : Nat) (h : ∀ x ∈ sites, strands k (x.state (words ws) 0))
    (hl : fits (words ws) := by decide) : refused all ws :=
  refused_all (fun _ s => strands k s) (fun _ _ _ _ hs => by
    simp only [strands, Bool.and_eq_true] at hs
    exact lost (k + 1) ⟨hs.1.2, hs.2⟩) h hl

/-- `nop`, and then a word that is no instruction. -/
theorem falls_off : refused all [0xd503201f] := strands_refused 1 (by decide +kernel)

/-- `add x9, x30, #4; br x9` -/
theorem returns_elsewhere : refused all [0x910013c9, 0xd61f0120] :=
  strands_refused 2 (by decide +kernel)

/-- `sub sp, sp, #8; ldr x9, [sp]; add sp, sp, #8; ret`: a load from a stack pointer that is not a
multiple of 16 faults. -/
theorem misaligned_stack : refused all [0xd10023ff, 0xf94003e9, 0x910023ff, 0xd65f03c0] :=
  strands_refused 1 (by decide +kernel)

/-- `b #0`, which branches to itself. -/
theorem loops : refused all [0x14000000] :=
  let i : Instr := { mn := .a .b, ops := [.rel (-4)], sees := watched }
  refused_all
    (fun _ s => s.rip = page 1 ∧
      ((arm.fetch s.mem).seenBy watched).code (page 1) = some (i, page 1 + 4))
    (fun _ _ _ _ h => spins (t := .add .next (.c (-4))) h.1 h.2 (by decide +kernel)
      (show page 1 + 4 + -4 = page 1 by decide))
    (by decide +kernel) (by decide)

end FrodoAsm.Witness.ArmRefused
