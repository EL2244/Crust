import Proof.Bridge.Arm.Fits
import Proof.Bridge.Stack
import Proof.Bridge.X86.Fits
import Witness.Faulty

/-!
# Codes that do not hold their frame

On each architecture `stack_held` is false of a code that uses a frame which it has not made, one
that moves the stack pointer by less than the frame, one that loads after it has given the frame up,
one that gives the frame up between a store and a load, one that branches before it makes the frame,
and one that returns without giving it up. It is true of a code that stores and loads in its frame.
-/

namespace FrodoAsm.Witness.Stack

open Isa.Core Caller Faulty
open Isa (W stepM runM)

variable {c : Convention} {p : Cpu} {ret code : List Byte} {k : Nat}

/-- No step is at `last`, and each store is past the code. -/
def clear (len : Nat) (last : W) (es : List Event) : Bool :=
  es.all fun e => e.rip != last &&
    (!e.isStore || len ≤ e.addr.toNat && e.addr.toNat + e.size ≤ 2 ^ 64)

theorem before_last_of {len last es} (h : clear len last es) : before_last (0, len) last es := fun e he => by
  have := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    at this
  exact ⟨this.1, fun st => Start.outside (.inl (by simpa [st] using this.2))⟩

def busy (es : List Event) : Bool := es.any fun e => e.size != 0 || !e.leaks.isEmpty

theorem not_quiet {es} (h : busy es) : ¬quiet es := fun q => by
  obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
  simp [q e he] at h

/-- After `j` steps the stack pointer is where `frame_held` does not allow it, as the `m` steps
from there show. -/
def breaks (p : Cpu) (code : List Byte) (last : W) (k j m : Nat) : Bool :=
  (go p j (tiny p code [] 0)).any fun (t, es) => clear code.length last es &&
    if t.rip = last then t.reg p.sp != 64 else
      (stepM p.fetch watched (fun _ => 0) t).any fun (_, e) => t.reg p.sp != 64 - N k &&
        (t.reg p.sp != 64 || busy (es ++ [e]) &&
          (go p m t).any fun (_, fs) => clear code.length last fs && busy fs)

theorem not_held (hc : Serves c p) (j m : Nat)
    (h : Call p code [] 0 64 256 (tiny p code [] 0) ∧
      breaks p code (N (code.length - ret.length)) k j m) : ¬frame_held c ret code k := fun held => by
  obtain ⟨⟨loaded, place, -, sp, -, -⟩, h⟩ := h
  obtain ⟨⟨t, es⟩, run, h⟩ := (Option.any_eq_true ..).1 h
  rw [Bool.and_eq_true] at h
  have := held.2 (tiny p code [] 0) _ (BitVec.zero_add _).symm ((bytes_eq ..).trans loaded)
    (hc.align ▸ place.1) j _ t es (by rw [hc.fetch]; exact run) (before_last_of h.1)
  rw [hc.sp, hc.fetch, sp] at this
  replace h := h.2
  split at h
  next e => exact bne_iff_ne.1 h (this.1 e)
  next e =>
    obtain ⟨⟨t', d⟩, step, h⟩ := (Option.any_eq_true ..).1 h
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
    refine (this.2 _ _ _ e step).elim h.1 fun ⟨top, q⟩ => h.2.elim (· top) fun ⟨a, b⟩ => ?_
    obtain ⟨⟨_, fs⟩, rest, b⟩ := (Option.any_eq_true ..).1 b
    rw [Bool.and_eq_true] at b
    exact q.elim (not_quiet a) fun q => not_quiet b.2 (q _ _ _ _ rest (before_last_of b.1))

/-! ## x86-64 -/

/-- `sub $16, %rsp` -/
def sub16 : List Byte := [0x48, 0x83, 0xec, 0x10]
def add16 : List Byte := [0x48, 0x83, 0xc4, 0x10]
/-- `mov %rax, (%rsp)` -/
def store : List Byte := [0x48, 0x89, 0x04, 0x24]
/-- `mov (%rsp), %rax` -/
def load : List Byte := [0x48, 0x8b, 0x04, 0x24]
/-- `mov -16(%rsp), %rax` -/
def load_below : List Byte := [0x48, 0x8b, 0x44, 0x24, 0xf0]
/-- `je` to the next instruction -/
def branch : List Byte := [0x74, 0x00]

theorem x86_load_unmade_frame : ¬X86.stack_held (load_below ++ [0xc3]) 16 := not_held x86_served 0 1 (by decide +kernel)

theorem x86_frame_too_small : ¬X86.stack_held (sub16 ++ load_below ++ add16 ++ [0xc3]) 32 :=
  not_held x86_served 1 1 (by decide +kernel)

theorem x86_load_after_release : ¬X86.stack_held (sub16 ++ store ++ add16 ++ load_below ++ [0xc3]) 16 :=
  not_held x86_served 3 1 (by decide +kernel)

theorem x86_release_between_store_load :
    ¬X86.stack_held (sub16 ++ store ++ add16 ++ sub16 ++ load ++ add16 ++ [0xc3]) 16 :=
  not_held x86_served 3 2 (by decide +kernel)

theorem x86_branch_before_frame : ¬X86.stack_held (branch ++ sub16 ++ store ++ add16 ++ [0xc3]) 16 :=
  not_held x86_served 0 1 (by decide +kernel)

theorem x86_return_without_release :
    ¬X86.stack_held (sub16 ++ store ++ [0xc3]) 16 := not_held x86_served 2 0 (by decide +kernel)

theorem x86_missing_return : ¬X86.stack_held (sub16 ++ store ++ add16) 16 := fun h => absurd h.1 (by decide)

theorem x86_store_load_holds_frame : X86.stack_held (sub16 ++ store ++ load ++ add16 ++ [0xc3]) 16 :=
  Bridge.stack_held_of_passes Bridge.X86.fetches (by decide +kernel) (by decide +kernel)

/-! ## aarch64 -/

def words (l : List Nat) : List Byte := l.flatMap (le_bytes 4)

def sub32 := 0xd10083ff
def add32 := 0x910083ff
/-- `str x0, [sp]` -/
def str := 0xf90003e0
/-- `ldr x0, [sp]` -/
def ldr := 0xf94003e0
/-- `ldp x0, x1, [sp, #-32]` -/
def ldp_below := 0xa97e07e0
/-- `cbz x0` to the next instruction -/
def cbz := 0xb4000020
def return_ := 0xd65f03c0

theorem arm_load_unmade_frame :
    ¬Arm.stack_held (words [ldp_below, return_]) 32 := not_held arm_served 0 1 (by decide +kernel)

theorem arm_frame_too_small : ¬Arm.stack_held (words [sub32, ldp_below, add32, return_]) 64 :=
  not_held arm_served 1 1 (by decide +kernel)

theorem arm_load_after_release : ¬Arm.stack_held (words [sub32, str, add32, ldp_below, return_]) 32 :=
  not_held arm_served 3 1 (by decide +kernel)

theorem arm_release_between_store_load : ¬Arm.stack_held (words [sub32, str, add32, sub32, ldr, add32, return_]) 32 :=
  not_held arm_served 3 2 (by decide +kernel)

theorem arm_branch_before_frame : ¬Arm.stack_held (words [cbz, sub32, str, add32, return_]) 32 :=
  not_held arm_served 0 1 (by decide +kernel)

theorem arm_return_without_release :
    ¬Arm.stack_held (words [sub32, str, return_]) 32 := not_held arm_served 2 0 (by decide +kernel)

theorem arm_missing_return : ¬Arm.stack_held (words [sub32, str, add32]) 32 := fun h => absurd h.1 (by decide +kernel)

theorem arm_store_load_holds_frame : Arm.stack_held (words [sub32, str, ldr, add32, return_]) 32 :=
  Bridge.stack_held_of_passes Bridge.Arm.fetches (by decide +kernel) (by decide +kernel)

end FrodoAsm.Witness.Stack
