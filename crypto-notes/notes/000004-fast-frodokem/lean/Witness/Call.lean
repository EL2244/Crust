import Proof.Model.Memory
import Witness.Faulty

/-!
# What the statements of a call refuse

A definition that asked for too little would leave every proof standing. So each case here is a
region, a list of events or a routine that the definitions of `Spec/Call.lean` must refuse.
-/

namespace FrodoAsm.Witness.Call

open Isa.Core Caller Faulty
open Isa (W)

/-! ## Regions and events -/

theorem overlap_inside_first : ¬no_overlap (16#64, 8) (23#64, 1) := fun h =>
  h 7 (by decide) 0 (by decide) rfl
theorem overlap_inside_second : ¬no_overlap (23#64, 1) (16#64, 8) := fun h =>
  h 0 (by decide) 7 (by decide) rfl
theorem overlap_wraps_around : ¬no_overlap (-1#64, 2) (0#64, 1) := fun h =>
  h 1 (by decide) 0 (by decide) rfl
theorem adjacent_regions_no_overlap : no_overlap (16#64, 8) (24#64, 8) := by
  unfold no_overlap; decide

-- The order of bytes and of words.
theorem byte_word_order : let m : Memory := fun a => a.setWidth 8
    load_list 5 3 m = [5, 6, 7] ∧ load_nat 5 2 m = 0x0605 ∧
      memory_words 8 2 m = [0x0f0e0d0c0b0a0908, 0x1716151413121110] ∧
      load_list 4 4 (store_nat 5 2 0xa1b2c3 m) = [4, 0xc3, 0xb2, 7] := by
  decide +kernel

def load (a : W) : Event := ⟨0, a, 8, false, []⟩
def store (a : W) : Event := ⟨0, a, 8, true, []⟩

-- A load that ends one byte late, a store that starts one byte early, one that ends one byte late,
-- a store to a region for loads, and, behind another event, a load from a region for stores.
theorem load_ends_late_outbounds : ¬inbounds [load 17] [(16, 8)] [(16, 16)] :=
  not_inbounds _ (.head _) 7 (by decide) (by decide)
theorem store_starts_early_outbounds : ¬inbounds [store 15] [(0, 64)] [(16, 8)] :=
  not_inbounds _ (.head _) 0 (by decide) (by decide)
theorem store_ends_late_outbounds : ¬inbounds [store 17] [(0, 64)] [(16, 8)] :=
  not_inbounds _ (.head _) 7 (by decide) (by decide)
theorem store_to_load_region : ¬inbounds [store 16] [(16, 8)] [] := not_inbounds _ (.head _) 0 (by decide) (by decide)
theorem load_from_store_region : ¬inbounds [⟨0, 0, 0, false, []⟩, load 16] [] [(16, 8)] :=
  not_inbounds _ (.tail _ (.head _)) 0 (by decide) (by decide)
theorem event_outside_regions : ¬inbounds [⟨0, 16, 1, false, []⟩] [] [] :=
  not_inbounds _ (.head _) 0 (by decide) (by decide)

private theorem overlap {a b : W} {k l : Nat} (h : no_overlap (a, k + 1) (b, l + 1)) : a ≠ b :=
  fun e => h 0 (Nat.succ_pos _) 0 (Nat.succ_pos _) (congrArg (· + _) e)

/-- A region that is written is apart from the code, the others that are written and those that
are read, and on x86-64 from the eight bytes of the return address. -/
theorem of_separate {c b} {pc sp s out x : W} (h : separate c [b] pc sp [(s, 1)] [(out, 1), (x, 1)]) :
    pc ≠ out ∧ pc ≠ x ∧ out ≠ x ∧ s ≠ out ∧ s ≠ x :=
  ⟨overlap (h.2 (out, 1) (by simp) (pc, 1) (by simp)), overlap (h.2 (x, 1) (by simp) (pc, 1) (by simp)),
    overlap ((List.pairwise_cons.1 h.1).1 (x, 1) (by simp)),
    overlap (h.2 (out, 1) (by simp) (s, 1) (by simp)), overlap (h.2 (x, 1) (by simp) (s, 1) (by simp))⟩

theorem return_address_overlap : ¬separate X86.convention [] 0 64 [] [(71, 1)] := fun h =>
  h.2 (71, 1) (by simp) (64, 8) (.tail _ (.head _)) 7 (by decide) 0 (by decide) rfl

/-! ## Routines -/

variable {p : Cpu} {c : Convention} {code : List Byte} {args : List W} {ws : List Region}

/-- No statement holds of the code, for the regions `ws`. -/
def refused (c : Convention) (code : List Byte) (args : List W) (ws : List Region) : Prop :=
  ¬call c code 0 64 256 args ws (fun _ => True) fun _ _ => True

theorem refused_of (hc : Serves c p) (v : Byte)
    (k : Call p code args 0 64 256 (tiny p code args v))
    (h : ¬Returns p ws 64 256 (fun _ _ => True) (tiny p code args v)) : refused c code args ws :=
  fun hs => h (returns_of_call hc hs k trivial)

/-- The call returns with another value in a location that the caller counts on. -/
def clobbers (p : Cpu) (args : List W) (x : List Byte × Loc) : Bool :=
  let s := tiny p x.1 args 0
  decide (Call p x.1 args 0 64 256 s) && p.kept.contains x.2 &&
    shows p 6 s fun t _ => t.reg x.2 != s.reg x.2

theorem clobbers_refused {x} (hc : Serves c p) (h : clobbers p args x) : refused c x.1 args ws := by
  simp only [clobbers, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  exact refused_of hc 0 h.1.1 <| not_returns 6 _ h.2 fun _ _ hn _ hk _ _ =>
    bne_iff_ne.1 hn (hk _ h.1.2)

/-- The call returns with another value in the byte at `a`, which is outside the region `r`. -/
theorem writes_refused (hc : Serves c p) (a : W) {r : Region}
    (k : Call p code args 0 64 256 (tiny p code args 0))
    (h : shows p 4 (tiny p code args 0) fun t _ => t.mem a != 0)
    (h0 : image code 0 a = 0) (ha : ∀ i, i < r.2 → a ≠ r.1 + N i) : refused c code args [r] :=
  refused_of hc 0 k <| not_returns 4 _ h fun _ _ hn _ _ hm _ =>
    bne_iff_ne.1 hn ((hm a fun _ hr ⟨i, hi, e⟩ => by
      cases List.mem_singleton.1 hr; exact ha i hi e).trans h0)

/-- The call returns with the stack pointer elsewhere. -/
theorem moves_refused (hc : Serves c p) (k : Call p code args 0 64 256 (tiny p code args 0))
    (h : shows p 4 (tiny p code args 0) fun t _ => t.reg p.sp != 64 + p.pop) :
    refused c code args ws :=
  refused_of hc 0 k <| not_returns 4 _ h fun _ _ hn hs _ _ _ => bne_iff_ne.1 hn hs

/-- The call runs on into the bytes `more` behind the code, and returns from there. -/
theorem leaves_refused (hc : Serves c p) (more : List Byte)
    (k : Call p code args 0 64 256 (tiny p (code ++ more) args 0))
    (h : shows p 4 (tiny p (code ++ more) args 0) fun _ es => es.any (code.length ≤ ·.rip.toNat)) :
    refused c code args ws := fun hs =>
  not_returns 4 _ h (fun _ _ hn _ _ _ q => by
    obtain ⟨e, he, hn⟩ := List.any_eq_true.1 hn
    obtain ⟨i, hi, e⟩ := q.1 e he
    have := congrArg BitVec.toNat e
    have := Nat.mod_le i (2 ^ 64)
    simp only [BitVec.zero_add, BitVec.toNat_ofNat, decide_eq_true_eq, BitVec.ofNat_eq_ofNat] at *
    omega) (returns_inside hc hs k trivial)

/-- The first event of the call is `e`, which is in no region. -/
theorem strays_refused (hc : Serves c p) (e : Event) {rr evs}
    (k : Call p code args 0 64 256 (tiny p code args 0))
    (h : shows p 4 (tiny p code args 0) fun _ es => es.head? == some e)
    (he : ∀ es, e ∈ es → ¬inbounds es ((64, c.pop) :: rr) ws) :
    ¬call_safe c code 0 64 256 args rr ws evs := fun hs =>
  not_returns 4 _ h (fun _ es hn _ _ _ q => he es (List.mem_of_head? (beq_iff_eq.1 hn)) q.2)
    (returns_of_safe hc hs k)

/-- The call returns with other events than `evs`. -/
theorem other_events (hc : Serves c p) {rr evs} (k : Call p code args 0 64 256 (tiny p code args 0))
    (h : shows p 4 (tiny p code args 0) fun _ es => es != evs) :
    ¬call_safe c code 0 64 256 args rr ws evs := fun hs =>
  not_returns 4 _ h (fun _ _ hn _ _ _ q => bne_iff_ne.1 hn q.1) (returns_of_safe hc hs k)

/-- The call leaves the byte at 128 and the location `l` zero. -/
theorem other_result (hc : Serves c p) (l : Loc)
    (k : Call p code args 0 64 256 (tiny p code args 0))
    (h : shows p 4 (tiny p code args 0) fun t _ => t.mem 128 == 0 && t.reg l == 0) :
    ¬call_correct c code 0 64 256 args ws (fun _ => True) fun z m => m 128 ≠ 0 ∨ z l ≠ 0 := fun hs =>
  not_returns 4 _ h (fun _ _ hn _ _ _ q => by
    simp only [Bool.and_eq_true, beq_iff_eq] at hn
    exact q.elim (· hn.1) (· hn.2)) (returns_of_correct hc hs k trivial)

local macro "run" : term => `(by decide +kernel)

namespace X86

open FrodoAsm.X86

-- `mov r, rdi` for `rbx`, `rbp` and `r12` to `r15`; `kmovw k, edi` for `k0` and `k7`; and
-- `ldmxcsr [rsp]`.
theorem x86_clobbers_kept : ∀ x ∈ [([0x48, 0x89, 0xfb, 0xc3], 3), ([0x48, 0x89, 0xfd, 0xc3], 5),
    ([0x49, 0x89, 0xfc, 0xc3], 12), ([0x49, 0x89, 0xfd, 0xc3], 13), ([0x49, 0x89, 0xfe, 0xc3], 14),
    ([0x49, 0x89, 0xff, 0xc3], 15), ([0xc5, 0xf8, 0x92, 0xc7, 0xc3], 24),
    ([0xc5, 0xf8, 0x92, 0xff, 0xc3], 31), ([0x0f, 0xae, 0x14, 0x24, 0xc3], 20)],
    refused convention x.1 [128] ws := fun x hx =>
  clobbers_refused x86_served (by revert x; decide +kernel)

-- `mov [rdi], rsi`, with a region that is a byte short at either end.
theorem x86_write_short_end : refused convention [0x48, 0x89, 0x37, 0xc3] [128, -1] [(128, 7)] :=
  writes_refused x86_served 135 run run run run
theorem x86_write_short_start : refused convention [0x48, 0x89, 0x37, 0xc3] [128, -1] [(129, 7)] :=
  writes_refused x86_served 128 run run run run

-- `sub rsp, 8; mov [rsp], rdi; ret`, which returns by a copy of the return address.
theorem x86_moved_stack_pointer : refused convention [0x48, 0x83, 0xec, 0x08, 0x48, 0x89, 0x3c, 0x24, 0xc3] [256] ws :=
  moves_refused x86_served run run

-- `mov [rsp], rdi; ret`, which returns elsewhere; a jump to itself; a byte that does not decode.
theorem x86_returns_elsewhere : refused convention [0x48, 0x89, 0x3c, 0x24, 0xc3] [512] ws :=
  refused_of x86_served 6 run (lost 4 run)
theorem x86_jump_to_itself : refused convention [0xeb, 0xfe] [] ws :=
  refused_of x86_served 0 run (spins (i := { mn := .s .jmp, ops := [.rel (-2)], sees := watched })
    (nx := 2) (t := .add .next (.c (-2))) rfl run run run)
theorem x86_undecodable_byte : refused convention [0x06, 0xc3] [] ws := refused_of x86_served 0 run (lost 1 run)

/-- `std; ret`: the model has no direction flag, and no step that sets it. -/
theorem std_refused : refused convention [0xfd, 0xc3] [] ws :=
  refused_of x86_served 0 run (lost 1 run)

/-- `imul rax, rax; jz; ret`: the branch follows a flag that is left undefined. -/
theorem undefined_refused {rr evs} :
    ¬call_safe convention [0x48, 0x0f, 0xaf, 0xc0, 0x74, 0x00, 0xc3] 0 64 256 [] rr ws evs := by
  intro hs
  let s := tiny x86 [0x48, 0x0f, 0xaf, 0xc0, 0x74, 0x00, 0xc3] [] 0
  let go (b : W) (n : Nat) := Isa.runM x86.fetch watched n (fun _ _ => b) s
  have shown (b : W) (h : (go b 4).isNone ∧ ∀ n < 4,
      (go b n).all fun x => x.1.rip != 256 || x.2.flatMap (·.leaks) == [1 - b]) :
      evs.flatMap (·.leaks) = [1 - b] := by
    obtain ⟨n, t, es, r, rip, -, -, -, e, -⟩ := returns_of_safe x86_served hs (s := s) run fun _ _ => b
    have lt : n < 4 := Nat.lt_of_not_le fun hn => by
      rw [stuck (Option.isNone_iff_eq_none.1 h.1) hn] at r
      cases r
    simpa [go, r, rip, e] using h.2 n lt
  exact absurd ((shown 0 (by decide +kernel)).symm.trans (shown 1 (by decide +kernel))) (by decide)

-- `nop`, with the `ret` behind the code.
theorem x86_nop_runs_on : refused convention [0x90] [] ws := leaves_refused x86_served [0xc3] run run

-- `mov [rdi], rax` to a region for loads, and `mov rax, [rdi]` from a region for stores.
theorem x86_store_to_loads {evs} : ¬call_safe convention [0x48, 0x89, 0x07, 0xc3] 0 64 256 [128] [(128, 8)] [] evs :=
  strays_refused x86_served (store 128) run run fun _ h => not_inbounds _ h 0 run run
theorem x86_load_from_stores {evs} : ¬call_safe convention [0x48, 0x8b, 0x07, 0xc3] 0 64 256 [128] [] [(128, 8)] evs :=
  strays_refused x86_served (load 128) run run fun _ h => not_inbounds _ h 0 run run
-- `mov rax, [rsp + 1]`, which passes the end of the return address.
theorem x86_load_past_return {evs} : ¬call_safe convention [0x48, 0x8b, 0x44, 0x24, 0x01, 0xc3] 0 64 256 [] [] [] evs :=
  strays_refused x86_served (load 65) run run fun _ h => not_inbounds _ h 7 run run

-- `ret`, with a list that lacks its event, and with a postcondition that does not hold.
theorem x86_ret_missing_event {rr} :
    ¬call_safe convention [0xc3] 0 64 256 [] rr ws [] := other_events x86_served run run
theorem x86_ret_false_post : ¬call_correct convention [0xc3] 0 64 256 [] ws (fun _ => True)
    fun z m => m 128 ≠ 0 ∨ z 0 ≠ 0 := other_result x86_served 0 run run

-- `cmp qword [rdi], 0; je` to the next instruction: only the outcome differs.
theorem x86_branch_on_secret {rr evs} :
    ¬call_safe convention [0x48, 0x83, 0x3f, 0x00, 0x74, 0x00, 0xc3] 0 64 256 [512] rr ws evs :=
  not_call_safe (k := 5) (v := 0) (w := 1) x86_served run evs

-- The word at `rdi` becomes the mask of `vpcompressd`, the mask of a load, a dividend, the count
-- of a shift, and the word of `push`.
theorem x86_secret_operands {rr evs} : ∀ code ∈ [
    [0x48, 0x8b, 0x07, 0xc5, 0xf8, 0x92, 0xc8, 0x62, 0xf2, 0x7d, 0x49, 0x8b, 0xc1, 0xc3],
    [0x48, 0x8b, 0x07, 0xc5, 0xf8, 0x92, 0xc8, 0x62, 0xf1, 0xfe, 0x49, 0x6f, 0x06, 0xc3],
    [0x48, 0x8b, 0x07, 0x48, 0xf7, 0xf6, 0xc3],
    [0x48, 0x8b, 0x0f, 0x48, 0xd3, 0xe0, 0xc3],
    [0x48, 0x8b, 0x07, 0x50, 0x59, 0xc3]],
    ¬call_safe convention code 0 64 256 [512, 768] rr ws evs := fun code h =>
  not_call_safe (k := 5) (v := 0) (w := 1) x86_served (by revert code; decide +kernel) evs

end X86

namespace Arm

open FrodoAsm.Arm

/-- The bytes of instruction words. -/
def words (l : List Nat) : List Byte := l.flatMap (le_bytes 4)

-- `mov r, x0` for `x18`, `x19` and `x29`; for `x30`, with the return through `x1`; `fmov d, x0` for
-- `d8` and `d15`; and `msr dit, 1`.
theorem arm_clobbers_kept : ∀ x ∈ [(words [0xaa0003f2, 0xd65f03c0], 183), (words [0xaa0003f3, 0xd65f03c0], 191),
    (words [0xaa0003fd, 0xd65f03c0], 271), (words [0xaa1e03e1, 0xaa0003fe, 0xd61f0020], 279),
    (words [0x9e670008, 0xd65f03c0], 96), (words [0x9e67000f, 0xd65f03c0], 152),
    (words [0xd503415f, 0xd65f03c0], 286)],
    refused convention x.1 [128] ws := fun x hx =>
  clobbers_refused arm_served (by revert x; decide +kernel)

-- `str x1, [x0]`, with a region that is a byte short at either end.
theorem arm_write_short_end : refused convention (words [0xf9000001, 0xd65f03c0]) [128, -1] [(128, 7)] :=
  writes_refused arm_served 135 run run run run
theorem arm_write_short_start : refused convention (words [0xf9000001, 0xd65f03c0]) [128, -1] [(129, 7)] :=
  writes_refused arm_served 128 run run run run

-- `sub sp, sp, 16; ret`.
theorem arm_moved_stack_pointer : refused convention (words [0xd10043ff, 0xd65f03c0]) [] ws :=
  moves_refused arm_served run run

-- `br x0`, which goes elsewhere; a branch to itself; a word that does not decode.
theorem arm_branch_elsewhere : refused convention (words [0xd61f0000]) [512] ws :=
  refused_of arm_served 0 run (lost 4 run)
theorem arm_branch_to_itself : refused convention (words [0x14000000]) [] ws :=
  refused_of arm_served 0 run (spins (i := { mn := .a .b, ops := [.rel (-4)], sees := watched })
    (nx := 4) (t := .add .next (.c (-4))) rfl run run run)
theorem arm_undecodable_word : refused convention (words [0x00000000, 0xd65f03c0]) [] ws :=
  refused_of arm_served 0 run (lost 1 run)

-- `nop`, with the `ret` behind the code.
theorem arm_nop_runs_on : refused convention (words [0xd503201f]) [] ws :=
  leaves_refused arm_served (words [0xd65f03c0]) run run

-- `str x1, [x0]` to a region for loads, `ldr x1, [x0]` from a region for stores, and
-- `ldr x1, [sp]`.
theorem arm_store_to_loads {evs} :
    ¬call_safe convention (words [0xf9000001, 0xd65f03c0]) 0 64 256 [128] [(128, 8)] [] evs :=
  strays_refused arm_served (store 128) run run fun _ h => not_inbounds _ h 0 run run
theorem arm_load_from_stores {evs} :
    ¬call_safe convention (words [0xf9400001, 0xd65f03c0]) 0 64 256 [128] [] [(128, 8)] evs :=
  strays_refused arm_served (load 128) run run fun _ h => not_inbounds _ h 0 run run
theorem arm_load_from_stack {evs} : ¬call_safe convention (words [0xf94003e1, 0xd65f03c0]) 0 64 256 [] [] [] evs :=
  strays_refused arm_served (load 64) run run fun _ h => not_inbounds _ h 0 run run

-- `ret`, with a list that lacks its event, and with a postcondition that does not hold.
theorem arm_ret_missing_event {rr} : ¬call_safe convention (words [0xd65f03c0]) 0 64 256 [] rr ws [] :=
  other_events arm_served run run
theorem arm_ret_false_post : ¬call_correct convention (words [0xd65f03c0]) 0 64 256 [] ws (fun _ => True)
    fun z m => m 128 ≠ 0 ∨ z 39 ≠ 0 := other_result arm_served 39 run run

-- `ldr x1, [x0]; cbz x1` to the next instruction: only the outcome differs.
theorem arm_branch_on_secret {rr evs} : ¬call_safe convention (words [0xf9400001, 0xb4000021, 0xd65f03c0]) 0 64 256
    [512] rr ws evs :=
  not_call_safe (k := 5) (v := 0) (w := 1) arm_served run evs

-- The word at `x0` becomes the address of `prfm`, a dividend, the source of `fmov`, the count of a
-- shift, and the word of a store that moves the stack pointer.
theorem arm_secret_operands {rr evs} : ∀ code ∈ [
    words [0xf9400001, 0xf9800020, 0xd65f03c0],
    words [0xf9400001, 0x9ac00822, 0xd65f03c0],
    words [0xf9400001, 0x9e670020, 0xd65f03c0],
    words [0xf9400001, 0x9ac12002, 0xd65f03c0],
    words [0xf9400001, 0xf81f0fe1, 0x910043ff, 0xd65f03c0]],
    ¬call_safe convention code 0 64 256 [512] rr ws evs := fun code h =>
  not_call_safe (k := 5) (v := 0) (w := 1) arm_served (by revert code; decide +kernel) evs

end Arm

end FrodoAsm.Witness.Call
