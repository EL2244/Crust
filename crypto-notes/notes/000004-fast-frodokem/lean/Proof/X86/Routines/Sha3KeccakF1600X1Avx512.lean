import Proof.X86.KeccakRegions
import Proof.Common.MemoryWords
import Proof.Standards.Keccak
import Proof.X86.LaneAt
import Proof.X86.LaneRegs
import Proof.X86.Routines.Sha3KeccakF1600X1Avx512Laid

/-!
# `sha3_keccak_f1600_x1_avx512`: Keccak-f[1600] of one state

The routine keeps lane `i` in the low 64 bits of vector register `i`, or `i + 1` from lane 15 on,
and every write of a vector register is of 128 bits. A pass of the loop, 138 instructions and a
jump, is a round of Keccak over 25 words that are variables: the run is evaluated once, from a
list of the 32 registers. The loop invariant is that the lanes are `keccak u` of the state after
`u` rounds.
-/

namespace FrodoAsm.X86

open trace_event Keccak

/-! ## The round -/

/-- The 25 lanes of a state, entry `x + 5 y` lane `(x, y)`, where lanes 0 to 14 are in the registers
of their numbers and lane `i` from 15 on is in register `i + 1`. -/
def x1_lanes (L : BitVec 5 → BitVec 64) : List (BitVec 64) :=
  [L 0#5, L 1#5, L 2#5, L 3#5, L 4#5, L 5#5, L 6#5, L 7#5, L 8#5, L 9#5, L 10#5, L 11#5, L 12#5,
    L 13#5, L 14#5, L 16#5, L 17#5, L 18#5, L 19#5, L 20#5, L 21#5, L 22#5, L 23#5, L 24#5, L 25#5]

theorem op_rol_zero (x : BitVec 64) : BitVec.rotateLeft x 0 = x := by
  rw [op_rol_eq x (by decide), ite_eq_left rfl]

/-- `x1_eval` evaluates a run from lanes that are a list. -/
macro "x1_eval" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [lane_run, lane_step, lane_state.put, upd_regs32, regs32, List.length_cons,
    List.length_nil, List.length_set, List.set_cons_succ, List.set_cons_zero, List.getD_cons_succ,
    List.getD_cons_zero, BitVec.reduceToNat, BitVec.ofNat_eq_ofNat, Nat.reduceAdd, Nat.reduceMod,
    Nat.reducePow, mem_address, BitVec.add_zero, BitVec.toNat_ofNat, $hs,*])

set_option maxRecDepth 4000 in
/-- A round: the lanes of a pass of the loop, from the 25 lanes `a`, the other registers and the
round constant of round `ir`, are the round of those lanes. -/
theorem x1_round (regs : BitVec 4 → BitVec 64)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 :
      BitVec 64) (t15 t26 t27 t28 t29 t30 t31 : BitVec 64) (zero : BitVec 5 → Bool)
    (zf : Option Bool) (m : Memory) (ev : List trace_event) (ir : Nat)
    (hrc : load64 (regs 6#4) m = round_constant ir) :
    x1_lanes (lane_run sha3_keccak_f1600_x1_avx512_1
        ⟨regs, regs32 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, t15, a15,
          a16, a17, a18, a19, a20, a21, a22, a23, a24, t26, t27, t28, t29, t30, t31], zero, zf, m,
          ev⟩).lane =
      keccak_round [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
        a18, a19, a20, a21, a22, a23, a24] ir := by
  -- The words `D` of the routine are those of the specification with their two terms exchanged.
  have d0 := BitVec.xor_comm (BitVec.rotateLeft (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) 1)
    (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24)
  have d1 := BitVec.xor_comm (BitVec.rotateLeft (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) 1)
    (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20)
  have d2 := BitVec.xor_comm (BitVec.rotateLeft (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) 1)
    (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21)
  have d3 := BitVec.xor_comm (BitVec.rotateLeft (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) 1)
    (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22)
  have d4 := BitVec.xor_comm (BitVec.rotateLeft (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) 1)
    (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23)
  -- `VPXOR` has the round constant as its first operand.
  have hiota : ∀ x : BitVec 64, round_constant ir ^^^ x = x ^^^ round_constant ir := fun x =>
    BitVec.xor_comm _ _
  x1_eval [sha3_keccak_f1600_x1_avx512_1, truth_table_xor, truth_table_chi, hrc, x1_lanes,
    keccak_round_lanes, op_rol_zero, d0, d1, d2, d3, d4, hiota]

set_option maxRecDepth 4000 in
/-- What a pass of the loop leaves in the general registers, the memory and the events, from any
lanes: the pointer to the constants is eight bytes on, the count is one less, the zero flag is
whether it was one, and the event is the load of the constant. -/
theorem x1_pass_control (v : lane_state) :
    (lane_run sha3_keccak_f1600_x1_avx512_1 v).regs =
        upd (upd v.regs 6#4 (v.regs 6#4 + 8#64)) 0#4
          (zero_ext ((zero_ext (v.regs 0#4) : BitVec 32) - 1#32)) ∧
      (lane_run sha3_keccak_f1600_x1_avx512_1 v).zf =
        some (decide ((zero_ext (v.regs 0#4) : BitVec 32) = 1#32)) ∧
      (lane_run sha3_keccak_f1600_x1_avx512_1 v).mem = v.mem ∧
      (lane_run sha3_keccak_f1600_x1_avx512_1 v).ev = Loads (v.regs 6#4) 8 :: v.ev := by
  obtain ⟨regs, lane, zero, zf, m, ev⟩ := v
  x1_eval [sha3_keccak_f1600_x1_avx512_1, sign_ext, BitVec.reduceSignExtend, upd_ne, ne_eq,
    BitVec.reduceEq, not_false_eq_true, and_self]

/-- A pass of the loop is a round of its 25 lanes. -/
theorem x1_pass_lanes (v : lane_state) (ir : Nat)
    (hrc : load64 (v.regs 6#4) v.mem = round_constant ir) :
    x1_lanes (lane_run sha3_keccak_f1600_x1_avx512_1 v).lane =
      keccak_round (x1_lanes v.lane) ir := by
  obtain ⟨regs, lane, zero, zf, m, ev⟩ := v
  have h := x1_round regs (lane 0#5) (lane 1#5) (lane 2#5) (lane 3#5) (lane 4#5) (lane 5#5)
    (lane 6#5) (lane 7#5) (lane 8#5) (lane 9#5) (lane 10#5) (lane 11#5) (lane 12#5) (lane 13#5)
    (lane 14#5) (lane 16#5) (lane 17#5) (lane 18#5) (lane 19#5) (lane 20#5) (lane 21#5)
    (lane 22#5) (lane 23#5) (lane 24#5) (lane 25#5) (lane 15#5) (lane 26#5) (lane 27#5)
    (lane 28#5) (lane 29#5) (lane 30#5) (lane 31#5) zero zf m ev ir hrc
  rw [← regs32_eta lane] at h
  exact h

/-! ## The loads and the stores -/

/-- The events of the code before the loop, the latest first. -/
def x1_load_events (a : BitVec 64) : List trace_event :=
  ((List.range 25).map fun i : Nat => Loads (a + BitVec.ofNat 64 (8 * i)) 8).reverse

/-- The events of the code after the loop, the latest first. -/
def x1_store_events (a : BitVec 64) : List trace_event :=
  ((List.range 25).map fun i : Nat => Stores (a + BitVec.ofNat 64 (8 * i)) 8).reverse

set_option maxRecDepth 4000 in
/-- The code before the loop: the lanes are the 25 words at the pointer, and the count is 24. -/
theorem x1_setup (v : lane_state) :
    x1_lanes (lane_run sha3_keccak_f1600_x1_avx512_0 v).lane = memory_words (v.regs 7#4) 25 v.mem ∧
      (lane_run sha3_keccak_f1600_x1_avx512_0 v).regs = upd v.regs 0#4 24#64 ∧
      (lane_run sha3_keccak_f1600_x1_avx512_0 v).mem = v.mem ∧
      (lane_run sha3_keccak_f1600_x1_avx512_0 v).ev = x1_load_events (v.regs 7#4) ++ v.ev := by
  obtain ⟨regs, lane, zero, zf, m, ev⟩ := v
  rw [regs32_eta lane]
  x1_eval [sha3_keccak_f1600_x1_avx512_0, x1_lanes, memory_words_cons, memory_words_zero,
    BitVec.add_assoc, BitVec.reduceAdd, zero_ext, BitVec.reduceSetWidth, true_and, x1_load_events,
    List.range, List.range.loop, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Nat.reduceMul]

set_option maxRecDepth 4000 in
/-- The code after the loop stores the lanes at the pointer, leaves the general registers, and has
the events of the stores. -/
theorem x1_finish (v : lane_state) :
    memory_words (v.regs 7#4) 25 (lane_run sha3_keccak_f1600_x1_avx512_2 v).mem = x1_lanes v.lane ∧
      (lane_run sha3_keccak_f1600_x1_avx512_2 v).regs = v.regs ∧
      (lane_run sha3_keccak_f1600_x1_avx512_2 v).ev = x1_store_events (v.regs 7#4) ++ v.ev := by
  obtain ⟨regs, lane, zero, zf, m, ev⟩ := v
  rw [regs32_eta lane]
  x1_eval [sha3_keccak_f1600_x1_avx512_2, x1_lanes, memory_words_cons, memory_words_zero,
    BitVec.add_assoc, BitVec.reduceAdd, load_store, true_and, x1_store_events,
    List.range, List.range.loop, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Nat.reduceMul, and_self]

set_option maxRecDepth 4000 in
/-- The code after the loop leaves the registers 16 to 31 zero. -/
theorem x1_cleared (v : lane_state) (j : BitVec 5) (hj : 16 ≤ j.toNat) :
    (lane_run sha3_keccak_f1600_x1_avx512_2 v).zero j = true := by
  have key : ∀ k : BitVec 5, 16 ≤ k.toNat → k ∈ ([16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
      28, 29, 30, 31] : List (BitVec 5)) := by
    decide
  obtain ⟨regs, lane, zero, zf, m, ev⟩ := v
  have h := key j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    simp only [sha3_keccak_f1600_x1_avx512_2, lane_run, lane_step, lane_state.put, upd_same, upd_ne,
      ne_eq, BitVec.reduceEq, not_false_eq_true, BitVec.ofNat_eq_ofNat, decide_true]

/-! ## The loop -/

/-- Entry `u` of the words that a memory has from an address is the word there. -/
theorem nth_memory_words (p : BitVec 64) (m : Memory) {n u : Nat} (hu : u < n) :
    nth u (memory_words p n m) = load64 (p + BitVec.ofNat 64 (8 * u)) m := by
  simp [nth, memory_words_def, hu]

/-- Before pass `u` of the loop, from the registers `r0` and the memory `m0` at the start of the
call: the pointers and the count, the registers that the calling convention keeps, and, where the
table at `rc` has the round constants, the lanes after `u` rounds of the state at `a`. -/
structure x1_inv (a rc : BitVec 64) (r0 : BitVec 4 → BitVec 64) (m0 : Memory) (u : Nat)
    (v : lane_state) : Prop where
  state : v.regs 7#4 = a
  /-- The pointer to the constant of the pass. -/
  constant : v.regs 6#4 = rc + BitVec.ofNat 64 (8 * u)
  /-- The passes left. -/
  count : (zero_ext (v.regs 0#4) : BitVec 32) = BitVec.ofNat 32 (24 - u)
  /-- The registers that the calling convention keeps. -/
  kept : ∀ i : BitVec 4, i = 4 ∨ i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat → v.regs i = r0 i
  mem : v.mem = m0
  lanes : memory_words rc 24 m0 = round_constants →
    x1_lanes v.lane = keccak u (memory_words a 25 m0)

/-- A jump keeps the relation, which does not name the events. -/
theorem x1_inv_jump {a rc : BitVec 64} {r0 : BitVec 4 → BitVec 64} {m0 : Memory} {u : Nat}
    {v : lane_state} (src dst : BitVec 64) (h : x1_inv a rc r0 m0 u v) :
    x1_inv a rc r0 m0 u (v.jump src dst) :=
  ⟨h.state, h.constant, h.count, h.kept, h.mem, h.lanes⟩

/-- The count of a pass, and that it is one at the last. -/
theorem x1_count {u : Nat} (hu : u < 24) (x : BitVec 64)
    (h : (zero_ext x : BitVec 32) = BitVec.ofNat 32 (24 - u)) :
    (zero_ext (zero_ext ((zero_ext x : BitVec 32) - 1#32) : BitVec 64) : BitVec 32) =
        BitVec.ofNat 32 (24 - (u + 1)) ∧
      decide ((zero_ext x : BitVec 32) = 1#32) = decide (u + 1 = 24) := by
  have hz : ∀ y : BitVec 32, (zero_ext (zero_ext y : BitVec 64) : BitVec 32) = y := fun y =>
    BitVec.setWidth_setWidth_of_le _ (by decide)
  rw [hz, h]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rw [decide_eq_decide, BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-- A pass of the loop takes the relation from `u` rounds to `u + 1`, with its one event, and the
zero flag is whether it is the last. -/
theorem x1_pass {a rc : BitVec 64} {r0 : BitVec 4 → BitVec 64} {m0 : Memory} {u : Nat}
    {v : lane_state} (hu : u < 24) (h : x1_inv a rc r0 m0 u v) :
    x1_inv a rc r0 m0 (u + 1) (lane_run sha3_keccak_f1600_x1_avx512_1 v) ∧
      (lane_run sha3_keccak_f1600_x1_avx512_1 v).ev =
        [Loads (rc + BitVec.ofNat 64 (8 * u)) 8] ++ v.ev ∧
      (lane_run sha3_keccak_f1600_x1_avx512_1 v).zf = some (decide (u + 1 = 24)) := by
  obtain ⟨hregs, hzf, hmem, hev⟩ := x1_pass_control v
  have hcount := x1_count hu (v.regs 0#4) h.count
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- The pointer to the state.
    rw [hregs, upd_ne _ _ _ _ (by decide), upd_ne _ _ _ _ (by decide)]
    exact h.state
  · -- The pointer to the constants.
    rw [hregs, upd_ne _ _ _ _ (by decide), upd_same, h.constant, BitVec.add_assoc, Nat.mul_add,
      BitVec.ofNat_add]
  · -- The count.
    rw [hregs, upd_same]
    exact hcount.1
  · -- The registers that are kept.
    intro i hi
    have hne : ∀ i : BitVec 4, (i = 4 ∨ i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat) → i ≠ 0#4 ∧ i ≠ 6#4 := by
      decide
    obtain ⟨h0, h6⟩ := hne i hi
    rw [hregs, upd_ne _ _ _ _ h0, upd_ne _ _ _ _ h6]
    exact h.kept i hi
  · -- The memory.
    rw [hmem, h.mem]
  · -- The lanes.
    intro ht
    have hrc : load64 (v.regs 6#4) v.mem = round_constant u := by
      rw [h.constant, h.mem, ← nth_memory_words rc m0 hu, ht, round_constant_eq u hu]
    rw [x1_pass_lanes v u hrc, h.lanes ht]
    rfl
  · -- The event.
    rw [hev, h.constant, List.cons_append, List.nil_append]
  · rw [hzf, hcount.2]

/-! ## The events -/

/-- The events of the passes of the loop, the latest first. -/
def x1_loop_events (rc : BitVec 64) (pc : Nat) : List trace_event :=
  vloop_events 216 1080 pc 24 (fun u => [Loads (rc + BitVec.ofNat 64 (8 * u)) 8]) 24

/-- The events of a call, the latest first. -/
def x1_call_events (a rc : BitVec 64) (pc : Nat) (stackpointer returnaddress : BitVec 64) :
    List trace_event :=
  leaf_events 1387 pc stackpointer returnaddress
    (x1_store_events a ++ (x1_loop_events rc pc ++ x1_load_events a))

/-- The regions that a call loads from. -/
def x1_loads (a rc stackpointer : BitVec 64) : List (BitVec 64 × Nat) :=
  [(stackpointer, 8), (a, 200), (rc, 192)]

/-- Loads of words from an address are inside a region that has the words. -/
theorem x1_loads_inbounds {a : BitVec 64} {len : Nat} {rr ws : List (BitVec 64 × Nat)}
    (ha : (a, len) ∈ rr) (n : Nat) (hn : 8 * n ≤ len) :
    trace_within
      ((List.range n).map fun i : Nat => Loads (a + BitVec.ofNat 64 (8 * i)) 8).reverse rr
      ws := by
  induction n with
  | zero => exact trace_within_nil rr ws
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.reverse_append]
    exact trace_within_load (8 * n) 8 ha rfl (by omega) (ih (by omega))

/-- Stores of words from an address are inside a region that has the words. -/
theorem x1_stores_inbounds {a : BitVec 64} {len : Nat} {rr ws : List (BitVec 64 × Nat)}
    (ha : (a, len) ∈ ws) (n : Nat) (hn : 8 * n ≤ len) :
    trace_within
      ((List.range n).map fun i : Nat => Stores (a + BitVec.ofNat 64 (8 * i)) 8).reverse rr
      ws := by
  induction n with
  | zero => exact trace_within_nil rr ws
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.reverse_append]
    exact trace_within_store (8 * n) 8 ha rfl (by omega) (ih (by omega))

theorem x1_pass_inbounds {a rc stackpointer : BitVec 64} {u : Nat} (hu : u < 24) :
    trace_within [Loads (rc + BitVec.ofNat 64 (8 * u)) 8] (x1_loads a rc stackpointer)
      [(a, 200)] :=
  trace_within_load (8 * u) 8 (.tail _ (.tail _ (.head _))) rfl (by omega)
    (trace_within_nil _ _)

theorem x1_call_inbounds {a rc stackpointer returnaddress : BitVec 64} {pc : Nat} :
    trace_within (x1_call_events a rc pc stackpointer returnaddress)
      (x1_loads a rc stackpointer) [(a, 200)] := by
  unfold x1_call_events leaf_events
  refine trace_within_jump _ _ ?_
  refine trace_within_load 0 8 (.head _) (BitVec.add_zero stackpointer).symm (by decide) ?_
  refine (trace_within_append _ _ _ _).2 ⟨?_, (trace_within_append _ _ _ _).2 ⟨?_, ?_⟩⟩
  · exact x1_stores_inbounds (.head _) 25 (by decide)
  · exact vloop_events_inbounds 24 fun u hu => x1_pass_inbounds hu
  · exact x1_loads_inbounds (.tail _ (.head _)) 25 (by decide)

/-! ## The run -/

/-- The run of the code after the landing pad, from its first instruction through its return. -/
theorem sha3_keccak_f1600_x1_avx512_run {a rc stackpointer returnaddress : BitVec 64} {pc : Nat}
    (hr : x1_regions a stackpointer pc sha3_keccak_f1600_x1_avx512_tmc.length) :
    value_run_segment sha3_keccak_f1600_x1_avx512_tmc pc [(a, 200)] stackpointer returnaddress
      (fun regs _ _ => regs 4#4 = stackpointer ∧ regs 7#4 = a ∧ regs 6#4 = rc)
      (fun _ mem regs' simd' mem' => regs' 4#4 = stackpointer + 8#64 ∧
        (memory_words rc 24 mem = round_constants →
          memory_words a 25 mem' = keccak_f (memory_words a 25 mem)) ∧
        ∀ j : BitVec 5, 16 ≤ j.toNat → simd' j = 0#512)
      (BitVec.ofNat 64 pc) returnaddress
      (x1_call_events a rc pc stackpointer returnaddress) := by
  have one : ∀ {P : BitVec 64 × Nat → Prop}, P (a, 200) →
      ∀ r : BitVec 64 × Nat, r ∈ [(a, 200)] → P r := fun h r hr' => by
    rw [List.mem_singleton.1 hr']
    exact h
  refine lane_routine_run (o3 := 1387) (by decide +kernel)
    (P := fun regs => regs 7#4 = a ∧ regs 6#4 = rc)
    (Post := fun m0 m' => memory_words rc 24 m0 = round_constants →
      memory_words a 25 m' = keccak_f (memory_words a 25 m0))
    (cleared := fun j => 16 ≤ j.toNat) (one hr.slot_out) ?_
  intro Q masks v hP hz hQ
  obtain ⟨h7, h6⟩ := hP
  obtain ⟨hl0, hr0, hm0, he0⟩ := x1_setup v
  rw [h7] at hl0 he0
  refine lane_at_run (rr := x1_loads a rc stackpointer) (ws := [(a, 200)])
    (evs := x1_load_events a) sha3_keccak_f1600_x1_avx512_0_decoded (by decide +kernel)
    (one hr.code_out) he0 (x1_loads_inbounds (.tail _ (.head _)) 25 (by decide)) ?_
  generalize lane_run sha3_keccak_f1600_x1_avx512_0 v = w at hl0 hr0 hm0 he0 ⊢
  refine lane_loop (rr := x1_loads a rc stackpointer) (ws := [(a, 200)]) (top := 216) (test := 1074)
    (done := 1080) (n := 24) sha3_keccak_f1600_x1_avx512_1_decoded (by decide +kernel)
    (one hr.code_out) sha3_keccak_f1600_x1_avx512.after_pad_1078
    sha3_keccak_f1600_x1_avx512.decode_1078 (w := sign_ext 0xfffffca0#32) (.inr ⟨_, rfl, rfl⟩) rfl
    (by decide) (I := x1_inv a rc v.regs v.mem)
    (evs := fun u => [Loads (rc + BitVec.ofNat 64 (8 * u)) 8])
    (fun _ _ src dst h => x1_inv_jump src dst h) (fun _ hu => x1_pass_inbounds hu)
    (fun _ _ hu h => x1_pass hu h) (by decide) ?_ he0 ?_
  · -- The first pass.
    refine ⟨?_, ?_, ?_, ?_, hm0, fun _ => hl0⟩
    · rw [hr0, upd_ne _ _ _ _ (by decide)]
      exact h7
    · rw [hr0, upd_ne _ _ _ _ (by decide), h6, Nat.mul_zero]
      exact (BitVec.add_zero rc).symm
    · rw [hr0, upd_same]
      rfl
    · intro i hi
      have hne : ∀ i : BitVec 4, (i = 4 ∨ i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat) → i ≠ 0#4 := by
        decide
      rw [hr0, upd_ne _ _ _ _ (hne i hi)]
  · -- The stores.
    intro x hI hev
    obtain ⟨hmw, hrw, hew⟩ := x1_finish x
    rw [hI.state] at hmw hew
    have hin : trace_within (x1_store_events a) (x1_loads a rc stackpointer) [(a, 200)] :=
      x1_stores_inbounds (.head _) 25 (by decide)
    refine lane_at_run (evs := x1_store_events a) sha3_keccak_f1600_x1_avx512_2_decoded
      (by decide +kernel) (one hr.code_out) hew hin ?_
    have hagree := lane_run_agrees (is := sha3_keccak_f1600_x1_avx512_2) (v := x)
      (by decide +kernel)
      ((lane_trace_of_ev (by decide +kernel) hew) ▸ hin)
    have hclear := x1_cleared x
    generalize lane_run sha3_keccak_f1600_x1_avx512_2 x = y at hmw hrw hew hagree hclear ⊢
    refine hQ y ?_ ?_ ?_ hclear ?_
    · rw [hew, hev, x1_loop_events, List.append_assoc, List.append_assoc]
    · intro ht
      rw [hmw, hI.lanes ht, keccak_f_eq]
    · intro i hi
      rw [hrw]
      exact hI.kept i hi
    · rw [← hI.mem]
      exact hagree

/-! ## The statements -/

/-- The regions of a call of the whole routine are those of its code after the landing pad. -/
theorem x1_regions_after_pad {a stackpointer : BitVec 64} {pc : Nat}
    (h : x1_regions a stackpointer pc sha3_keccak_f1600_x1_avx512_mc.length) :
    x1_regions a stackpointer (pc + 4) sha3_keccak_f1600_x1_avx512_tmc.length :=
  { h with
    code_out := no_overlap_code_after_pad sha3_keccak_f1600_x1_avx512_mc_bridge h.code_out }

/-- A call leaves at `a` the 25 words that Keccak-f[1600] (`Spec/Keccak.lean`) makes of those that
were there, where the 24 words at `rc` are its round constants, and leaves the vector registers 16
to 31 zero. It changes only the words at `a`, the stack pointer, and the registers that the calling
convention lets it change. -/
theorem SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_CORRECT (a rc : BitVec 64) (A : List (BitVec 64))
    (pc : Nat) (stackpointer returnaddress : BitVec 64)
    (hr : x1_regions a stackpointer pc sha3_keccak_f1600_x1_avx512_mc.length) :
    calls x86 Model.X86.at_ret
      (fun st => holds_code st (BitVec.ofNat 64 pc) sha3_keccak_f1600_x1_avx512_mc ∧
        st.RIP = BitVec.ofNat 64 pc ∧
        (st.registers 4#4) = stackpointer ∧
        load64 stackpointer st.memory = returnaddress ∧
        passes_args [a, rc] st ∧
        memory_words a 25 (st.memory) = A ∧
        memory_words rc 24 (st.memory) = round_constants)
      (fun st => st.RIP = returnaddress ∧
        (st.registers 4#4) = (stackpointer + 8) ∧
        memory_words a 25 (st.memory) = keccak_f A ∧
        ∀ j : BitVec 5, 16 ≤ j.toNat → st.vregs j = 0#512)
      (frame [(a, 200)]) := by
  have hrun := sha3_keccak_f1600_x1_avx512_run (rc := rc) (returnaddress := returnaddress)
    (x1_regions_after_pad hr)
  refine ensures_of_noibt sha3_keccak_f1600_x1_avx512_mc_bridge pc (fun _ _ h => h) ?_
  exact ensures_of_returning_value_run_simd [(a, 200)]
    (fun m => memory_words a 25 m = A ∧ memory_words rc 24 m = round_constants)
    (fun simd m => memory_words a 25 m = keccak_f A ∧ ∀ j : BitVec 5, 16 ≤ j.toNat → simd j = 0#512)
    hrun (fun regs _ _ _ _ _ h4 hC _ => ⟨h4, (List.cons.inj hC).1,
      (List.cons.inj (List.cons.inj hC).2).1⟩)
    (fun _ _ _ _ _ _ _ hR _ _ => hR.1)
    (fun _ _ _ _ _ _ hpre hR _ _ => ⟨hpre.1 ▸ hR.2.1 hpre.2, hR.2.2⟩)

/-- The events of a call are a function of the two pointers, the address of the routine, the stack
pointer and the return address, whatever the memory holds. Each load and each store is inside a
region of the statement. -/
theorem SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_SAFE :
    ∃ trace_of : BitVec 64 → BitVec 64 → Nat → BitVec 64 → BitVec 64 → List trace_event,
      ∀ (e : List trace_event) (a rc : BitVec 64) (pc : Nat)
        (stackpointer returnaddress : BitVec 64),
        x1_regions a stackpointer pc sha3_keccak_f1600_x1_avx512_mc.length →
        calls x86 Model.X86.at_ret
          (fun st => holds_code st (BitVec.ofNat 64 pc) sha3_keccak_f1600_x1_avx512_mc ∧
            st.RIP = BitVec.ofNat 64 pc ∧
            (st.registers 4#4) = stackpointer ∧
            load64 stackpointer st.memory = returnaddress ∧
            passes_args [a, rc] st ∧
            st.events = e)
          (fun st => st.RIP = returnaddress ∧
            (st.registers 4#4) = (stackpointer + 8) ∧
            ∃ e2, st.events = e2 ++ e ∧
              e2 = trace_of a rc pc stackpointer returnaddress ∧
              trace_within e2 [(stackpointer, 8), (a, 200), (rc, 192)] [(a, 200)])
          (frame [(a, 200)]) := by
  refine ⟨fun a rc pc sp ra => x1_call_events a rc (pc + 4) sp ra, ?_⟩
  intro e a rc pc stackpointer returnaddress hr
  have hrun := sha3_keccak_f1600_x1_avx512_run (rc := rc) (returnaddress := returnaddress)
    (x1_regions_after_pad hr)
  refine ensures_of_noibt sha3_keccak_f1600_x1_avx512_mc_bridge pc (fun _ _ h => h) ?_
  have hmain := ensures_of_returning_value_run_events (args := [a, rc]) [(a, 200)] e (fun _ => True)
    x1_call_inbounds hrun (fun regs _ _ _ _ _ h4 hC _ => ⟨h4, (List.cons.inj hC).1,
      (List.cons.inj (List.cons.inj hC).2).1⟩)
    (fun _ _ _ _ _ _ _ hR _ _ => hR.1)
  intro st hst
  exact hmain st ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, trivial, hst.2.2.2.2.2⟩

end FrodoAsm.X86
