import Proof.X86.MemOperands
import Proof.X86.WideSound
import Proof.X86.MemFrame
import Proof.X86.Step
import Proof.Common.EventLists

/-!
# What straight-line code computes in the low 64 bits of the vector registers

This file gives what a list of instructions computes for code that keeps one word of 64 bits in
each of the 32 vector registers and writes them at 128 bits, as the AVX-512VL Keccak routine does.
Its instructions are `VMOVQ` between a vector register and memory, the moves and bitwise operations
of 128 bits under a VEX or an EVEX prefix, and the few general ones of a counted loop. The addresses
are in the events as terms of the registers. A register is known to be zero after it is written
with the exclusive or of a register with itself, until another instruction writes it. The zero flag
is known after `SUB` at 32 bits alone.
-/

namespace FrodoAsm.X86

open trace_event

/-! ## The low 64 bits of a register -/

/-- The low 64 bits of a vector register. -/
abbrev low64 (z : BitVec 512) : BitVec 64 := zero_ext z

/-- The low 64 bits of a word of 128 bits that a register is written with. -/
theorem low64_zx (x : BitVec 128) : low64 (zero_ext x) = zero_ext x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [low64, zero_ext, BitVec.getLsbD_setWidth]
  grind

/-- The low 64 bits of a register are those of its lane 0. -/
theorem low64_zlane (z : BitVec 512) : (zero_ext (zlane z 0) : BitVec 64) = low64 z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : i < 128 := by omega
  simp only [low64, zero_ext, BitVec.getLsbD_setWidth, getLsbD_zlane, hi, h, decide_true,
    Bool.true_and, Nat.mul_zero, Nat.zero_add]

/-- The low 64 bits of lane 0 of a repeated word, under zeros, are the word. -/
theorem zx_plow_replicate (x : BitVec 64) :
    (zero_ext (plow 64 (zlane (replicate_to x) 0)) : BitVec 64) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : i < 128 := by omega
  have h' : i < 512 := by omega
  simp only [plow, zero_ext, BitVec.getLsbD_setWidth, getLsbD_zlane, hi, h, h', decide_true,
    Bool.true_and, Nat.mul_zero, Nat.zero_add, getLsbD_replicate_to, Nat.mod_eq_of_lt hi]

/-- The low 64 bits of an exclusive or. -/
theorem zx_xor (x y : BitVec 128) :
    (zero_ext ((x ^^^ y)) : BitVec 64) = (zero_ext x : BitVec 64) ^^^ (zero_ext y : BitVec 64) :=
  BitVec.setWidth_xor ..

/-- The low 64 bits of `VPROLQ` of 128 bits. -/
theorem zx_each2_rol (k : Nat) (x : BitVec 128) :
    (zero_ext (each2 (fun (z : BitVec 64) => BitVec.rotateLeft z k) x : BitVec 128) : BitVec 64) =
      BitVec.rotateLeft (zero_ext x : BitVec 64) k := by
  simp only [each2_eq, glue, bits_at, zero_ext]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  grind

/-- The low 64 bits of `VPTERNLOGQ` are the `truth_table` of the low 64 bits. -/
theorem zx_truth_table (imm : BitVec 8) (x y z : BitVec 128) :
    (zero_ext (truth_table imm x y z) : BitVec 64) =
      truth_table imm (zero_ext x) (zero_ext y) (zero_ext z) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, getLsbD_truth_table, zero_ext]
  grind

/-! ## The state and its step -/

/-- The general registers, the low 64 bits of the vector registers, whether a vector register is
known to be zero, the zero flag where it is known, the memory and the events, the latest first. -/
structure lane_state where
  /-- The general registers. -/
  regs : BitVec 4 → BitVec 64
  /-- The low 64 bits of the vector registers. -/
  lane : BitVec 5 → BitVec 64
  /-- Whether all the bits of a vector register are known to be zero. -/
  zero : BitVec 5 → Bool
  /-- The zero flag where it is known. -/
  zf : Option Bool
  /-- The memory. -/
  mem : Memory
  /-- The events, the latest first. -/
  ev : List trace_event

/-- The class of instructions. -/
def lane_class : instruction → Bool
  | VMOVQ (VecReg _ V128) (InMem M64 _)
  | VMOVQ (InMem M64 _) (VecReg _ V128) => true
  | VMOVDQA (VecReg _ V128) (VecReg _ V128)
  | VMOVDQA64 (VecReg _ V128) (VecReg _ V128) => true
  | VPXOR (VecReg _ V128) (VecReg _ V128)
      (VecReg _ V128)
  | VPXORQ (VecReg _ V128) (VecReg _ V128)
      (VecReg _ V128) => true
  | VPROLQ (VecReg _ V128) (VecReg _ V128) (Imm8 _) =>
    true
  | VPTERNLOGQ (VecReg _ V128) (VecReg _ V128)
      (VecReg _ V128) (Imm8 _) => true
  | MOV (GenReg _ G32) (Imm32 _) => true
  | ADD (GenReg _ G64) (Imm8 _) => true
  | SUB (GenReg _ G32) (Imm8 _) => true
  | _ => false

/-- A write of a vector register, with whether it is known to be zero. -/
def lane_state.put (v : lane_state) (d : BitVec 5) (x : BitVec 64) (z : Bool) : lane_state :=
  { v with lane := upd v.lane d x, zero := upd v.zero d z }

/-- The state after an instruction of the class. It is not that of the model for another
instruction. -/
def lane_step (i : instruction) (v : lane_state) : lane_state :=
  match i with
  | VMOVQ (VecReg d V128) (InMem M64 a) =>
    { v.put d (load64 (mem_address v.regs a) v.mem) false with
      ev := Loads (mem_address v.regs a) 8 :: v.ev }
  | VMOVQ (InMem M64 a) (VecReg s V128) =>
    { v with
      mem := store64 (mem_address v.regs a) (v.lane s) v.mem
      ev := Stores (mem_address v.regs a) 8 :: v.ev }
  | VMOVDQA (VecReg d V128) (VecReg a V128)
  | VMOVDQA64 (VecReg d V128) (VecReg a V128) =>
    v.put d (v.lane a) false
  | VPXOR (VecReg d V128) (VecReg a V128)
      (VecReg b V128)
  | VPXORQ (VecReg d V128) (VecReg a V128)
      (VecReg b V128) => v.put d (v.lane a ^^^ v.lane b) (decide (a = b))
  | VPROLQ (VecReg d V128) (VecReg a V128) (Imm8 i) =>
    v.put d (BitVec.rotateLeft (v.lane a) (i.toNat % 64)) false
  | VPTERNLOGQ (VecReg d V128) (VecReg a V128)
      (VecReg b V128) (Imm8 i) =>
    v.put d (truth_table i (v.lane d) (v.lane a) (v.lane b)) false
  | MOV (GenReg d G32) (Imm32 x) => { v with regs := upd v.regs d (zero_ext x) }
  | ADD (GenReg d G64) (Imm8 x) =>
    { v with regs := upd v.regs d (v.regs d + sign_ext x), zf := none }
  | SUB (GenReg d G32) (Imm8 x) =>
    { v with
      regs := upd v.regs d (zero_ext ((zero_ext (v.regs d) : BitVec 32) - sign_ext x))
      zf := some (decide ((zero_ext (v.regs d) : BitVec 32) = sign_ext x)) }
  | _ => v

/-- `lane_rel simd fl v`: the vector registers `simd` and the zero flag `fl` are those of `v`. -/
structure lane_rel (simd : BitVec 5 → BitVec 512) (fl : Bool) (v : lane_state) : Prop where
  /-- The low 64 bits. -/
  low : ∀ j : BitVec 5, low64 (simd j) = v.lane j
  /-- The registers that are known to be zero. -/
  zeros : ∀ j : BitVec 5, v.zero j = true → simd j = 0#512
  /-- The zero flag. -/
  flag : zf_holds v.zf fl

/-- `lane_like w v`: the state `w` of whole registers has the fields of `v`. -/
structure lane_like (w : wide_state) (v : lane_state) : Prop where
  /-- The general registers. -/
  regs : w.regs = v.regs
  /-- The memory. -/
  mem : w.mem = v.mem
  /-- The events. -/
  ev : w.ev = v.ev
  /-- The vector registers and the zero flag. -/
  rel : ∀ z : Bool, zf_holds w.zf z → lane_rel w.zmm z v

/-- The instruction `i` is of `wide_class`, and `wide_step i` computes `lane_step i`. -/
def lane_sound (i : instruction) : Prop :=
  wide_class i = true ∧ ∀ (v : lane_state) (simd : BitVec 5 → BitVec 512) (fl : Bool),
    lane_rel simd fl v →
      lane_like (wide_step i ⟨v.regs, simd, some fl, v.mem, v.ev⟩) (lane_step i v)

/-- The relation after a write of 128 bits to a register with zeros above. -/
theorem lane_rel_put {simd : BitVec 5 → BitVec 512} {fl : Bool} {v : lane_state}
    (h : lane_rel simd fl v) {d : BitVec 5} {x : BitVec 128} {y : BitVec 64} {z : Bool}
    (hx : (zero_ext x : BitVec 64) = y) (hz : z = true → x = 0#128) :
    lane_rel (upd simd d (zero_ext x)) fl (v.put d y z) := by
  refine ⟨fun j => ?_, fun j hj => ?_, h.flag⟩
  · by_cases hd : j = d
    · -- The register that is written.
      subst hd
      show low64 (upd simd j (zero_ext x) j) = upd v.lane j y j
      rw [upd_same, upd_same, low64_zx, hx]
    · -- Another register.
      show low64 (upd simd d (zero_ext x) j) = upd v.lane d y j
      rw [upd_ne _ _ _ _ hd, upd_ne _ _ _ _ hd, h.low]
  · have hj' : upd v.zero d z j = true := hj
    by_cases hd : j = d
    · -- The register that is written.
      subst hd
      rw [upd_same] at hj'
      rw [upd_same, hz hj']
      exact BitVec.setWidth_zero ..
    · -- Another register.
      rw [upd_ne _ _ _ _ hd] at hj'
      rw [upd_ne _ _ _ _ hd, h.zeros j hj']

/-- Two states that differ in the registers, the memory and the events have one relation. -/
theorem lane_rel_congr {simd : BitVec 5 → BitVec 512} {fl : Bool} {v w : lane_state}
    (h : lane_rel simd fl v) (h1 : w.lane = v.lane) (h2 : w.zero = v.zero) (h3 : w.zf = v.zf) :
    lane_rel simd fl w :=
  ⟨fun j => h1 ▸ h.low j, fun j hj => h.zeros j (h2 ▸ hj), h3 ▸ h.flag⟩

/-- The low 64 bits of lane 0 of a register that is in the relation. -/
theorem lane_rel.xmm {simd : BitVec 5 → BitVec 512} {fl : Bool} {v : lane_state}
    (h : lane_rel simd fl v) (j : BitVec 5) : (zero_ext (zlane (simd j) 0) : BitVec 64) = v.lane j :=
  (low64_zlane _).trans (h.low j)

/-- The relation at a flag that is known to be `fl`. -/
theorem lane_rel.kept {simd : BitVec 5 → BitVec 512} {fl z : Bool} {v : lane_state}
    (h : lane_rel simd fl v) (hz : zf_holds (some fl) z) : lane_rel simd z v :=
  hz fl rfl ▸ h

/-- `lane_write` proves the step of an instruction that writes a vector register from registers. -/
macro "lane_write" h:ident : tactic => `(tactic| (
  refine ⟨rfl, fun v simd fl $h => ⟨rfl, rfl, rfl, fun z hz =>
    lane_rel_put (lane_rel.kept $h hz) ?_ ?_⟩⟩))

/-- The step of `VMOVDQA` between registers. -/
theorem lane_sound_VMOVDQA {d a : BitVec 5} :
    lane_sound (VMOVDQA (VecReg d V128) (VecReg a V128)) := by
  lane_write h
  · exact h.xmm a
  · exact nofun

/-- The step of `VMOVDQA64` between registers. -/
theorem lane_sound_VMOVDQA64 {d a : BitVec 5} :
    lane_sound (VMOVDQA64 (VecReg d V128) (VecReg a V128)) := by
  lane_write h
  · exact h.xmm a
  · exact nofun

/-- The step of `VPXOR` at three registers. -/
theorem lane_sound_VPXOR {d a b : BitVec 5} :
    lane_sound (VPXOR (VecReg d V128) (VecReg a V128) (VecReg b V128)) := by
  lane_write h
  · exact (zx_xor _ _).trans (congr (congrArg _ (h.xmm a)) (h.xmm b))
  · intro hab
    rw [of_decide_eq_true hab]
    exact BitVec.xor_self

/-- The step of `VPXORQ` at three registers. -/
theorem lane_sound_VPXORQ {d a b : BitVec 5} :
    lane_sound (VPXORQ (VecReg d V128) (VecReg a V128) (VecReg b V128)) := by
  lane_write h
  · exact (zx_xor _ _).trans (congr (congrArg _ (h.xmm a)) (h.xmm b))
  · intro hab
    rw [of_decide_eq_true hab]
    exact BitVec.xor_self

/-- The step of `VPROLQ` at two registers and an immediate. -/
theorem lane_sound_VPROLQ {d a : BitVec 5} {i : BitVec 8} :
    lane_sound (VPROLQ (VecReg d V128) (VecReg a V128) (Imm8 i)) := by
  lane_write h
  · exact (zx_each2_rol _ _).trans (congrArg (BitVec.rotateLeft · _) (h.xmm a))
  · exact nofun

/-- The step of `VPTERNLOGQ` at three registers and an immediate. -/
theorem lane_sound_VPTERNLOGQ {d a b : BitVec 5} {i : BitVec 8} :
    lane_sound (VPTERNLOGQ (VecReg d V128) (VecReg a V128) (VecReg b V128) (Imm8 i)) := by
  lane_write h
  · rw [zx_truth_table, h.xmm, h.xmm]
    exact congrArg _ (h.xmm b)
  · exact nofun

/-- The step of `VMOVQ` from memory. -/
theorem lane_sound_load {d : BitVec 5} {a : address_form} :
    lane_sound (VMOVQ (VecReg d V128) (InMem M64 a)) :=
  ⟨rfl, fun _ _ _ h => ⟨rfl, rfl, rfl, fun _ hz =>
    lane_rel_congr (lane_rel_put (z := false) (h.kept hz) (zx_plow_replicate _) nofun) rfl rfl rfl⟩⟩

/-- The step of `VMOVQ` to memory. -/
theorem lane_sound_store {a : address_form} {s : BitVec 5} :
    lane_sound (VMOVQ (InMem M64 a) (VecReg s V128)) :=
  ⟨rfl, fun _ _ _ h => ⟨rfl, congrArg (store64 _ · _) (h.xmm s), rfl, fun _ hz =>
    lane_rel_congr (h.kept hz) rfl rfl rfl⟩⟩

/-- The low 32 bits of a word with its sign extended to 64 bits. -/
theorem zx_sx {n : Nat} (x : BitVec n) :
    (x.signExtend 64).setWidth 32 = x.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, show i < 64 by omega,
    decide_true, Bool.true_and]

/-- The step of a move of 32 bits. -/
theorem lane_sound_MOV32 {d : BitVec 4} {x : BitVec 32} :
    lane_sound (MOV (GenReg d G32) (Imm32 x)) := by
  refine ⟨rfl, fun v _ _ h => ⟨congrArg (upd v.regs d) ?_, rfl, rfl, fun _ hz =>
    lane_rel_congr (h.kept hz) rfl rfl rfl⟩⟩
  exact congrArg (BitVec.setWidth 64) ((zx_sx x).trans (BitVec.signExtend_eq x))

/-- The step of `ADD` of an immediate. -/
theorem lane_sound_ADD {d : BitVec 4} {x : BitVec 8} :
    lane_sound (ADD (GenReg d G64) (Imm8 x)) :=
  ⟨rfl, fun _ _ _ h => ⟨rfl, rfl, rfl, fun _ _ => ⟨h.low, h.zeros, nofun⟩⟩⟩

/-- The step of `SUB` of an immediate at 32 bits. -/
theorem lane_sound_SUB {d : BitVec 4} {x : BitVec 8} :
    lane_sound (SUB (GenReg d G32) (Imm8 x)) := by
  have e : ∀ y : BitVec 64, (y - x.signExtend 64).setWidth 32 = y.setWidth 32 - x.signExtend 32 :=
    fun y => by
      rw [← zx_sx x]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
      omega
  refine ⟨rfl, fun v _ _ h => ⟨congrArg (upd v.regs d) (congrArg (BitVec.setWidth 64) (e _)),
    rfl, rfl, fun z hz => ⟨h.low, h.zeros, fun b hb => ?_⟩⟩⟩
  rw [hz _ rfl, ← Option.some.inj hb, decide_eq_decide]
  show ((v.regs d - x.signExtend 64).setWidth 32).setWidth 64 = 0#64 ↔
    (v.regs d).setWidth 32 = x.signExtend 32
  rw [e]
  generalize (v.regs d).setWidth 32 = p
  generalize x.signExtend 32 = q
  have hp := p.isLt
  have hq := q.isLt
  simp only [BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- Every instruction of the class: the lemma of its constructor. The proof takes the alternatives
of `lane_class` in their order. -/
theorem lane_step_sound {i : instruction} (h : lane_class i = true) : lane_sound i := by
  unfold lane_class at h
  split at h
  · exact lane_sound_load
  · exact lane_sound_store
  · exact lane_sound_VMOVDQA
  · exact lane_sound_VMOVDQA64
  · exact lane_sound_VPXOR
  · exact lane_sound_VPXORQ
  · exact lane_sound_VPROLQ
  · exact lane_sound_VPTERNLOGQ
  · exact lane_sound_MOV32
  · exact lane_sound_ADD
  · exact lane_sound_SUB
  · -- An instruction that the class refuses.
    exact absurd h Bool.false_ne_true

/-! ## The events, the memory and the registers of a run -/

/-- The state after a list of instructions. -/
def lane_run : List instruction → lane_state → lane_state
  | [], v => v
  | i :: is, v => lane_run is (lane_step i v)

/-- The events of `lane_step` of an instruction at the registers `r`, the latest first. -/
def lane_events (r : BitVec 4 → BitVec 64) : instruction → List trace_event
  | VMOVQ (VecReg _ V128) (InMem M64 a) => [Loads (mem_address r a) 8]
  | VMOVQ (InMem M64 a) (VecReg _ V128) =>
    [Stores (mem_address r a) 8]
  | _ => []

/-- A step of an instruction of the class adds the events of it before those of the state. -/
theorem lane_step_ev {i : instruction} (h : lane_class i = true) (v : lane_state) :
    (lane_step i v).ev = lane_events v.regs i ++ v.ev := by
  unfold lane_class at h
  split at h <;> first | rfl | exact absurd h Bool.false_ne_true

/-- The events of a run, the latest first. -/
def lane_trace : List instruction → lane_state → List trace_event
  | [], _ => []
  | i :: is, v => lane_trace is (lane_step i v) ++ lane_events v.regs i

/-- A run adds its events before those of the state. -/
theorem lane_run_ev {is : List instruction} (h : is.all lane_class = true) (v : lane_state) :
    (lane_run is v).ev = lane_trace is v ++ v.ev := by
  induction is generalizing v with
  | nil =>
    rfl
  | cons i is ih =>
    -- The events of the rest, by `ih`, before those of `i`.
    have hi : lane_class i = true := (Bool.and_eq_true_iff.1 h).1
    have hrest : is.all lane_class = true := (Bool.and_eq_true_iff.1 h).2
    calc (lane_run is (lane_step i v)).ev
        = lane_trace is (lane_step i v) ++ (lane_step i v).ev := ih hrest (lane_step i v)
      _ = lane_trace is (lane_step i v) ++ (lane_events v.regs i ++ v.ev) := by rw [lane_step_ev hi]
      _ = lane_trace is (lane_step i v) ++ lane_events v.regs i ++ v.ev :=
          (List.append_assoc _ _ _).symm

/-- The events of a run are those that it adds. -/
theorem lane_trace_of_ev {is : List instruction} (h : is.all lane_class = true) {v : lane_state}
    {evs : List trace_event} (hev : (lane_run is v).ev = evs ++ v.ev) : lane_trace is v = evs :=
  List.append_cancel_right ((lane_run_ev h v).symm.trans hev)

/-- A step of an instruction of the class whose stores are inside the regions `ws` leaves the memory
outside them. -/
theorem lane_step_agrees {i : instruction} (h : lane_class i = true) {v : lane_state}
    {rr ws : List (BitVec 64 × Nat)} (hin : trace_within (lane_events v.regs i) rr ws) :
    agrees_outside ws v.mem (lane_step i v).mem := by
  unfold lane_class at h
  split at h <;>
    first
    | exact agrees_outside_refl ws v.mem
    | exact agrees_outside_of_store hin
    | exact absurd h Bool.false_ne_true

/-- A run whose stores are inside the regions `ws` leaves the memory outside them. -/
theorem lane_run_agrees {is : List instruction} (h : is.all lane_class = true) {v : lane_state}
    {rr ws : List (BitVec 64 × Nat)} (hin : trace_within (lane_trace is v) rr ws) :
    agrees_outside ws v.mem (lane_run is v).mem := by
  induction is generalizing v with
  | nil =>
    exact agrees_outside_refl ws v.mem
  | cons i is ih =>
    -- The step of `i`, and then the rest, by `ih`.
    have hi : lane_class i = true := (Bool.and_eq_true_iff.1 h).1
    have hrest : is.all lane_class = true := (Bool.and_eq_true_iff.1 h).2
    have hins : trace_within (lane_trace is (lane_step i v)) rr ws ∧
        trace_within (lane_events v.regs i) rr ws :=
      (trace_within_append _ _ rr ws).1 hin
    exact agrees_outside_trans (lane_step_agrees hi hins.2) (ih hrest hins.1)

/-! ## The run -/

/-- The run of a list of instructions of the class, in continuation form, from a state at offset `o`
of a code in its memory to a state at offset `o'`. -/
theorem surely_lane_run {code : List (BitVec 8)} {pc o o' : Nat} {is : List instruction}
    (hdec : straight_decoded code o is o') (hall : is.all lane_class = true)
    {rr ws : List (BitVec 64 × Nat)}
    (hno : ∀ r : BitVec 64 × Nat, r ∈ ws → no_overlap (BitVec.ofNat 64 pc, code.length) r)
    (Q : X86State → Prop) (v : lane_state) (simd : BitVec 5 → BitVec 512)
    (masks : BitVec 3 → BitVec 64) (fl : Bool) (hrel : lane_rel simd fl v)
    (hin : trace_within (lane_trace is v) rr ws)
    (hcode : holds_code ⟨BitVec.ofNat 64 pc + BitVec.ofNat 64 o, v.regs, simd, masks, fl, v.mem,
      v.ev⟩ (BitVec.ofNat 64 pc) code)
    (hQ : ∀ (simd' : BitVec 5 → BitVec 512) (fl' : Bool),
      lane_rel simd' fl' (lane_run is v) →
      surely x86_body Q ⟨BitVec.ofNat 64 pc + BitVec.ofNat 64 o', (lane_run is v).regs, simd', masks,
        fl', (lane_run is v).mem, (lane_run is v).ev⟩) :
    surely x86_body Q
      ⟨BitVec.ofNat 64 pc + BitVec.ofNat 64 o, v.regs, simd, masks, fl, v.mem, v.ev⟩ := by
  induction hdec generalizing v simd fl with
  | nil o =>
    -- No instruction: the state is that of `hQ`.
    exact hQ simd fl hrel
  | @cons o n o' l i is hl hd _ ih =>
    -- o is the offset of i, l its bytes, and o' the offset after the list.
    have hi : lane_class i = true := (Bool.and_eq_true_iff.1 hall).1
    have hrest : is.all lane_class = true := (Bool.and_eq_true_iff.1 hall).2
    have hins : trace_within (lane_trace is (lane_step i v)) rr ws ∧
        trace_within (lane_events v.regs i) rr ws :=
      (trace_within_append _ _ rr ws).1 hin
    have hagree := lane_step_agrees hi hins.2
    refine surely_x86_step_at (BitVec.ofNat 64 pc) code o l hcode hl rfl hd
      (fun e => by rw [e] at hi; cases hi) ?_
    obtain ⟨hc, hs⟩ := lane_step_sound hi
    obtain ⟨h1, h2, h3, h4⟩ := hs v simd fl hrel
    refine after_mono ?_ (wide_step_sound hc _ v.regs simd masks fl v.mem v.ev (some fl)
      fun _ hb => Option.some.inj hb)
    rintro s' ⟨fl', rfl, hz⟩
    rw [h1, h2, h3]
    exact ih hrest (lane_step i v) _ fl' (h4 fl' hz) hins.1
      (holds_code_of_agrees_outside hcode hagree hno) hQ

end FrodoAsm.X86
