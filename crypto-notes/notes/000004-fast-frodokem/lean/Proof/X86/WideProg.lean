import Proof.X86.Step
import Proof.Model.X86Forms
import Proof.X86.WideAt
import Proof.X86.Leaf
import Proof.X86.DecodeAppend
import Proof.X86.ValueRunReturning
import Proof.X86.Routines.StraightLine

/-!
# Routines as programs of lists, loops and jumps forward

`prog` is the shape of a routine. `routine_ok` computes that the bytes of a routine decode to a
program, and that the arguments of a call decide every address and every jump. `runs` is what a
program does to a `wide_state`, and `reaches` has a rule for each shape. `prog_correct` and
`prog_safe` are the two statements of a routine, over the step relation of the model, from
`routine_ok` and one `reaches`. The function of the events in the second is the events of some run
from the same arguments, which `known_prog_sound` shows to be those of every run.
-/

namespace FrodoAsm.X86

open trace_event

/-! ## Operands, for lists of instructions -/

namespace Wide

/-- A general register. -/
abbrev R (r : BitVec 4) : operand := GenReg r G64
/-- The low 32 bits of a general register. -/
abbrev E (r : BitVec 4) : operand := GenReg r G32
/-- The low 128 bits of a vector register. -/
abbrev X (r : BitVec 5) : operand := VecReg r V128
/-- The low 256 bits of a vector register. -/
abbrev Y (r : BitVec 5) : operand := VecReg r V256
/-- A vector register. -/
abbrev Z (r : BitVec 5) : operand := VecReg r V512
/-- A base and a displacement. -/
abbrev A (b : BitVec 4) (d : BitVec 64) : address_form := Ea b none d
/-- A base, an index times `2 ^ k` and a displacement. -/
abbrev AX (b i : BitVec 4) (k : BitVec 2) (d : BitVec 64) : address_form :=
  Ea b (some (i, k)) d

end Wide

/-! ## Programs -/

/-- A list of instructions; two programs in turn; a loop, which is its body from offset `top` and
then `JNE` to `top`, which ends at offset `done`; a jump to offset `done` over a body that starts at
offset `top` and runs where the zero flag is `eq`; a store of a register at word `k`
from the stack pointer; and a load from there by way of the vector register `x`. -/
inductive prog where
  | run (is : List instruction)
  | seq (p q : prog)
  | loop (top done : Nat) (body : prog)
  | skip (eq : Bool) (top done : Nat) (body : prog)
  | put (k : Nat) (r : BitVec 4)
  | get (r : BitVec 4) (k : Nat) (x : BitVec 5)

/-- Word `k` from the stack pointer. -/
def slot_operand (k : Nat) : operand :=
  InMem M64 (Ea 4 none (BitVec.ofNat 64 (8 * k)))

/-- The store of `prog.put`. -/
def put_instruction (k : Nat) (r : BitVec 4) : instruction :=
  MOV (slot_operand k) (GenReg r G64)

/-- The two instructions of `prog.get`. -/
def get_instructions (r : BitVec 4) (k : Nat) (x : BitVec 5) : List instruction :=
  [VPBROADCASTQ (VecReg x V128) (slot_operand k),
    VMOVQ (GenReg r G64) (VecReg x V128)]

/-- The instruction at the head of the bytes `l`, and its bytes. -/
def lay_one (l : List (BitVec 8)) : Option (instruction × List (BitVec 8)) :=
  match decode (l.take 15) with
  | some (_, r) =>
    match decode (l.take ((l.take 15).length - r.length)) with
    | some (i, []) => some (i, l.take ((l.take 15).length - r.length))
    | _ => none
  | none => none

/-- What `lay_one` gives is an instruction and its bytes, which the list starts with. -/
theorem lay_one_sound {l b : List (BitVec 8)} {i : instruction} (h : lay_one l = some (i, b)) :
    decodes_to b i ∧ ∃ n, l.take n = b := by
  unfold lay_one at h
  split at h
  · split at h
    · rename_i hd
      cases h
      exact ⟨decodes_to_of_decode hd, _, rfl⟩
    · cases h
  · cases h

/-- The offset and the bytes after the instructions `is`, where the bytes `l` at offset `o` start
with them. -/
def lay_list : List instruction → Nat → List (BitVec 8) → Option (Nat × List (BitVec 8))
  | [], o, l => some (o, l)
  | i :: is, o, l =>
    match lay_one l with
    | some (j, b) => if j = i then lay_list is (o + b.length) (l.drop b.length) else none
    | none => none

/-- A code has the instructions that `lay_list` reads. -/
theorem lay_list_sound {code : List (BitVec 8)} {is : List instruction} {o o' : Nat}
    {l' : List (BitVec 8)} (h : lay_list is o (code.drop o) = some (o', l')) :
    straight_decoded code o is o' ∧ l' = code.drop o' := by
  induction is generalizing o with
  | nil =>
    cases h
    exact ⟨.nil _, rfl⟩
  | cons i is ih =>
    unfold lay_list at h
    split at h
    · rename_i j b hb
      split at h
      · rename_i hj
        subst hj
        rw [List.drop_drop] at h
        obtain ⟨hd, n, hn⟩ := lay_one_sound hb
        exact ⟨.cons hn hd (ih h).1, (ih h).2⟩
      · cases h
    · cases h

/-- The condition of the jump that is not taken where the zero flag is `eq`. -/
def unless_zf : Bool → condition
  | true => .IfNotZero
  | false => .IfZero

/-- The condition and the displacement of a jump. -/
def jump_offset : instruction → Option (condition × BitVec 64)
  | JCC c (Imm8 i) => some (c, sign_ext i)
  | JCC c (Imm32 i) => some (c, sign_ext i)
  | _ => none

/-- An instruction that has a condition and a displacement is that jump. -/
theorem jump_offset_sound {j : instruction} {c : condition} {w : BitVec 64}
    (h : jump_offset j = some (c, w)) :
    ∃ op, j = JCC c op ∧ ((∃ i : BitVec 8, op = Imm8 i ∧ w = sign_ext i) ∨
      ∃ i : BitVec 32, op = Imm32 i ∧ w = sign_ext i) := by
  unfold jump_offset at h
  split at h
  · cases h
    exact ⟨_, rfl, .inl ⟨_, rfl, rfl⟩⟩
  · cases h
    exact ⟨_, rfl, .inr ⟨_, rfl, rfl⟩⟩
  · cases h

/-- The offset and the bytes after the program `p`, where the bytes `l` at offset `o` start with
it and its instructions are of the class. -/
def lay : prog → Nat → List (BitVec 8) → Option (Nat × List (BitVec 8))
  | .run is, o, l => if is.all wide_class = true then lay_list is o l else none
  | .seq p q, o, l =>
    match lay p o l with
    | some (o1, l1) => lay q o1 l1
    | none => none
  | .loop top done body, o, l =>
    match lay body o l with
    | some (o1, l1) =>
      match lay_one l1 with
      | some (j, b) =>
        if top = o ∧ o1 + b.length = done ∧
            jump_offset j = some (.IfNotZero, BitVec.ofNat 64 top - BitVec.ofNat 64 done) then
          some (done, l1.drop b.length)
        else none
      | none => none
    | none => none
  | .skip eq top done body, o, l =>
    match lay_one l with
    | some (j, b) =>
      match lay body (o + b.length) (l.drop b.length) with
      | some (o1, l1) =>
        if o + b.length = top ∧ o1 = done ∧
            jump_offset j = some (unless_zf eq, BitVec.ofNat 64 done - BitVec.ofNat 64 top) then
          some (done, l1)
        else none
      | none => none
    | none => none
  | .put k r, o, l => lay_list [put_instruction k r] o l
  | .get r k x, o, l => lay_list (get_instructions r k x) o l

/-- The code has the program from an offset to an offset. -/
inductive laid (code : List (BitVec 8)) : prog → Nat → Nat → Prop
  | run {is o o'} (h : straight_decoded code o is o') (hall : is.all wide_class = true) :
    laid code (.run is) o o'
  | seq {p q o o1 o'} (hp : laid code p o o1) (hq : laid code q o1 o') : laid code (.seq p q) o o'
  | loop {top done body o1 n l op w} (hb : laid code body top o1)
    (hl : (code.drop o1).take n = l) (hd : decodes_to l (JCC .IfNotZero op))
    (hop : (∃ i : BitVec 8, op = Imm8 i ∧ w = sign_ext i) ∨
      ∃ i : BitVec 32, op = Imm32 i ∧ w = sign_ext i)
    (ho : o1 + l.length = done) (ht : BitVec.ofNat 64 done + w = BitVec.ofNat 64 top) :
    laid code (.loop top done body) top done
  | skip {eq top done body o n l op w} (hb : laid code body top done)
    (hl : (code.drop o).take n = l) (hd : decodes_to l (JCC (unless_zf eq) op))
    (hop : (∃ i : BitVec 8, op = Imm8 i ∧ w = sign_ext i) ∨
      ∃ i : BitVec 32, op = Imm32 i ∧ w = sign_ext i)
    (ho : o + l.length = top) (ht : BitVec.ofNat 64 top + w = BitVec.ofNat 64 done) :
    laid code (.skip eq top done body) o done
  | put {k r o o'} (h : straight_decoded code o [put_instruction k r] o') :
    laid code (.put k r) o o'
  | get {k r x o o'} (h : straight_decoded code o (get_instructions r k x) o') :
    laid code (.get r k x) o o'

/-- A code has the program that `lay` reads. -/
theorem lay_sound {code : List (BitVec 8)} {p : prog} {o o' : Nat} {l' : List (BitVec 8)}
    (h : lay p o (code.drop o) = some (o', l')) : laid code p o o' ∧ l' = code.drop o' := by
  have ht : ∀ a c : BitVec 64, a + (c - a) = c := fun a c => by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  induction p generalizing o o' l' with
  | put k r => exact ⟨.put (lay_list_sound h).1, (lay_list_sound h).2⟩
  | get r k x => exact ⟨.get (lay_list_sound h).1, (lay_list_sound h).2⟩
  | skip eq top done body ih =>
    unfold lay at h
    split at h
    · rename_i j b hj
      rw [List.drop_drop] at h
      split at h
      · rename_i o1 l1 h1
        obtain ⟨hb, rfl⟩ := ih h1
        split at h
        · rename_i hc
          obtain ⟨rfl, rfl, hoff⟩ := hc
          cases h
          obtain ⟨hd, n, hn⟩ := lay_one_sound hj
          refine ⟨?_, rfl⟩
          obtain ⟨op, rfl, hop⟩ := jump_offset_sound hoff
          exact .skip hb hn hd hop rfl (ht _ _)
        · cases h
      · cases h
    · cases h
  | run is =>
    unfold lay at h
    split at h
    · rename_i hall
      exact ⟨.run (lay_list_sound h).1 hall, (lay_list_sound h).2⟩
    · cases h
  | seq p q ihp ihq =>
    unfold lay at h
    split at h
    · rename_i o1 l1 h1
      obtain ⟨hp, rfl⟩ := ihp h1
      exact ⟨.seq hp (ihq h).1, (ihq h).2⟩
    · cases h
  | loop top done body ih =>
    unfold lay at h
    split at h
    · rename_i o1 l1 h1
      obtain ⟨hb, rfl⟩ := ih h1
      split at h
      · rename_i j b hj
        split at h
        · rename_i hc
          obtain ⟨rfl, rfl, hoff⟩ := hc
          cases h
          obtain ⟨hd, n, hn⟩ := lay_one_sound hj
          refine ⟨?_, List.drop_drop ..⟩
          obtain ⟨op, rfl, hop⟩ := jump_offset_sound hoff
          exact .loop hb hn hd hop rfl (ht _ _)
        · cases h
      · cases h
    · cases h

/-! ## Runs -/

/-- Where a routine runs: the address of its code, and the address and the count of the words of
its frame. -/
structure site where
  /-- The address of the code. -/
  pc : Nat
  /-- The address of the frame. -/
  base : BitVec 64
  /-- The count of the words of the frame. -/
  size : Nat

/-- The address at offset `o` of the code. -/
abbrev site.at (c : site) (o : Nat) : BitVec 64 := BitVec.ofNat 64 c.pc + BitVec.ofNat 64 o

/-- Word `k` of the frame. -/
def site.slot (c : site) (m : Memory) (k : Nat) : BitVec 64 :=
  load64 (c.base + BitVec.ofNat 64 (8 * k)) m

/-- The memory with word `k` of the frame written. -/
def site.store (c : site) (m : Memory) (k : Nat) (x : BitVec 64) : Memory :=
  store64 (c.base + BitVec.ofNat 64 (8 * k)) x m

/-- A word of the frame after a store to a word of it. -/
theorem slot_store (c : site) (m : Memory) {k j : Nat} (x : BitVec 64) (hk : k < 512)
    (hj : j < 512) : c.slot (c.store m k x) j = if j = k then x else c.slot m j := by
  unfold site.slot site.store
  split
  · subst j
    exact load_store64 ..
  · exact load64_of_agrees_outside_part
      (off := 8 * k) (k := 8)
      (agrees_outside_store64 (agrees_outside_refl _ m) 0 x (List.mem_singleton.2 rfl)
        (BitVec.add_zero _).symm (Nat.le_refl 8)) (8 * j)
      (by omega) (by omega) (by omega)

/-- The words of the frame are kept by stores outside it. -/
theorem slot_of_agrees (c : site) {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : agrees_outside rs m m') (hno : ∀ q, q ∈ rs → no_overlap (c.base, 8 * c.size) q)
    (k : Nat) (hk : k < c.size) : c.slot m' k = c.slot m k :=
  load64_of_agrees_outside_offset h hno _ (by omega)

/-- The state after `prog.put`. -/
def site.put (c : site) (v : wide_state) (k : Nat) (r : BitVec 4) : wide_state :=
  { v with
    mem := c.store v.mem k (v.regs r)
    ev := Stores (c.base + BitVec.ofNat 64 (8 * k)) 8 :: v.ev }

/-- The state after `prog.get`. -/
def site.get (c : site) (v : wide_state) (r : BitVec 4) (k : Nat) (x : BitVec 5) : wide_state :=
  { v with
    regs := upd v.regs r (c.slot v.mem k)
    zmm := upd v.zmm x (wdup V128 (pdup 64) (replicate_to (c.slot v.mem k)))
    ev := Loads (c.base + BitVec.ofNat 64 (8 * k)) 8 :: v.ev }

/-- `runs pc rr ws p v w`: the program `p` goes from `v` to `w`, with each load inside a region of
`rr` and each store inside a region of `ws`, and only `prog.put` changes the frame. -/
inductive runs (pc : site) (rr ws : List (BitVec 64 × Nat)) : prog → wide_state → wide_state → Prop
  | run {is v evs} (hev : (wide_run is v).ev = evs ++ v.ev)
    (hin : trace_within evs rr ws)
    (hfr : ∀ k, k < pc.size → pc.slot (wide_run is v).mem k = pc.slot v.mem k) :
    runs pc rr ws (.run is) v (wide_run is v)
  | seq {p q v x w} (hp : runs pc rr ws p v x) (hq : runs pc rr ws q x w) :
    runs pc rr ws (.seq p q) v w
  | last {top done body v x} (hb : runs pc rr ws body v x) (hz : x.zf = some true) :
    runs pc rr ws (.loop top done body) v
      (x.jump (pc.at done) (pc.at done))
  | more {top done body v x w} (hb : runs pc rr ws body v x) (hz : x.zf = some false)
    (hr : runs pc rr ws (.loop top done body)
      (x.jump (pc.at done) (pc.at top)) w) :
    runs pc rr ws (.loop top done body) v w
  | over {eq top done body v} (hz : v.zf = some (!eq)) :
    runs pc rr ws (.skip eq top done body) v (v.jump (pc.at top) (pc.at done))
  | into {eq top done body v w} (hz : v.zf = some eq)
    (hb : runs pc rr ws body (v.jump (pc.at top) (pc.at top)) w) :
    runs pc rr ws (.skip eq top done body) v w
  | put {k r v} (hsp : v.regs 4#4 = pc.base) (hk : k < pc.size)
    (hin : trace_within [Stores (pc.base + BitVec.ofNat 64 (8 * k)) 8] rr ws) :
    runs pc rr ws (.put k r) v (pc.put v k r)
  | get {k r x v} (hsp : v.regs 4#4 = pc.base)
    (hin : trace_within [Loads (pc.base + BitVec.ofNat 64 (8 * k)) 8] rr ws) :
    runs pc rr ws (.get r k x) v (pc.get v r k x)

variable {pc : site} {rr ws : List (BitVec 64 × Nat)} {p q : prog} {v w : wide_state}

/-- The store of `prog.put` leaves `site.put`. -/
theorem wide_run_put {k : Nat} {r : BitVec 4} (hsp : v.regs 4#4 = pc.base) :
    wide_run [put_instruction k r] v = pc.put v k r := by
  rw [site.put, site.store, ← hsp]
  rfl

/-- The low word of a word in both halves of a lane. -/
theorem low_of_broadcast (y : BitVec 64) :
    (zero_ext (zlane (wdup V128 (pdup 64) (replicate_to y)) 0) : BitVec 64) = y := by
  rw [wdup, zlane_wjoin (sz := V128) (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : i < 128 := by omega
  have h2 : i < 512 := by omega
  simp only [pdup, zero_ext, BitVec.getLsbD_setWidth, getLsbD_replicate_to,
    getLsbD_zlane, Nat.mod_eq_of_lt hi, hi, h1, h2, decide_true, Bool.true_and, Nat.mul_zero,
    Nat.zero_add]

/-- The two instructions of `prog.get` leave `site.get`. -/
theorem wide_run_get {k : Nat} {r : BitVec 4} {x : BitVec 5} (hsp : v.regs 4#4 = pc.base) :
    wide_run (get_instructions r k x) v = pc.get v r k x := by
  rw [site.get, site.slot, ← hsp]
  show wide_state.mk (upd v.regs r (zero_ext (zlane (upd v.zmm x _ x) 0))) _ _ _ _ = _
  rw [upd_same, show wide_source v.regs v.zmm v.mem (slot_operand k) = replicate_to
    (load64 (v.regs 4#4 + BitVec.ofNat 64 (8 * k)) v.mem) from rfl, low_of_broadcast]
  rfl

/-- The machine follows a run. -/
theorem runs_at {Q : X86State → Prop} {code : List (BitVec 8)} {masks : BitVec 3 → BitVec 64}
    (hno : ∀ r : BitVec 64 × Nat, r ∈ ws → no_overlap (BitVec.ofNat 64 pc.pc, code.length) r)
    (h : runs pc rr ws p v w) {o o' : Nat} (hl : laid code p o o')
    (hw : wide_at Q code pc.pc masks o' w) : wide_at Q code pc.pc masks o v := by
  induction h generalizing o o' with
  | run hev hin =>
    cases hl with
    | run hd hall => exact wide_at_run hd hall hno hev hin hw
  | seq _ _ ihp ihq =>
    cases hl with
    | seq hp hq => exact ihp hp (ihq hq hw)
  | last _ hz ih =>
    cases hl with
    | loop hb hl hd hop ho ht => exact ih hb (wide_at_jne hl hd hop ho ht hz hw)
  | more _ hz _ ih ihr =>
    cases hl with
    | loop hb hl hd hop ho ht =>
      exact ih hb (wide_at_jne hl hd hop ho ht hz (ihr (.loop hb hl hd hop ho ht) hw))
  | @over eq _ _ _ _ hz =>
    cases hl with
    | skip hb hl hd hop ho ht =>
      cases eq
      · exact wide_at_je hl hd hop ho ht hz hw
      · exact wide_at_jne hl hd hop ho ht hz hw
  | @into eq _ _ _ _ _ hz _ ih =>
    cases hl with
    | skip hb hl hd hop ho ht =>
      cases eq
      · exact wide_at_je hl hd hop ho ht hz (ih hb hw)
      · exact wide_at_jne hl hd hop ho ht hz (ih hb hw)
  | put hsp _ hin =>
    cases hl with
    | put hd =>
      exact wide_at_run hd rfl hno (congrArg (·.ev) (wide_run_put hsp)) hin (wide_run_put hsp ▸ hw)
  | get hsp hin =>
    cases hl with
    | get hd =>
      exact wide_at_run hd rfl hno (congrArg (·.ev) (wide_run_get hsp)) hin
        (wide_run_get hsp ▸ hw)

/-- A run changes the memory inside the regions of its stores alone. -/
theorem runs_agrees (h : runs pc rr ws p v w) : agrees_outside ws v.mem w.mem := by
  induction h with
  | run hev hin => exact wide_run_agrees hev hin
  | seq _ _ ihp ihq => exact agrees_outside_trans ihp ihq
  | last _ _ ih => exact ih
  | more _ _ _ ih ihr => exact agrees_outside_trans ih ihr
  | over _ => exact agrees_outside_refl _ _
  | into _ _ ih => exact ih
  | put hsp _ hin =>
    rw [← wide_run_put hsp]
    exact wide_run_agrees (congrArg (·.ev) (wide_run_put hsp)) hin
  | get _ _ => exact agrees_outside_refl _ _

/-- The events of a run are inside its regions. -/
theorem runs_ev (h : runs pc rr ws p v w) :
    ∃ evs, w.ev = evs ++ v.ev ∧ trace_within evs rr ws := by
  induction h with
  | run hev hin => exact ⟨_, hev, hin⟩
  | seq _ _ ihp ihq =>
    obtain ⟨e1, h1, i1⟩ := ihp
    obtain ⟨e2, h2, i2⟩ := ihq
    exact ⟨e2 ++ e1, by rw [h2, h1, List.append_assoc],
      (trace_within_append ..).2 ⟨i2, i1⟩⟩
  | last _ _ ih =>
    obtain ⟨e1, h1, i1⟩ := ih
    exact ⟨Jumps _ _ :: e1, congrArg (_ :: ·) h1, trace_within_jump _ _ i1⟩
  | over _ => exact ⟨[_], rfl, trace_within_jump _ _ (trace_within_nil _ _)⟩
  | put _ _ hin => exact ⟨_, rfl, hin⟩
  | get _ hin => exact ⟨_, rfl, hin⟩
  | @into _ top _ _ _ _ _ _ ih =>
    obtain ⟨e1, h1, i1⟩ := ih
    exact ⟨e1 ++ [Jumps (pc.at top) (pc.at top)], by rw [h1, List.append_assoc]; rfl,
      (trace_within_append ..).2
        ⟨i1, trace_within_jump _ _ (trace_within_nil _ _)⟩⟩
  | @more top done _ _ _ _ _ _ _ ih ihr =>
    obtain ⟨e1, h1, i1⟩ := ih
    obtain ⟨e2, h2, i2⟩ := ihr
    refine ⟨e2 ++ Jumps (pc.at done) (pc.at top) :: e1, ?_,
      (trace_within_append ..).2 ⟨i2, trace_within_jump _ _ i1⟩⟩
    rw [h2, List.append_assoc]
    exact congrArg (e2 ++ _ :: ·) h1

/-- A run inside some regions is a run inside others that have its events. -/
theorem runs_mono {rr' ws' : List (BitVec 64 × Nat)}
    (hin : ∀ evs, trace_within evs rr ws → trace_within evs rr' ws')
    (h : runs pc rr ws p v w) : runs pc rr' ws' p v w := by
  induction h with
  | run hev hi hfr => exact .run hev (hin _ hi) hfr
  | over hz => exact .over hz
  | into hz _ ih => exact .into hz ih
  | put hsp hk hi => exact .put hsp hk (hin _ hi)
  | get hsp hi => exact .get hsp (hin _ hi)
  | seq _ _ ihp ihq => exact .seq ihp ihq
  | last _ hz ih => exact .last ih hz
  | more _ hz _ ih ihr => exact .more ih hz ihr

/-- The program does not write the general register `r`. -/
def prog.keeps_gpr (r : BitVec 4) : prog → Bool
  | .run is => is.all fun i => (wide_op i).keeps_gpr r
  | .seq p q => p.keeps_gpr r && q.keeps_gpr r
  | .loop _ _ p | .skip _ _ _ p => p.keeps_gpr r
  | .put _ _ => true
  | .get d _ _ => r != d

/-- The program does not write the vector register `r`. -/
def prog.keeps_vec (r : BitVec 5) : prog → Bool
  | .run is => is.all fun i => (wide_op i).keeps_vec r
  | .seq p q => p.keeps_vec r && q.keeps_vec r
  | .loop _ _ p | .skip _ _ _ p => p.keeps_vec r
  | .put _ _ => true
  | .get _ _ x => r != x

/-- The program does not write word `k` of the frame. -/
def prog.keeps_slot (k : Nat) : prog → Bool
  | .run _ | .get _ _ _ => true
  | .seq p q => p.keeps_slot k && q.keeps_slot k
  | .loop _ _ p | .skip _ _ _ p => p.keeps_slot k
  | .put j _ => k != j

/-- A run keeps a general register that the program does not write. -/
theorem runs_keeps_gpr (h : runs pc rr ws p v w) {r : BitVec 4} (hk : p.keeps_gpr r = true) :
    w.regs r = v.regs r := by
  induction h with
  | run => exact wide_run_keeps_gpr hk _
  | seq _ _ ihp ihq =>
    exact (ihq (Bool.and_eq_true_iff.1 hk).2).trans (ihp (Bool.and_eq_true_iff.1 hk).1)
  | last _ _ ih => exact ih hk
  | more _ _ _ ih ihr => exact (ihr hk).trans (ih hk)
  | over => rfl
  | into _ _ ih => exact ih hk
  | put => rfl
  | get => exact upd_ne _ _ _ _ (bne_iff_ne.1 hk)

/-- A run keeps a vector register that the program does not write. -/
theorem runs_keeps_vec (h : runs pc rr ws p v w) {r : BitVec 5} (hk : p.keeps_vec r = true) :
    w.zmm r = v.zmm r := by
  induction h with
  | run => exact wide_run_keeps_vec hk _
  | seq _ _ ihp ihq =>
    exact (ihq (Bool.and_eq_true_iff.1 hk).2).trans (ihp (Bool.and_eq_true_iff.1 hk).1)
  | last _ _ ih => exact ih hk
  | more _ _ _ ih ihr => exact (ihr hk).trans (ih hk)
  | over => rfl
  | into _ _ ih => exact ih hk
  | put => rfl
  | get => exact upd_ne _ _ _ _ (bne_iff_ne.1 hk)

/-- A run keeps a word of the frame that the program does not write. -/
theorem runs_keeps_slot (h : runs pc rr ws p v w) (hs : pc.size ≤ 512) {k : Nat}
    (hlt : k < pc.size) (hk : p.keeps_slot k = true) : pc.slot w.mem k = pc.slot v.mem k := by
  induction h with
  | run _ _ hfr => exact hfr k hlt
  | seq _ _ ihp ihq =>
    exact (ihq (Bool.and_eq_true_iff.1 hk).2).trans (ihp (Bool.and_eq_true_iff.1 hk).1)
  | last _ _ ih => exact ih hk
  | more _ _ _ ih ihr => exact (ihr hk).trans (ih hk)
  | over => rfl
  | into _ _ ih => exact ih hk
  | put _ hj _ =>
    exact (slot_store pc _ _ (by omega) (by omega)).trans (ite_eq_right (bne_iff_ne.1 hk))
  | get => rfl

/-- A run keeps the registers of the calling convention where the program writes none of them. -/
theorem runs_keeps_abi (h : runs pc rr ws p v w)
    (hk : ∀ i : BitVec 4, i = 4 ∨ i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat → p.keeps_gpr i = true)
    (i : BitVec 4) (hi : i = 4 ∨ i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat) : w.regs i = v.regs i :=
  runs_keeps_gpr h (hk i hi)

/-- `k` bytes at `a` are inside one of the regions. -/
def inside (a : BitVec 64) (k : Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∃ r ∈ rs, FrodoAsm.inside (a, k) r

/-- Bytes at an offset of a region. -/
theorem inside_offset {rs : List (BitVec 64 × Nat)} {b : BitVec 64} {n : Nat} (hr : (b, n) ∈ rs)
    {off k : Nat} (h : off + k ≤ n) : inside (b + BitVec.ofNat 64 off) k rs :=
  ⟨_, hr, FrodoAsm.inside_offset b off k n h⟩

/-- Bytes at the start of a region. -/
theorem inside_start {rs : List (BitVec 64 × Nat)} {b : BitVec 64} {n : Nat} (hr : (b, n) ∈ rs)
    {k : Nat} (h : k ≤ n) : inside b k rs :=
  ⟨_, hr, inside_prefix b k n h⟩

/-- A load before other events. -/
theorem inbounds_load_iff {a : BitVec 64} {k : Nat} {es : List trace_event} :
    trace_within (Loads a k :: es) rr ws ↔ inside a k rr ∧ trace_within es rr ws := by
  simp only [trace_within, inside, List.mem_cons, reduceCtorEq, false_or, Loads.injEq]
  exact ⟨fun ⟨l, s⟩ => ⟨l a k (.inl ⟨rfl, rfl⟩), fun b n h => l b n (.inr h), s⟩,
    fun ⟨h, l, s⟩ => ⟨fun b n e => e.elim (fun ⟨e1, e2⟩ => e1 ▸ e2 ▸ h) (l b n), s⟩⟩

/-- A store before other events. -/
theorem inbounds_store_iff {a : BitVec 64} {k : Nat} {es : List trace_event} :
    trace_within (Stores a k :: es) rr ws ↔ inside a k ws ∧ trace_within es rr ws := by
  simp only [trace_within, inside, List.mem_cons, reduceCtorEq, false_or, Stores.injEq]
  exact ⟨fun ⟨l, s⟩ => ⟨s a k (.inl ⟨rfl, rfl⟩), l, fun b n h => s b n (.inr h)⟩,
    fun ⟨h, l, s⟩ => ⟨l, fun b n e => e.elim (fun ⟨e1, e2⟩ => e1 ▸ e2 ▸ h) (s b n)⟩⟩

/-- A list of loads of one size. -/
theorem inbounds_loads {α : Type} {l : List α} {a : α → BitVec 64} {k : Nat}
    (h : ∀ i, i ∈ l → inside (a i) k rr) : trace_within (l.map fun i => Loads (a i) k) rr ws := by
  induction l with
  | nil => exact trace_within_nil _ _
  | cons i l ih => exact inbounds_load_iff.2 ⟨h i (.head _), ih fun j hj => h j (.tail _ hj)⟩

/-- `reaches pc rr ws p v R`: a run of `p` from `v` ends in a state that has `R`. -/
def reaches (pc : site) (rr ws : List (BitVec 64 × Nat)) (p : prog) (v : wide_state)
    (R : wide_state → Prop) : Prop :=
  ∃ w, runs pc rr ws p v w ∧ R w

/-- A list of instructions, whose stores are inside the regions `ws0`, which are outside the frame
and among the regions `ws`. -/
theorem reaches_run {is : List instruction} {R : wide_state → Prop} {evs : List trace_event}
    (ws0 : List (BitVec 64 × Nat))
    (hev : (wide_run is v).ev = evs ++ v.ev) (hin : trace_within evs rr ws0)
    (hsub : ∀ r, r ∈ ws0 → r ∈ ws ∧ no_overlap (pc.base, 8 * pc.size) r)
    (hR : agrees_outside ws0 v.mem (wide_run is v).mem → R (wide_run is v)) :
    reaches pc rr ws (.run is) v R :=
  have hag := wide_run_agrees hev hin
  ⟨_, .run hev (Arm.trace_within_within hin
      (fun r h => ⟨r, h, inside_refl _ _⟩)
      (fun r h => ⟨r, (hsub r h).1, inside_refl _ _⟩))
    (slot_of_agrees pc hag fun r h => (hsub r h).2), hR hag⟩

/-- A frame of no words is outside every region. -/
theorem no_overlap_empty (a : BitVec 64) (r : BitVec 64 × Nat) : no_overlap (a, 8 * 0) r :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- A store to the frame, before a program. -/
theorem reaches_put {k : Nat} {r : BitVec 4} {R : wide_state → Prop} (hsp : v.regs 4#4 = pc.base)
    (hk : k < pc.size) (hfr : (pc.base, 8 * pc.size) ∈ ws)
    (h : reaches pc rr ws q (pc.put v k r) R) : reaches pc rr ws (.seq (.put k r) q) v R :=
  let ⟨w, hw, hR⟩ := h
  ⟨w, .seq (.put hsp hk (trace_within_store (8 * k) 8 hfr rfl (by omega)
    (trace_within_nil _ _))) hw, hR⟩

/-- A load from the frame, before a program. -/
theorem reaches_get {k : Nat} {r : BitVec 4} {x : BitVec 5} {R : wide_state → Prop}
    (hsp : v.regs 4#4 = pc.base) (hk : k < pc.size) (hfr : (pc.base, 8 * pc.size) ∈ rr)
    (h : reaches pc rr ws q (pc.get v r k x) R) : reaches pc rr ws (.seq (.get r k x) q) v R :=
  let ⟨w, hw, hR⟩ := h
  ⟨w, .seq (.get hsp (trace_within_load (8 * k) 8 hfr rfl (by omega)
    (trace_within_nil _ _))) hw, hR⟩

/-- A store to the frame, alone. -/
theorem reaches_put_last {k : Nat} {r : BitVec 4} {R : wide_state → Prop}
    (hsp : v.regs 4#4 = pc.base) (hk : k < pc.size) (hfr : (pc.base, 8 * pc.size) ∈ ws)
    (h : R (pc.put v k r)) : reaches pc rr ws (.put k r) v R :=
  ⟨_, .put hsp hk (trace_within_store (8 * k) 8 hfr rfl (by omega)
    (trace_within_nil _ _)), h⟩

/-- The jump over a body. -/
theorem reaches_over {eq : Bool} {top done : Nat} {R : wide_state → Prop}
    (hz : v.zf = some (!eq))
    (h : R (v.jump (pc.at top) (pc.at done))) : reaches pc rr ws (.skip eq top done p) v R :=
  ⟨_, .over hz, h⟩

/-- A body that is not jumped over. -/
theorem reaches_into {eq : Bool} {top done : Nat} {R : wide_state → Prop} (hz : v.zf = some eq)
    (h : reaches pc rr ws p (v.jump (pc.at top) (pc.at top)) R) :
    reaches pc rr ws (.skip eq top done p) v R :=
  let ⟨w, hw, hR⟩ := h
  ⟨w, .into hz hw, hR⟩

/-- Two programs in turn. The second has the run of the first, for what a run keeps. -/
theorem reaches_seq {M R : wide_state → Prop} (hp : reaches pc rr ws p v M)
    (hq : ∀ x, runs pc rr ws p v x → M x → reaches pc rr ws q x R) :
    reaches pc rr ws (.seq p q) v R := by
  obtain ⟨x, hx, hM⟩ := hp
  obtain ⟨w, hw, hR⟩ := hq x hx hM
  exact ⟨w, .seq hx hw, hR⟩

/-- A weaker condition, from the condition and the run. -/
theorem reaches_imp {M R : wide_state → Prop} (hp : reaches pc rr ws p v M)
    (h : ∀ x, runs pc rr ws p v x → M x → R x) : reaches pc rr ws p v R := by
  obtain ⟨x, hx, hM⟩ := hp
  exact ⟨x, hx, h x hx hM⟩

/-- A run inside smaller regions, which keeps the memory outside them. -/
theorem reaches_within {rr' ws' : List (BitVec 64 × Nat)} {M : wide_state → Prop}
    (hin : ∀ evs, trace_within evs rr' ws' → trace_within evs rr ws)
    (hp : reaches pc rr' ws' p v M) :
    reaches pc rr ws p v (fun x => M x ∧ agrees_outside ws' v.mem x.mem) := by
  obtain ⟨x, hx, hM⟩ := hp
  exact ⟨x, runs_mono hin hx, hM, runs_agrees hx⟩

/-- A loop of `n` passes with the invariant `I`. -/
theorem reaches_loop {top done n : Nat} {body : prog}
    (I : Nat → (BitVec 4 → BitVec 64) → (BitVec 5 → BitVec 512) → Memory → Prop) (hpos : 0 < n)
    (hbody : ∀ (u : Nat) (x : wide_state), u < n → I u x.regs x.zmm x.mem →
      reaches pc rr ws body x
        (fun y => I (u + 1) y.regs y.zmm y.mem ∧ y.zf = some (decide (u + 1 = n))))
    (h0 : I 0 v.regs v.zmm v.mem) :
    reaches pc rr ws (.loop top done body) v (fun y => I n y.regs y.zmm y.mem) := by
  have key : ∀ (left u : Nat), u + left + 1 = n → ∀ x : wide_state, I u x.regs x.zmm x.mem →
      reaches pc rr ws (.loop top done body) x (fun y => I n y.regs y.zmm y.mem) := by
    intro left
    induction left with
    | zero =>
      intro u hu x hI
      obtain ⟨y, hy, hI', hz⟩ := hbody u x (by omega) hI
      have hu' : u + 1 = n := hu
      rw [decide_eq_true hu'] at hz
      exact ⟨_, .last hy hz, hu' ▸ hI'⟩
    | succ left ih =>
      intro u hu x hI
      obtain ⟨y, hy, hI', hz⟩ := hbody u x (by omega) hI
      rw [decide_eq_false (by omega)] at hz
      obtain ⟨w, hw, hR⟩ := ih (u + 1) (by omega) (y.jump _ _) hI'
      exact ⟨w, .more hy hz hw, hR⟩
  exact key (n - 1) 0 (by omega) v h0

/-! ## Events that the public registers decide -/

/-- What is known after a list of instructions. -/
def known_list : List instruction → known0 → Option known0
  | [], T => some T
  | i :: is, T => (known_step i T).bind (known_list is)

/-- Two runs of a list from states that agree have the same events and agree. -/
theorem known_list_sound {is : List instruction} {T T' : known0}
    (h : known_list is T = some T') {v v' : wide_state} (ha : T.agree v v') :
    ∃ evs, (wide_run is v).ev = evs ++ v.ev ∧ (wide_run is v').ev = evs ++ v'.ev ∧
      T'.agree (wide_run is v) (wide_run is v') := by
  induction is generalizing T v v' with
  | nil =>
    cases h
    exact ⟨[], rfl, rfl, ha⟩
  | cons i is ih =>
    obtain ⟨T1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e1, c1⟩ := known_step_sound h1 ha
    obtain ⟨e2, a2, b2, c2⟩ := ih h2 c1
    refine ⟨e2 ++ wide_events v.regs i, ?_, ?_, c2⟩
    · rw [List.append_assoc, ← wide_step_ev]
      exact a2
    · rw [List.append_assoc, e1, ← wide_step_ev]
      exact b2

/-- The registers, the zero flag and the words of the frame that the arguments of a call decide. -/
structure known extends known0 where
  /-- The words of the frame. -/
  slots : List Nat

/-- Two states agree on what is known. -/
def known.agree (T : known) (c : site) (v v' : wide_state) : Prop :=
  T.toknown0.agree v v' ∧ ∀ k, k ∈ T.slots → k < c.size ∧ k < 512 ∧ c.slot v.mem k = c.slot v'.mem k

/-- The registers and the words that both have, and no flag. -/
def known.meet (T U : known) : known :=
  ⟨⟨T.regs.filter (· ∈ U.regs), false⟩, T.slots.filter (· ∈ U.slots)⟩

/-- `U` has the registers and the words of `T`, which does not have the flag. -/
def known.within (T U : known) : Prop :=
  T.zf = false ∧ (∀ r ∈ T.regs, r ∈ U.regs) ∧ ∀ k ∈ T.slots, k ∈ U.slots

instance (T U : known) : Decidable (T.within U) := by
  unfold known.within
  infer_instance

/-- States that agree on more agree on less. -/
theorem known.agree_within {T U : known} (h : T.within U) {v v' : wide_state}
    (ha : U.agree pc v v') : T.agree pc v v' :=
  ⟨⟨fun r hr => ha.1.1 r (h.2.1 r hr), fun hz => by rw [h.1] at hz; cases hz⟩,
    fun k hk => ha.2 k (h.2.2 k hk)⟩

/-- The first has what both have. -/
theorem known.meet_left (T U : known) : (T.meet U).within T :=
  ⟨rfl, fun _ h => (List.mem_filter.1 h).1, fun _ h => (List.mem_filter.1 h).1⟩

/-- The second has what both have. -/
theorem known.meet_right (T U : known) : (T.meet U).within U :=
  ⟨rfl, fun _ h => of_decide_eq_true (List.mem_filter.1 h).2,
    fun _ h => of_decide_eq_true (List.mem_filter.1 h).2⟩

/-- What is known after a program whose addresses and jumps are decided by what is known. At a loop
the registers are those that a first pass keeps known, which a second pass must keep too. -/
def known_prog : prog → known → Option known
  | .run is, T => (known_list is T.toknown0).map fun T1 => ⟨T1, T.slots⟩
  | .skip _ _ _ body, T => if T.zf = true then (known_prog body T).map T.meet else none
  | .put k r, T =>
    if k < 512 ∧ 4#4 ∈ T.regs then
      some ⟨T.toknown0, if r ∈ T.regs then k :: T.slots else T.slots.filter (· ≠ k)⟩
    else none
  | .get r k _, T =>
    if 4#4 ∈ T.regs then
      some ⟨⟨if k ∈ T.slots then r :: T.regs else T.regs.filter (· ≠ r), T.zf⟩, T.slots⟩
    else none
  | .seq p q, T => (known_prog p T).bind (known_prog q)
  | .loop _ _ body, T =>
    (known_prog body T).bind fun T1 => (known_prog body (T.meet T1)).bind fun T2 =>
      if T2.zf = true ∧ (T.meet T1).within T2 then some T2 else none

/-- Two runs of a program from states that agree on `T` have the same events and agree on `T'`. -/
def same_events (p : prog) (T T' : known) : Prop :=
  ∀ ⦃pc : site⦄ ⦃rr ws rr' ws' : List (BitVec 64 × Nat)⦄ ⦃v w v' w' : wide_state⦄,
    runs pc rr ws p v w → runs pc rr' ws' p v' w' → T.agree pc v v' →
    ∃ evs, w.ev = evs ++ v.ev ∧ w'.ev = evs ++ v'.ev ∧ T'.agree pc w w'

/-- A loop whose body keeps `T` known and decides the zero flag. -/
theorem same_events_loop {top done : Nat} {body : prog} {T T2 : known}
    (hb : same_events body T T2) (hz : T2.zf = true) (hsub : T.within T2) :
    same_events (.loop top done body) T T2 := by
  intro pc rr ws rr' ws' v w v' w' h
  generalize hp : prog.loop top done body = p at h
  induction h generalizing v' with
  | run => cases hp
  | seq => cases hp
  | over => cases hp
  | into => cases hp
  | put => cases hp
  | get => cases hp
  | last hx hzx =>
    cases hp
    intro h' ha
    cases h' with
    | last hx' _ =>
      obtain ⟨e, a, b, c⟩ := hb hx hx' ha
      exact ⟨_ :: e, congrArg (_ :: ·) a, congrArg (_ :: ·) b, c⟩
    | more hx' hzx' _ =>
      obtain ⟨e, a, b, c⟩ := hb hx hx' ha
      have := c.1.2 hz
      rw [hzx, hzx'] at this
      cases this
  | more hx hzx _ _ ih =>
    cases hp
    intro h' ha
    cases h' with
    | last hx' hzx' =>
      obtain ⟨e, a, b, c⟩ := hb hx hx' ha
      have := c.1.2 hz
      rw [hzx, hzx'] at this
      cases this
    | more hx' _ hr' =>
      obtain ⟨e, a, b, c⟩ := hb hx hx' ha
      obtain ⟨e2, a2, b2, c2⟩ := ih rfl hr' (known.agree_within hsub c)
      refine ⟨e2 ++ Jumps (pc.at done) (pc.at top) :: e, ?_, ?_, c2⟩
      · rw [a2, List.append_assoc]
        exact congrArg (e2 ++ _ :: ·) a
      · rw [b2, List.append_assoc]
        exact congrArg (e2 ++ _ :: ·) b

/-- The check is sound. -/
theorem known_prog_sound {T T' : known} (h : known_prog p T = some T') : same_events p T T' := by
  induction p generalizing T T' with
  | run is =>
    obtain ⟨T1, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    intro pc rr ws rr' ws' v w v' w' r1 r2 ha
    cases r1 with
    | run _ _ f1 =>
      cases r2 with
      | run _ _ f2 =>
        obtain ⟨e, a, b, c⟩ := known_list_sound h1 ha.1
        refine ⟨e, a, b, c, fun k hk => ?_⟩
        obtain ⟨k1, k2, k3⟩ := ha.2 k hk
        exact ⟨k1, k2, by rw [f1 k k1, f2 k k1, k3]⟩
  | skip eq top done body ih =>
    unfold known_prog at h
    split at h
    · rename_i hz
      obtain ⟨T1, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      intro pc rr ws rr' ws' v w v' w' r1 r2 ha
      have hzz := ha.1.2 hz
      cases r1 with
      | over z1 =>
        cases r2 with
        | over _ => exact ⟨[_], rfl, rfl, known.agree_within (T.meet_left T1) ha⟩
        | into z2 _ => rw [z1, z2] at hzz; cases eq <;> cases hzz
      | into z1 b1 =>
        cases r2 with
        | over z2 => rw [z1, z2] at hzz; cases eq <;> cases hzz
        | into _ b2 =>
          obtain ⟨e, a, b, c⟩ := ih h1 b1 b2 ha
          exact ⟨e ++ [Jumps (pc.at top) (pc.at top)], by rw [a, List.append_assoc]; rfl,
            by rw [b, List.append_assoc]; rfl, known.agree_within (T.meet_right T1) c⟩
    · cases h
  | put k r =>
    unfold known_prog at h
    split at h
    · rename_i hk
      replace hk := hk.1
      cases h
      intro pc rr ws rr' ws' v w v' w' r1 r2 ha
      cases r1 with
      | put _ hks _ =>
        cases r2 with
        | put _ _ _ =>
          refine ⟨[_], rfl, rfl, ha.1, fun j hj => ?_⟩
          show _ ∧ _ ∧ pc.slot (pc.store _ _ _) j = pc.slot (pc.store _ _ _) j
          by_cases hjk : j = k
          · subst hjk
            refine ⟨hks, hk, ?_⟩
            rw [slot_store _ _ _ hk hk, slot_store _ _ _ hk hk, ite_eq_left rfl, ite_eq_left rfl]
            dsimp only at hj
            split at hj
            · exact ha.1.1 r ‹_›
            · exact absurd rfl (of_decide_eq_true (List.mem_filter.1 hj).2)
          · have hj' : j ∈ T.slots := by
              dsimp only at hj
              split at hj
              · exact (List.mem_cons.1 hj).resolve_left hjk
              · exact (List.mem_filter.1 hj).1
            obtain ⟨k1, k2, k3⟩ := ha.2 j hj'
            refine ⟨k1, k2, ?_⟩
            rw [slot_store _ _ _ hk k2, slot_store _ _ _ hk k2, ite_eq_right hjk, ite_eq_right hjk, k3]
    · cases h
  | get r k x =>
    obtain ⟨-, rfl⟩ := Option.ite_none_right_eq_some.1 h |>.imp_right Option.some.inj
    intro pc rr ws rr' ws' v w v' w' r1 r2 ha
    cases r1 with
    | get _ _ =>
      cases r2 with
      | get _ _ =>
        refine ⟨[_], rfl, rfl, ⟨fun j hj => ?_, ha.1.2⟩, ha.2⟩
        show upd v.regs r _ j = upd v'.regs r _ j
        dsimp only at hj
        by_cases hjr : j = r
        · subst hjr
          rw [upd_same, upd_same]
          split at hj
          · exact (ha.2 k ‹_›).2.2
          · exact absurd rfl (of_decide_eq_true (List.mem_filter.1 hj).2)
        · rw [upd_ne _ _ _ _ hjr, upd_ne _ _ _ _ hjr]
          split at hj
          · exact ha.1.1 j ((List.mem_cons.1 hj).resolve_left hjr)
          · exact ha.1.1 j (List.mem_filter.1 hj).1
  | seq p q ihp ihq =>
    obtain ⟨T1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    intro pc rr ws rr' ws' v w v' w' r1 r2 ha
    cases r1 with
    | seq p1 q1 =>
      cases r2 with
      | seq p2 q2 =>
        obtain ⟨e1, a1, b1, c1⟩ := ihp h1 p1 p2 ha
        obtain ⟨e2, a2, b2, c2⟩ := ihq h2 q1 q2 c1
        exact ⟨e2 ++ e1, by rw [a2, a1, List.append_assoc], by rw [b2, b1, List.append_assoc], c2⟩
  | loop top done body ih =>
    obtain ⟨T1, -, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨T2, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
    split at h4
    · rename_i hc
      cases h4
      intro pc rr ws rr' ws' v w v' w' r1 r2 ha
      exact same_events_loop (ih h3) hc.1 hc.2 r1 r2 (known.agree_within (T.meet_left T1) ha)
    · cases h4

/-! ## A routine -/

/-- The state has the stack pointer and the arguments of a call. -/
def called (args : List (BitVec 64)) (sp : BitVec 64) (regs : BitVec 4 → BitVec 64) : Prop :=
  regs 4#4 = sp ∧ (arg_regs args.length).map regs = args

/-- `evs` are the events of a run of `p` from a call. -/
def call_trace (p : prog) (pc : site) (args : List (BitVec 64)) (sp : BitVec 64)
    (evs : List trace_event) : Prop :=
  ∃ rr ws v w, called args sp v.regs ∧ runs pc rr ws p v w ∧ w.ev = evs ++ v.ev

open Classical in
/-- The events of some run of `p` from a call with these arguments. -/
noncomputable def prog_events (p : prog) (pc : site) (args : List (BitVec 64)) (sp : BitVec 64) :
    List trace_event :=
  if h : ∃ evs, call_trace p pc args sp evs then choose h else []

/-- The check of a routine of `k` arguments: the code is the program and a return at offset `o`,
and the stack pointer and the arguments decide its addresses and its jumps. -/
def routine_ok (tmc : List (BitVec 8)) (p : prog) (o k : Nat) : Bool :=
  decide (lay p 0 tmc = some (o, [0xc3])) &&
    (known_prog p ⟨⟨4#4 :: arg_regs k, false⟩, []⟩).isSome && decide (k ≤ 6)

/-- Every run from a call has the events `prog_events`. -/
theorem runs_prog_events {args : List (BitVec 64)} {sp : BitVec 64} {T : known}
    (hk : known_prog p ⟨⟨4#4 :: arg_regs args.length, false⟩, []⟩ = some T)
    (hc : called args sp v.regs) (h : runs pc rr ws p v w) :
    w.ev = prog_events p pc args sp ++ v.ev := by
  obtain ⟨e, he, -⟩ := runs_ev h
  have hex : ∃ evs, call_trace p pc args sp evs := ⟨e, rr, ws, v, w, hc, h, he⟩
  rw [prog_events, dite_eq_left hex]
  obtain ⟨rr', ws', v', w', hc', h', he'⟩ := Classical.choose_spec hex
  have hregs : ∀ r, r ∈ 4#4 :: arg_regs args.length → v.regs r = v'.regs r := fun r hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hc.1.trans hc'.1.symm
    · exact List.map_inj_left.1 (hc.2.trans hc'.2.symm) r hr
  obtain ⟨e2, a, b, -⟩ := known_prog_sound hk h h' ⟨⟨hregs, nofun⟩, nofun⟩
  rw [a, List.append_cancel_right (he'.symm.trans b)]

/-- The registers that the calling convention keeps. -/
def abi_kept (v w : wide_state) : Prop :=
  ∀ i : BitVec 4, i = 4 ∨ i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat → w.regs i = v.regs i

/-- The run of a routine through its return, and that its events are inside the regions. -/
theorem prog_routine_run {tmc : List (BitVec 8)} {o : Nat} {args : List (BitVec 64)}
    (hok : routine_ok tmc p o args.length = true) {sp ra : BitVec 64}
    {Post : Memory → (BitVec 5 → BitVec 512) → Memory → Prop}
    (hno : ∀ r : BitVec 64 × Nat, r ∈ ws → no_overlap (BitVec.ofNat 64 pc.pc, tmc.length) r)
    (hslot : ∀ r : BitVec 64 × Nat, r ∈ ws → no_overlap (sp, 8) r)
    (hrun : ∀ v : wide_state, called args sp v.regs →
      reaches pc rr ws p v (fun w => abi_kept v w ∧ Post v.mem w.zmm w.mem)) :
    value_run_segment tmc pc.pc ws sp ra (fun regs _ _ => called args sp regs)
      (fun _ mem regs' simd' mem' => regs' 4#4 = sp + 8#64 ∧ Post mem simd' mem')
      (BitVec.ofNat 64 pc.pc) ra (leaf_events o pc.pc sp ra (prog_events p pc args sp)) ∧
    trace_within (prog_events p pc args sp) rr ws := by
  simp only [routine_ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hlay, hkn⟩, -⟩ := hok
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hkn
  obtain ⟨hlaid, hret0⟩ := lay_sound (code := tmc) (o := 0) hlay
  have hret : (tmc.drop o).take 1 = [0xc3] := by rw [← hret0]; rfl
  constructor
  · intro Q regs simd masks fl mem ev hcode hP hmem hQ
    have hstart : BitVec.ofNat 64 pc.pc + BitVec.ofNat 64 0 = BitVec.ofNat 64 pc.pc :=
      BitVec.add_zero _
    obtain ⟨w, hw, hkeep, hPost⟩ := hrun ⟨regs, simd, none, mem, ev⟩ hP
    have hev := runs_prog_events hT hP hw
    have hagree := runs_agrees hw
    have key := runs_at (Q := fun r => Model.X86.at_ret r ∧ after (x86 r) Q) (masks := masks)
      hno hw hlaid ?_ fl nofun (holds_code_of_memory_eq hcode rfl)
    · rw [hstart] at key
      exact key
    · intro fl' _ hcode'
      have hsp : w.regs 4#4 = sp := (hkeep 4#4 (.inl rfl)).trans hP.1
      have hret' : load64 sp w.mem = ra :=
        (load64_of_agrees_outside hagree sp hslot).trans hmem
      refine surely_word_ret hret Q w.regs w.zmm masks fl' w.mem w.ev sp ra hcode' hsp hret' ?_
      have hlast := hQ (upd w.regs 4#4 (sp + 8#64)) w.zmm fl' w.mem
        ⟨upd_same _ _ _, hPost⟩ (fun i hi => ?_) hagree
      · rw [hev]
        exact hlast
      · have hne : i ≠ 4#4 := by
          rintro rfl
          exact absurd hi (by decide)
        exact (upd_ne _ _ _ _ hne).trans (hkeep i (.inr hi))
  · by_cases hex : ∃ evs, call_trace p pc args sp evs
    · obtain ⟨_, _, _, v, _, hc, -, -⟩ := hex
      obtain ⟨w, hw, -⟩ := hrun v hc
      obtain ⟨e, he, hin⟩ := runs_ev hw
      rw [← List.append_cancel_right (he.symm.trans (runs_prog_events hT hc hw))]
      exact hin
    · rw [prog_events, dite_eq_right hex]
      exact trace_within_nil _ _

/-- The statement of correctness of a routine, from its run. -/
theorem prog_correct {mc tmc : List (BitVec 8)} (hb : mc = [0xf3, 0x0f, 0x1e, 0xfa] ++ tmc)
    {o k : Nat} {args : List (BitVec 64)} (hok : routine_ok tmc p o k = true)
    (hlen : args.length = k)
    {pc0 size : Nat} {base sp ra : BitVec 64} (pre : Memory → Prop)
    (post : (BitVec 5 → BitVec 512) → Memory → Prop)
    {Post : Memory → (BitVec 5 → BitVec 512) → Memory → Prop} (hap : apart pc0 mc.length sp ws)
    (hrun : ∀ v : wide_state, called args sp v.regs →
      reaches ⟨pc0 + 4, base, size⟩ rr ws p v (fun w => abi_kept v w ∧ Post v.mem w.zmm w.mem))
    (hpost : ∀ m z m', pre m → Post m z m' → post z m') :
    call_correct mc pc0 sp ra args ws pre post := by
  subst hlen
  have h := prog_routine_run (ra := ra) hok
    (fun r hr => no_overlap_code_after_pad hb (hap r hr).1) (fun r hr => (hap r hr).2) hrun
  refine ensures_of_noibt hb pc0 (fun s y h => ?_) ?_
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · exact ensures_of_returning_value_run_simd ws pre post h.1
      (fun _ _ _ _ _ _ h4 hC _ => ⟨h4, hC⟩)
      (fun _ _ _ _ _ _ _ hR _ _ => hR.1) (fun _ _ _ _ _ _ hp hR _ _ => hpost _ _ _ hp hR.2)

/-- The events of a call of a routine. -/
noncomputable def laid_events (p : prog) (o size : Nat) (args : List (BitVec 64)) (pc0 : Nat)
    (base sp ra : BitVec 64) : List trace_event :=
  leaf_events o (pc0 + 4) sp ra (prog_events p ⟨pc0 + 4, base, size⟩ args sp)

/-- The statement of safety of a routine, from its run. -/
theorem prog_safe {mc tmc : List (BitVec 8)} (hb : mc = [0xf3, 0x0f, 0x1e, 0xfa] ++ tmc)
    {o k : Nat} {args : List (BitVec 64)} (hok : routine_ok tmc p o k = true)
    (hlen : args.length = k)
    {pc0 size : Nat} {base sp ra : BitVec 64} (e : List trace_event)
    {Post : Memory → (BitVec 5 → BitVec 512) → Memory → Prop} (hap : apart pc0 mc.length sp ws)
    (hrun : ∀ v : wide_state, called args sp v.regs →
      reaches ⟨pc0 + 4, base, size⟩ rr ws p v (fun w => abi_kept v w ∧ Post v.mem w.zmm w.mem)) :
    call_safe mc pc0 sp ra args rr ws e (laid_events p o size args pc0 base sp ra) := by
  subst hlen
  have h := prog_routine_run (ra := ra) hok
    (fun r hr => no_overlap_code_after_pad hb (hap r hr).1) (fun r hr => (hap r hr).2) hrun
  have hin : trace_within (laid_events p o size args pc0 base sp ra) ((sp, 8) :: rr) ws :=
    trace_within_jump _ _ (trace_within_load 0 8 List.mem_cons_self
      (BitVec.add_zero _).symm (Nat.le_refl 8) (Arm.trace_within_within h.2
        (fun r h => ⟨r, List.mem_cons_of_mem _ h, inside_refl _ _⟩)
        (fun r h => ⟨r, h, inside_refl _ _⟩)))
  refine ensures_of_noibt hb pc0 (fun s y h => ?_) ?_
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · have hmain := ensures_of_returning_value_run_events (args := args) ws e (fun _ => True)
      hin h.1
      (fun _ _ _ _ _ _ h4 hC _ => ⟨h4, hC⟩)
      (fun _ _ _ _ _ _ _ hR _ _ => hR.1)
    intro st hst
    exact hmain st ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, trivial, hst.2.2.2.2.2⟩

end FrodoAsm.X86
