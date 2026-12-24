import Proof.Model.Call

/-!
# Stepping the x86-64 model

An x86-64 instruction has no fixed length, and `x86` steps by any number of bytes at the instruction
pointer that decode with none left, so a proof that a state steps by one instruction must rule the
other lengths out. `decodes_to l instr` does so: the bytes `l` decode to `instr` whatever follows
them, and no proper prefix of them decodes with none left.
-/

namespace FrodoAsm.X86

/-- No proper prefix of `l` decodes with none left. -/
def strict_prefixes_fail (l : List (BitVec 8)) : Bool :=
  (List.range l.length).all fun k =>
    match decode (l.take k) with
    | some (_, []) => false
    | _ => true

/-- `decodes_to l instr`: the bytes `l` are those of exactly one instruction, `instr`. -/
structure decodes_to (l : List (BitVec 8)) (instr : instruction) : Prop where
  /-- The bytes decode to `instr`, and leave what follows them. -/
  decode : ∀ t, decode (l ++ t) = some (instr, t)
  /-- No proper prefix of the bytes is an instruction. -/
  prefixes : strict_prefixes_fail l = true

/-! ## Code in memory -/

/-- Two lists one after the other are in memory exactly when the first is, and the second is at
the address after it. -/
theorem holds_code_append (s : X86State) (pc : BitVec 64) (l1 l2 : List (BitVec 8)) :
    holds_code s pc (l1 ++ l2) ↔
      holds_code s pc l1 ∧ holds_code s (pc + BitVec.ofNat 64 l1.length) l2 :=
  load_list_append pc l1 l2 s.memory

/-- The first bytes of a list in memory are in memory. -/
theorem holds_code_take {s : X86State} {pc : BitVec 64} {l : List (BitVec 8)}
    (h : holds_code s pc l) (k : Nat) : holds_code s pc (l.take k) := by
  rw [← List.take_append_drop k l, holds_code_append] at h
  exact h.1

/-- The bytes of a list in memory from an offset are in memory from that offset. -/
theorem holds_code_drop {s : X86State} {pc : BitVec 64} {l : List (BitVec 8)}
    (h : holds_code s pc l) (o : Nat) (ho : o ≤ l.length) :
    holds_code s (pc + BitVec.ofNat 64 o) (l.drop o) := by
  rw [← List.take_append_drop o l, holds_code_append, List.length_take,
    Nat.min_eq_left ho] at h
  exact h.2

/-- The empty list is in memory at every address: the read of no byte is the empty list, by
computation. -/
theorem holds_code_nil (s : X86State) (pc : BitVec 64) : holds_code s pc [] := rfl

/-- The bytes of a list in memory from an offset, `n` of them at most, are in memory from that
offset. Past the end of the list there is no byte, so the lemma has no hypothesis on `o`. -/
theorem holds_code_drop_take {s : X86State} {pc : BitVec 64} {l : List (BitVec 8)}
    (h : holds_code s pc l) (o n : Nat) :
    holds_code s (pc + BitVec.ofNat 64 o) ((l.drop o).take n) := by
  by_cases ho : o ≤ l.length
  · exact holds_code_take (holds_code_drop h o ho) n
  · -- The offset is past the end: the list from there is empty.
    have hnil : l.drop o = [] := List.drop_eq_nil_of_le (Nat.le_of_lt (Nat.lt_of_not_le ho))
    rw [hnil, List.take_nil]
    exact holds_code_nil s (pc + BitVec.ofNat 64 o)

/-- Two lists of one length in memory at one address are one list. -/
theorem holds_code_unique {s : X86State} {pc : BitVec 64} {l l' : List (BitVec 8)}
    (h : holds_code s pc l) (h' : holds_code s pc l') (hlen : l'.length = l.length) :
    l' = l := by
  unfold holds_code at h h'
  rw [hlen] at h'
  exact h'.symm.trans h

/-- A program in the memory of a state is in the memory of every state with that memory. -/
theorem holds_code_of_memory_eq {s s' : X86State} {pc : BitVec 64} {l : List (BitVec 8)}
    (h : holds_code s pc l) (hs' : s'.memory = s.memory) : holds_code s' pc l := by
  show load_list pc l.length s'.memory = l
  rw [hs']
  exact h

/-! ## Stepping -/

theorem at_ret_iff {s : X86State} : Model.X86.at_ret s ↔ holds_code s (s.RIP) [0xc3] := by
  have : load_list (s.RIP) 1 s.memory = [s.memory s.RIP] := by
    simp [load_list, Isa.Core.Mem.bytes]
  show _ ↔ load_list (s.RIP) 1 s.memory = _
  rw [this, List.cons.injEq, and_iff_left rfl]; rfl

/-- The bytes at an address that are those of one instruction decode to no other, at no other
length. -/
theorem x86_fetch_unique {s : X86State} {pc : BitVec 64} {l l' : List (BitVec 8)}
    {instr instr' : instruction} (hl : holds_code s pc l) (hd : decodes_to l instr)
    (hl' : holds_code s pc l') (hdec : decode l' = some (instr', [])) :
    l'.length = l.length ∧ instr' = instr := by
  by_cases hle : l.length ≤ l'.length
  · -- `l'` is `l` and what follows it, which the decoder leaves.
    have hhead : l'.take l.length = l :=
      holds_code_unique hl (holds_code_take hl' l.length)
        (by rw [List.length_take, Nat.min_eq_left hle])
    rw [← List.take_append_drop l.length l', hhead, hd.decode] at hdec
    have htail : l'.drop l.length = [] := congrArg (fun r => r.2) (Option.some.inj hdec)
    have hinstr : instr = instr' := congrArg (fun r => r.1) (Option.some.inj hdec)
    refine ⟨?_, hinstr.symm⟩
    rw [← List.take_append_drop l.length l', htail, hhead, List.append_nil]
  · -- `l'` is a proper prefix of `l`, and no such prefix decodes.
    have hlt : l'.length < l.length := Nat.lt_of_not_le hle
    have hhead : l.take l'.length = l' :=
      holds_code_unique hl' (holds_code_take hl l'.length)
        (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)])
    have hfail := List.all_eq_true.mp hd.prefixes l'.length (List.mem_range.mpr hlt)
    rw [hhead, hdec] at hfail
    exact absurd hfail Bool.false_ne_true

/-- The steps from a state that is at a known instruction of a program: those of that
instruction, after the instruction pointer has advanced. -/
theorem x86_iff_of_holds_code {s : X86State} {pc : BitVec 64} {code l : List (BitVec 8)}
    {o : Nat} {instr : instruction} (hcode : holds_code s pc code) (ho : o ≤ code.length)
    (hl : (code.drop o).take l.length = l) (hpc : s.RIP = pc + BitVec.ofNat 64 o)
    (hdec : decodes_to l instr) (s' : X86State) :
    x86 s s' ↔
      x86_effect instr ({ s with RIP := (pc + BitVec.ofNat 64 (o + l.length)) }) s' := by
  have hhere : holds_code s (s.RIP) l := by
    rw [hpc, ← hl]
    exact holds_code_take (holds_code_drop hcode o ho) l.length
  have hnext : ((s.RIP) + (BitVec.ofNat 64 l.length)) =
      pc + BitVec.ofNat 64 (o + l.length) := by
    rw [hpc, BitVec.add_assoc, BitVec.ofNat_add]
  unfold x86
  constructor
  · rintro ⟨l', instr', hl', hdec', h⟩
    obtain ⟨hlen, rfl⟩ := x86_fetch_unique hhere hdec hl' hdec'
    rwa [hlen, hnext] at h
  · intro h
    exact ⟨l, instr, hhere, by simpa using hdec.decode [], by rwa [hnext]⟩

/-- A step that has one successor. -/
theorem after_unique {S : Type} {t : S} {P : S → Prop} : after (fun s' => s' = t) P ↔ P t :=
  ⟨fun h => h.2 t rfl, fun h => ⟨⟨t, rfl⟩, fun _ e => e ▸ h⟩⟩

/-- The step of a jump. -/
theorem after_jump {c : condition} {o : operand} {s : X86State} {P : X86State → Prop} :
    after (x86_effect (JCC c o) s) P ↔
      P { s with RIP := jump_target c o s, events := .Jumps s.RIP (jump_target c o s) :: s.events } :=
  after_unique

/-- The steps before the return. -/
abbrev x86_body : X86State → X86State → Prop := body x86 Model.X86.at_ret

/-- One step of a program in memory, not its return: the state steps, and `surely` holds of every state its
instruction leads to. -/
theorem surely_x86_step {Q : X86State → Prop} {s : X86State} (pc : BitVec 64)
    (code : List (BitVec 8)) (o : Nat) (l : List (BitVec 8)) {instr : instruction}
    (hcode : holds_code s pc code) (ho : o ≤ code.length)
    (hl : (code.drop o).take l.length = l) (hpc : s.RIP = pc + BitVec.ofNat 64 o)
    (hdec : decodes_to l instr) (hn : instr ≠ RET)
    (h : after (x86_effect instr ({ s with RIP := (pc + BitVec.ofNat 64 (o + l.length)) }))
      (surely x86_body Q)) :
    surely x86_body Q s := by
  have hr : ¬ Model.X86.at_ret s := fun hr => by
    have hhere : holds_code s (s.RIP) l := by
      rw [hpc, ← hl]
      exact holds_code_take (holds_code_drop hcode o ho) l.length
    exact hn (x86_fetch_unique hhere hdec (at_ret_iff.1 hr) (instr' := RET) (by decide +kernel)).2.symm
  refine .later ?_ ?_
  · obtain ⟨s', hs'⟩ := h.1
    exact ⟨s', hr, (x86_iff_of_holds_code hcode ho hl hpc hdec s').2 hs'⟩
  · intro s' hs'
    exact h.2 s' ((x86_iff_of_holds_code hcode ho hl hpc hdec s').1 hs'.2)

/-- `surely_x86_step` from one fact of the program: the `n` bytes at offset `o` of `code`
are `l`, the bytes of the instruction. The lemma does not ask that `o` is inside `code`, and a
proof that has `hl` as a theorem does not compute with `code`. -/
theorem surely_x86_step_at {Q : X86State → Prop} {s : X86State} (pc : BitVec 64)
    (code : List (BitVec 8)) (o : Nat) (l : List (BitVec 8)) {n : Nat} {instr : instruction}
    (hcode : holds_code s pc code) (hl : (code.drop o).take n = l)
    (hpc : s.RIP = pc + BitVec.ofNat 64 o) (hdec : decodes_to l instr) (hn : instr ≠ RET)
    (h : after (x86_effect instr ({ s with RIP := (pc + BitVec.ofNat 64 (o + l.length)) }))
      (surely x86_body Q)) :
    surely x86_body Q s := by
  -- The bytes of the instruction are in memory at its address: they are a program of one
  -- instruction, at offset 0 of itself.
  have hhere : holds_code s (pc + BitVec.ofNat 64 o) l := hl ▸ holds_code_drop_take hcode o n
  have hl0 : (l.drop 0).take l.length = l := by rw [List.drop_zero, List.take_length]
  have hpc0 : s.RIP = pc + BitVec.ofNat 64 o + BitVec.ofNat 64 0 :=
    hpc.trans (BitVec.add_zero _).symm
  -- The address after the instruction is the same from either program.
  have hnext : pc + BitVec.ofNat 64 o + BitVec.ofNat 64 (0 + l.length) =
      pc + BitVec.ofNat 64 (o + l.length) :=
    calc pc + BitVec.ofNat 64 o + BitVec.ofNat 64 (0 + l.length)
        = pc + BitVec.ofNat 64 o + BitVec.ofNat 64 l.length := by rw [Nat.zero_add]
      _ = pc + (BitVec.ofNat 64 o + BitVec.ofNat 64 l.length) := BitVec.add_assoc _ _ _
      _ = pc + BitVec.ofNat 64 (o + l.length) := by rw [BitVec.ofNat_add]
  refine surely_x86_step (pc + BitVec.ofNat 64 o) l 0 l hhere (Nat.zero_le l.length) hl0 hpc0
    hdec hn ?_
  rw [hnext]
  exact h

/-! ## The instructions of a code -/

/-- `straight_decoded code o is o'`: the code has the instructions `is` one after another from
offset `o` to offset `o'`, the offset after the last. -/
inductive straight_decoded (code : List (BitVec 8)) : Nat → List instruction → Nat → Prop
  /-- No instruction, from an offset to itself. -/
  | nil (o : Nat) : straight_decoded code o [] o
  /-- An instruction whose bytes `l` are at offset `o` and decode to it, and then the
  instructions from the offset after those bytes. The count `n` of the bytes taken is that of
  the theorem of the bytes. -/
  | cons {o n o' : Nat} {l : List (BitVec 8)} {i : instruction} {is : List instruction}
      (hl : (code.drop o).take n = l) (hd : decodes_to l i)
      (h : straight_decoded code (o + l.length) is o') : straight_decoded code o (i :: is) o'

end FrodoAsm.X86
