import Proof.X86.WideSound
import Proof.X86.MemFrame

/-!
# A run in registers of 512 bits at an offset of a code

`wide_at Q code pc masks o v` is that `Q` is surely true of the states at offset `o` of a
code that have the fields of `v`. The lemmas take it back over a list of instructions of
`wide_class` and over a conditional jump.
-/

namespace FrodoAsm.X86

open trace_event

/-- The state after a jump from `src` to `dst`. -/
def wide_state.jump (v : wide_state) (src dst : BitVec 64) : wide_state :=
  { v with ev := Jumps src dst :: v.ev }

/-- What is surely true of a run, `Q`, is surely true of each state at offset `o` of the
code `code` at `pc` that has the state `v` and the mask registers `masks`. -/
def wide_at (Q : X86State → Prop) (code : List (BitVec 8)) (pc : Nat) (masks : BitVec 3 → BitVec 64)
    (o : Nat) (v : wide_state) : Prop :=
  ∀ fl : Bool, zf_holds v.zf fl →
    holds_code ⟨BitVec.ofNat 64 pc + BitVec.ofNat 64 o, v.regs, v.zmm, masks, fl, v.mem, v.ev⟩
      (BitVec.ofNat 64 pc) code →
    surely x86_body Q
      ⟨BitVec.ofNat 64 pc + BitVec.ofNat 64 o, v.regs, v.zmm, masks, fl, v.mem, v.ev⟩

variable {Q : X86State → Prop} {code : List (BitVec 8)} {pc : Nat} {masks : BitVec 3 → BitVec 64}
  {rr ws : List (BitVec 64 × Nat)}

/-- Over a list of instructions whose events are in bounds, from the state that it leaves. -/
theorem wide_at_trace {o o' : Nat} {is : List instruction} (hdec : straight_decoded code o is o')
    (hall : is.all wide_class = true)
    (hno : ∀ r : BitVec 64 × Nat, r ∈ ws → no_overlap (BitVec.ofNat 64 pc, code.length) r)
    {v : wide_state} (hin : trace_within (wide_trace is v) rr ws)
    (h : wide_at Q code pc masks o' (wide_run is v)) : wide_at Q code pc masks o v := by
  induction hdec generalizing v with
  | nil o => exact h
  | @cons o n o' l i is hl hd _ ih =>
    obtain ⟨hi, hrest⟩ := Bool.and_eq_true_iff.1 hall
    have hins := (trace_within_append _ _ rr ws).1 hin
    intro fl hz hcode
    refine surely_x86_step_at (BitVec.ofNat 64 pc) code o l hcode hl rfl hd
      (fun e => by rw [e] at hi; cases hi) ?_
    refine after_mono ?_ (wide_step_sound hi
      (BitVec.ofNat 64 pc + BitVec.ofNat 64 (o + l.length))
      v.regs v.zmm masks fl v.mem v.ev v.zf hz)
    rintro s' ⟨fl', rfl, hz'⟩
    exact ih hrest hins.1 h fl' hz'
      (holds_code_of_agrees_outside hcode (wide_step_agrees hins.2) hno)

/-- Over a list of instructions, from the state that it leaves. -/
theorem wide_at_run {o o' : Nat} {is : List instruction} (hdec : straight_decoded code o is o')
    (hall : is.all wide_class = true)
    (hno : ∀ r : BitVec 64 × Nat, r ∈ ws → no_overlap (BitVec.ofNat 64 pc, code.length) r)
    {v : wide_state} {evs : List trace_event} (hev : (wide_run is v).ev = evs ++ v.ev)
    (hin : trace_within evs rr ws)
    (h : wide_at Q code pc masks o' (wide_run is v)) : wide_at Q code pc masks o v :=
  wide_at_trace (rr := rr) hdec hall hno (wide_trace_of_ev hev ▸ hin) h

/-- Over `JNE`, to `t` where the zero flag is clear. -/
theorem wide_at_jne {o o' t n : Nat} {l : List (BitVec 8)} {op : operand} {w : BitVec 64}
    (hl : (code.drop o).take n = l) (hd : decodes_to l (JCC .IfNotZero op))
    (hop : (∃ i : BitVec 8, op = Imm8 i ∧ w = sign_ext i) ∨
      ∃ i : BitVec 32, op = Imm32 i ∧ w = sign_ext i)
    (ho : o + l.length = o') (ht : BitVec.ofNat 64 o' + w = BitVec.ofNat 64 t)
    {v : wide_state} {eq : Bool} (hzf : v.zf = some eq)
    (h : wide_at Q code pc masks (if eq then o' else t)
      (v.jump (BitVec.ofNat 64 pc + BitVec.ofNat 64 o')
        (BitVec.ofNat 64 pc + BitVec.ofNat 64 (if eq then o' else t)))) :
    wide_at Q code pc masks o v := by
  intro fl hz hcode
  have hflag := hz eq hzf
  have htarget : BitVec.ofNat 64 pc + (BitVec.ofNat 64 o' + w) =
      BitVec.ofNat 64 pc + BitVec.ofNat 64 t := congrArg (BitVec.ofNat 64 pc + ·) ht
  have hnext := h fl hz (holds_code_of_memory_eq hcode rfl)
  refine surely_x86_step_at (BitVec.ofNat 64 pc) code o l hcode hl rfl hd nofun ?_
  rw [ho]
  have hw : gpr_source v.regs v.mem op = w := by
    rcases hop with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;> rfl
  rw [after_jump]
  subst hflag
  simp only [jump_target, hw, BitVec.add_assoc, htarget]
  cases fl <;> exact hnext

/-- Over `JE`, to `t` where the zero flag is set. -/
theorem wide_at_je {o o' t n : Nat} {l : List (BitVec 8)} {op : operand} {w : BitVec 64}
    (hl : (code.drop o).take n = l) (hd : decodes_to l (JCC .IfZero op))
    (hop : (∃ i : BitVec 8, op = Imm8 i ∧ w = sign_ext i) ∨
      ∃ i : BitVec 32, op = Imm32 i ∧ w = sign_ext i)
    (ho : o + l.length = o') (ht : BitVec.ofNat 64 o' + w = BitVec.ofNat 64 t)
    {v : wide_state} {eq : Bool} (hzf : v.zf = some eq)
    (h : wide_at Q code pc masks (if eq then t else o')
      (v.jump (BitVec.ofNat 64 pc + BitVec.ofNat 64 o')
        (BitVec.ofNat 64 pc + BitVec.ofNat 64 (if eq then t else o')))) :
    wide_at Q code pc masks o v := by
  intro fl hz hcode
  have hflag := hz eq hzf
  have htarget : BitVec.ofNat 64 pc + (BitVec.ofNat 64 o' + w) =
      BitVec.ofNat 64 pc + BitVec.ofNat 64 t := congrArg (BitVec.ofNat 64 pc + ·) ht
  have hnext := h fl hz (holds_code_of_memory_eq hcode rfl)
  refine surely_x86_step_at (BitVec.ofNat 64 pc) code o l hcode hl rfl hd nofun ?_
  rw [ho]
  have hw : gpr_source v.regs v.mem op = w := by
    rcases hop with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;> rfl
  rw [after_jump]
  subst hflag
  simp only [jump_target, hw, BitVec.add_assoc, htarget]
  cases fl <;> exact hnext

end FrodoAsm.X86
