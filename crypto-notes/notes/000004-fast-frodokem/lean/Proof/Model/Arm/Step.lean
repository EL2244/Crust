import Proof.Common.MemFrame
import Proof.Model.Arm.Decode
import Proof.Model.Logic

/-! # A step of aarch64, code in memory, and what a call passes and keeps -/

namespace FrodoAsm.Arm

/-- The bytes `l` are in memory at `pc`. -/
def holds_code (s : ArmState) (pc : BitVec 64) (l : List (BitVec 8)) : Prop :=
  load_list pc l.length s.memory = l

/-- The bytes `l` are in memory at `pc`, which is a multiple of four. -/
def aligned_holds_code (s : ArmState) (pc : BitVec 64) (l : List (BitVec 8)) : Prop :=
  aligned 4 pc ∧ holds_code s pc l

/-- A step: the word at the program counter, run from the state with the counter past it. -/
def arm (s s' : ArmState) : Prop :=
  ∃ w r, aligned_holds_code s s.PC (le_bytes 4 w.toNat) ∧ decode w = some r ∧
    r { s with PC := s.PC + 4 } s'

/-- The arguments are in the registers from 0 up. -/
def passes_args (args : List (BitVec 64)) (s : ArmState) : Prop :=
  (List.range args.length).map (fun i => s.registers (BitVec.ofNat 5 i)) = args

/-- What a call keeps: the registers from 18 up, the low halves of the vector registers 8 to 15,
and the memory outside the regions `ws`. -/
def frame (ws : List (BitVec 64 × Nat)) (s s' : ArmState) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → s'.registers i = s.registers i) ∧
    (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
      (bits_at (s'.vregs i) 0 64 : BitVec 64) = bits_at (s.vregs i) 0 64) ∧
    agrees_outside ws s.memory s'.memory

theorem length_bytes_of_words (ws : List (BitVec 32)) :
    (bytes_of_words ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [bytes_of_words, le_bytes, List.length_append, List.length_map,
      List.length_range, ih, List.length_cons]; omega

theorem holds_code_append (s : ArmState) (pc : BitVec 64) (l1 l2 : List (BitVec 8)) :
    holds_code s pc (l1 ++ l2) ↔
      holds_code s pc l1 ∧ holds_code s (pc + BitVec.ofNat 64 l1.length) l2 :=
  load_list_append pc l1 l2 s.memory

/-- Each word of a program in memory is in memory. -/
theorem holds_code_word (s : ArmState) (pc : BitVec 64) (ws : List (BitVec 32)) (i : Nat)
    (hi : i < ws.length) (h : holds_code s pc (bytes_of_words ws)) :
    holds_code s (pc + BitVec.ofNat 64 (4 * i)) (le_bytes 4 ws[i].toNat) := by
  induction ws generalizing pc i with
  | nil => cases hi
  | cons w ws ih =>
    obtain ⟨h1, h2⟩ := (holds_code_append s pc _ _).1 h
    cases i with
    | zero => simpa using h1
    | succ i =>
      have := ih _ i (Nat.lt_of_succ_lt_succ hi) h2
      rwa [add_ofNat_add_ofNat, show (le_bytes 4 w.toNat).length + 4 * i = 4 * (i + 1) by
        simp only [le_bytes, List.length_map, List.length_range]; omega] at this

/-- One address holds one word. -/
theorem holds_code_word_unique {s : ArmState} {pc : BitVec 64} {v w : BitVec 32}
    (hv : holds_code s pc (le_bytes 4 v.toNat)) (hw : holds_code s pc (le_bytes 4 w.toNat)) :
    v = w := by
  have h : le_bytes 4 v.toNat = le_bytes 4 w.toNat := by
    unfold holds_code at hv hw
    simp only [le_bytes, List.length_map, List.length_range] at hv hw ⊢
    exact hv.symm.trans hw
  have := congrArg le_value h
  rw [le_value_le_bytes, le_value_le_bytes, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt w.isLt] at this
  exact BitVec.eq_of_toNat_eq this

/-- The steps at word `i` of a program in memory are those of the word. -/
theorem arm_iff_of_holds_code {s : ArmState} {pc : BitVec 64} {ws : List (BitVec 32)} {i : Nat}
    {instr : ArmState → ArmState → Prop} (hi : i < ws.length)
    (hcode : aligned_holds_code s pc (bytes_of_words ws))
    (hpc : s.PC = pc + BitVec.ofNat 64 (4 * i)) (hdec : decode ws[i] = some instr)
    (s' : ArmState) :
    arm s s' ↔ instr { s with PC := pc + BitVec.ofNat 64 (4 * (i + 1)) } s' := by
  have hb := holds_code_word s pc ws i hi hcode.2
  rw [← hpc] at hb
  have hnext : s.PC + 4 = pc + BitVec.ofNat 64 (4 * (i + 1)) := by
    rw [hpc]
    exact add_ofNat_add_ofNat pc (4 * i) 4
  have hal : aligned 4 s.PC := by
    have := hcode.1
    unfold aligned at this ⊢
    rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [← hnext]
  constructor
  · rintro ⟨w, r, hw, hd, hr⟩
    rw [← holds_code_word_unique hb hw.2, hdec] at hd
    cases hd
    exact hr
  · exact fun h => ⟨_, _, ⟨hal, hb⟩, hdec, h⟩

end FrodoAsm.Arm
