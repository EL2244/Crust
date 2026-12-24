import Proof.Arm.TermRun

/-!
# The words that a symbolic run reads, and the branches

`dec_sound` is that no word of a class is a branch, so that the decoder gives it the steps of its
parts. The second part has the branches, which end a run.
-/

namespace FrodoAsm.Arm.Term

open trace_event

/-- A list of classes has no word with the bits `v` under the mask `m`, if each class differs
from `v` at a bit of both masks. -/
private theorem classify_none {cs : List Class} {m v w : BitVec 32} (hw : w &&& m = v)
    (h : cs.all (fun c => c.value &&& m != v &&& c.mask) = true) : classify cs w = none := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.all_cons, Bool.and_eq_true, bne_iff_ne] at h
    unfold classify
    rw [cond_eq_ite, ite_eq_right, ih h.2]
    intro hc
    have hc : w &&& c.mask = c.value := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hc)
    exact h.1 (by rw [← hc, ← hw, BitVec.and_assoc, BitVec.and_assoc, BitVec.and_comm c.mask m])

theorem dec_ret : dec 0xd65f03c0#32 = none := by decide +kernel

theorem dec_sound : Sound dec := by
  intro w i h
  have other {m v : BitVec 32}
      (hc : classes.all (fun c => c.value &&& m != v &&& c.mask) = true) : ¬ w &&& m = v :=
    fun hw => by rw [dec, classify_none hw hc] at h; cases h
  rw [decode, ite_eq_right (other (by decide +kernel)), ite_eq_right (other (by decide +kernel)),
    ite_eq_right (fun e => by rw [e, dec_ret] at h; cases h), h]
  rfl

/-! ## Branches -/

/-- The word at index i has value under mask, and its offset of 19 bits leads to index t. -/
def branch_at (prog : List (BitVec 32)) (i : Nat) (value : BitVec 32) (t : Nat) : Bool :=
  match prog[i]? with
  | some w => w &&& 0xFF00001F#32 == value && BitVec.extractLsb' 5 19 w != 1 &&
    BitVec.ofNat 64 (4 * i) + branch_offset w == BitVec.ofNat 64 (4 * t)
  | none => false

private theorem pc_back (pc : BitVec 64) (i : Nat) :
    ((pc + BitVec.ofNat 64 (4 * (i + 1))) - 4) = pc + BitVec.ofNat 64 (4 * i) := by
  rw [Nat.mul_succ, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact BitVec.add_sub_cancel _ _

section
variable {Q : ArmState → Prop} {pc : BitVec 64} {prog : List (BitVec 32)} {i t : Nat}
  {regs : BitVec 5 → BitVec 64} {simd : BitVec 5 → BitVec 128} {fl : Bool} {mem : Memory}
  {ev : List trace_event}

/-- A conditional branch at index i to index t, taken where c holds. -/
private theorem surely_branch {w : BitVec 32} {test : ArmState → Bool} (hi : prog[i]? = some w)
    (hn : w ≠ 0xd65f03c0#32) (hd : decode w = some (branch_if test w))
    (ht : BitVec.ofNat 64 (4 * i) + branch_offset w = BitVec.ofNat 64 (4 * t))
    (hcode : program_at mem pc prog) (c : Prop) [Decidable c]
    (hc : test ⟨pc + BitVec.ofNat 64 (4 * (i + 1)), regs, simd, fl, mem, ev⟩ = true ↔ c)
    (hQ : surely arm_body Q
      ⟨if c then pc + BitVec.ofNat 64 (4 * t) else pc + BitVec.ofNat 64 (4 * (i + 1)), regs, simd,
        fl, mem, Jumps (pc + BitVec.ofNat 64 (4 * i))
          (if c then pc + BitVec.ofNat 64 (4 * t) else pc + BitVec.ofNat 64 (4 * (i + 1))) :: ev⟩) :
    surely arm_body Q ⟨pc + BitVec.ofNat 64 (4 * i), regs, simd, fl, mem, ev⟩ := by
  refine surely_body_step pc prog i w hi hn hcode rfl hd ⟨⟨_, rfl⟩, fun s' hs' => ?_⟩
  rw [show s' = _ from hs']
  simp only [jump_to, hc, pc_back, BitVec.add_assoc pc, ht]
  exact hQ

/-- B.NE at index i to index t, taken where c holds. -/
theorem surely_bne (h : branch_at prog i 0x54000001#32 t = true)
    (hcode : program_at mem pc prog) (c : Prop) [Decidable c] (hc : fl = false ↔ c)
    (hQ : surely arm_body Q
      ⟨if c then pc + BitVec.ofNat 64 (4 * t) else pc + BitVec.ofNat 64 (4 * (i + 1)), regs, simd,
        fl, mem, Jumps (pc + BitVec.ofNat 64 (4 * i))
          (if c then pc + BitVec.ofNat 64 (4 * t) else pc + BitVec.ofNat 64 (4 * (i + 1))) :: ev⟩) :
    surely arm_body Q ⟨pc + BitVec.ofNat 64 (4 * i), regs, simd, fl, mem, ev⟩ := by
  unfold branch_at at h
  split at h
  next w hi =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨⟨hw, h1⟩, ht⟩ := h
    refine surely_branch hi (fun e => by rw [e] at hw; cases hw)
      (by rw [decode, ite_eq_left hw, ite_eq_right h1]) ht hcode c ?_ hQ
    rw [← hc, Bool.not_eq_true']
  next => cases h

/-- CBZ of register r at index i to index t, taken where c holds. -/
theorem surely_cbz (r : BitVec 5) (hr : r ≠ 31#5)
    (h : branch_at prog i (0xB4000000#32 ||| r.setWidth 32) t = true)
    (hcode : program_at mem pc prog) (c : Prop) [Decidable c] (hc : regs r = 0#64 ↔ c)
    (hQ : surely arm_body Q
      ⟨if c then pc + BitVec.ofNat 64 (4 * t) else pc + BitVec.ofNat 64 (4 * (i + 1)), regs, simd,
        fl, mem, Jumps (pc + BitVec.ofNat 64 (4 * i))
          (if c then pc + BitVec.ofNat 64 (4 * t) else pc + BitVec.ofNat 64 (4 * (i + 1))) :: ev⟩) :
    surely arm_body Q ⟨pc + BitVec.ofNat 64 (4 * i), regs, simd, fl, mem, ev⟩ := by
  unfold branch_at at h
  split at h
  next w hi =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨⟨hw0, h1⟩, ht⟩ := h
    have hw : w &&& 0xFF000000#32 = 0xB4000000#32 := by
      have : ∀ r : BitVec 5,
          (0xB4000000#32 ||| r.setWidth 32) &&& 0xFF000000#32 = 0xB4000000#32 := by
        decide
      rw [← this r, ← hw0, BitVec.and_assoc]
      rfl
    have hreg : BitVec.extractLsb' 0 5 w = r := by
      have : BitVec.extractLsb' 0 5 w = BitVec.extractLsb' 0 5 (w &&& 0xFF00001F#32) := by
        rw [BitVec.extractLsb'_and]
        exact BitVec.and_allOnes.symm
      rw [this, hw0]
      exact (by decide : ∀ r : BitVec 5,
        BitVec.extractLsb' 0 5 (0xB4000000#32 ||| r.setWidth 32) = r) r
    have hne : ¬ w &&& 0xFF00001F#32 = 0x54000001#32 := by
      rw [hw0]
      exact (by decide : ∀ r : BitVec 5,
        ¬ 0xB4000000#32 ||| r.setWidth 32 = 0x54000001#32) r
    have hz : zsrc (fld 0 w) = .x r := by
      have : Nat.beq r.toNat 31 = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]
        exact fun h' => hr (BitVec.eq_of_toNat_eq h')
      rw [fld, hreg, zsrc, this]
      rfl
    refine surely_branch hi (fun e => by rw [e] at hw; cases hw)
      (by rw [decode, ite_eq_right hne, ite_eq_left hw, ite_eq_right h1]) ht hcode c ?_ hQ
    rw [← hc, hz]
    exact beq_iff_eq
  next => cases h

/-- RET at index i. -/
theorem surely_ret (h : prog[i]? = some 0xd65f03c0#32) (hcode : program_at mem pc prog)
    (hQ : Q ⟨regs 30#5, regs, simd, fl, mem,
      Jumps (pc + BitVec.ofNat 64 (4 * i)) (regs 30#5) :: ev⟩) :
    returns_with arm Model.Arm.at_ret Q
      ⟨pc + BitVec.ofNat 64 (4 * i), regs, simd, fl, mem, ev⟩ := by
  have hd : decode 0xd65f03c0#32 = some fun s s' => s' = jump_to s (s.registers 30#5) := by
    rw [decode, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  refine returns_with_step pc prog i h hcode rfl hd ⟨⟨_, rfl⟩, fun s' hs' => ?_⟩
  rw [← pc_back pc i] at hQ
  rw [show s' = _ from hs']
  exact hQ

end

end FrodoAsm.Arm.Term
