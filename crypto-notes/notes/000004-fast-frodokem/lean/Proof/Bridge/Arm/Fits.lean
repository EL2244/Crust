import Proof.Bridge.Walk
import Proof.Bridge.Arm.Classes

/-! # The check of an aarch64 code: both decoders read the same instructions -/

namespace FrodoAsm.Bridge.Arm

open Isa Isa.Core FrodoAsm.Arm

/-- The rows of the shared model's decoder for the words whose bits from 21 on are `n`. -/
def rowsBy (n : Nat) : List A64.Decode.Row :=
  A64.Decode.rows.filter fun r => Nat.beq (Nat.land n (r.mask.toNat >>> 21)) (r.value.toNat >>> 21)

/-- `A64.decode`, in a form that the kernel evaluates quickly. -/
def quick (w : BitVec 32) : Option Instr :=
  strict (w.toNat >>> 21) fun n =>
    ((rowsBy n).find? fun r => w &&& r.mask == r.value && (r.read w).ok).map fun r =>
      { mn := .a (r.read w).ins, ops := (r.read w).off.toList.map (A64.Decode.operand (r.read w).ins) }

theorem quick_eq (w : BitVec 32) : quick w = A64.decode w := by
  rw [quick, strict_eq, rowsBy, List.find?_filter, A64.decode]
  congr 2
  funext r
  cases e : w &&& r.mask == r.value
  · simp
  · have := congrArg (·.toNat >>> 21) (beq_iff_eq.1 e)
    simp only [BitVec.toNat_and, Nat.shiftRight_and_distrib] at this
    simp [← this]

def read : List Byte → Option (Nat × Instr)
  | a :: b :: c :: d :: _ =>
    strict (a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat))) fun n =>
      (shared (BitVec.ofNat 32 n)).bind fun i =>
        if quick (BitVec.ofNat 32 n) = some i then some (4, i) else none
  | _ => none

/-- The flags, the lanes 0 to 3 of the vector registers, x0 to x30 and the stack pointer. -/
def own (l : Loc) : Bool :=
  flag l || l == A64.spLoc ||
    Loc.v 0 0 ≤ l && l < Loc.count && (l % 8 < 4 || l % 8 == 7 && l != A64.fpsrLoc)

def arch : Arch where
  c := convention
  ret := [0xc0, 0x03, 0x5f, 0xd6]
  own := own
  read := read

def fits (mc : List Byte) : Prop := ∃ k, passes arch mc k = true

theorem read_sound {l : List Byte} {n : Nat} {i : Instr} (h : read l = some (n, i)) :
    n = 4 ∧ ∃ a b c d t, l = a :: b :: c :: d :: t ∧ A64.decode (d ++ c ++ b ++ a) = some i ∧
      shared (d ++ c ++ b ++ a) = some i := by
  unfold read at h
  split at h
  next a b c d t =>
    have e : BitVec.ofNat 32 (a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat))) =
        d ++ c ++ b ++ a := by
      apply BitVec.eq_of_toNat_eq
      have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
      simp only [BitVec.toNat_append, BitVec.toNat_ofNat]
      rw [← Nat.shiftLeft_add_eq_or_of_lt c.isLt, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt,
        ← Nat.shiftLeft_add_eq_or_of_lt a.isLt]
      simp only [Nat.shiftLeft_eq]
      omega
    simp only [strict_eq, quick_eq, e, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, h1, h2, rfl, rfl⟩ := h
    exact ⟨rfl, a, b, c, d, t, rfl, h2, h1⟩
  next => cases h

theorem fetches : Fetches arch where
  dvd := by decide
  sym _ := rfl
  code {l n i m a} h hm ha := by
    obtain ⟨rfl, b0, b1, b2, b3, t, rfl, h1, -⟩ := read_sound h
    have g := bytes_eq_iff.1 hm
    have g0 : m a = b0 := (congrArg m (BitVec.add_zero a).symm).trans (g 0 (by simp))
    have g1 : m (a + 1) = b1 := g 1 (by simp)
    have g2 : m (a + 2) = b2 := g 2 (by simp)
    have g3 : m (a + 3) = b3 := g 3 (by simp)
    show (if a.toNat % 4 = 0 then _ else _) = _
    rw [ite_eq_left (show a.toNat % 4 = 0 from ha), g0, g1, g2, g3, h1]
    rfl

end FrodoAsm.Bridge.Arm
