import NistP.Kernel.Avx
/-! # Second copies for words that are read as doubles -/
namespace NistP.Kernel
open Isa.Kernel
open Isa NistP.Arith

def powZ : Int → Nat → Int
  | .ofNat m, n => .ofNat (m ^ n)
  | .negSucc m, n => bif Nat.beq (n % 2) 0 then .ofNat ((m + 1) ^ n) else -.ofNat ((m + 1) ^ n)

theorem powZ_eq : powZ = Int.pow := by
  funext a n
  show _ = a ^ n
  cases a with
  | ofNat m => simp [powZ]
  | negSucc m =>
    rw [powZ, Int.negSucc_eq]
    cases h : Nat.beq (n % 2) 0
    · rw [Odd.neg_pow (Nat.odd_iff.2 (by have := Nat.ne_of_beq_eq_false h; omega))]; simp
    · rw [Even.neg_pow (Nat.even_iff.2 (Nat.eq_of_beq_eq_true h))]; simp

kernelize powZ
noncomputable def _root_.Int.pow.k2 := powZ.k
theorem _root_.Int.pow.k2_eq : Int.pow.k2 = Int.pow := powZ.k_eq.trans powZ_eq

def onGrid (k : Nat) (w : W) : W :=
  bif F64.expo w != 2047 && F64.val w % .ofNat (2 ^ k) == 0 && Nat.blt (F64.val w / .ofNat (2 ^ k)).natAbs (2 ^ 62) then
    BitVec.ofInt 64 (F64.val w / .ofNat (2 ^ k)) else 0x8000000000000000

theorem onGrid_eq : onGrid = f2i := by
  funext k w
  simp only [onGrid, f2i, Int.ofNat_eq_natCast, Nat.cast_pow, Nat.cast_ofNat, Bool.cond_eq_ite, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    Nat.blt_eq, and_assoc]

kernelize onGrid
noncomputable def _root_.NistP.Arith.f2i.k2 := onGrid.k
theorem _root_.NistP.Arith.f2i.k2_eq : f2i.k2 = f2i := onGrid.k_eq.trans onGrid_eq

kernelize List.get

/-! ## Walks along a function, statement by statement -/
section
open NistP.Arith.Glue

theorem walk_succ (n : Nat) (s : Glue.St) : walk (n + 1) s = walk n (walk 1 s) := by
  cases h : s.body with
  | nil => cases n <;> simp [walk, h]
  | cons t r => simp [walk, h]

def walkStep (s : Glue.St) : Option Glue.St := some (walkFast 1 s)

theorem iter_walk : ∀ {n s t}, iter walkStep n s = some t → walk n s = t
  | 0, _, _, h => by cases h; rfl
  | n + 1, s, _, h => by rw [walk_succ, ← walkFast_eq 1]; exact iter_walk h

@[kernel_rule] theorem walkFast_rule {n s t} (h : iter walkStep n s = some t) : walkFast n s = t := (walkFast_eq n s).trans (iter_walk h)

def okStep (fn : Sym.Trie Stmt) (s : Glue.St) : Option Glue.St := bif walkOk fn 1 s then some (walkFast 1 s) else none

theorem iter_ok {fn} : ∀ {n s t}, iter (okStep fn) n s = some t → walkOk fn n s = true
  | 0, _, _, _ => rfl
  | n + 1, s, _, h => by
    simp only [iter, okStep] at h
    cases c : walkOk fn 1 s <;> rw [c] at h
    · cases h
    · have := iter_ok h
      rw [walkFast_eq] at this
      simp only [walkOk, Bool.and_true] at c ⊢
      rw [c, this]; rfl

@[kernel_rule] theorem walkOk_rule {fn n s t} (h : iter (okStep fn) n s = some t) : walkOk fn n s = true := iter_ok h

kernelize walkStep
kernelize okStep
end

end NistP.Kernel
