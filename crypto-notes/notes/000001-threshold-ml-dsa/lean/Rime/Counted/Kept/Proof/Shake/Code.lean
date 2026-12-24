import Rime.Counted.Kept.Proof.Plan
import Rime.Counted.Proof.Answers.Join
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Kept
open Cost.Val Rime.Counted Rime.Counted.Answers
open Rime (Row)
variable (n : ℕ) (up sis : Bool) (P : Pars) (feed test : Code)

def blocks : ℕ := if up then 7 else 3
def cutBytes : ℕ := max (144 + 32 * n) (164 + 32 * Answers.most n)
def headC : Code := .ite (by' .sub (.comp .fst .fst) (blocks up - 1)) .snd
  (by' .low (ap .add .snd (ap .shl (.comp .snd .fst) (by' .mul (.comp .fst .fst) 1088))) (1088 * blocks up))
def shaStep : Code := .comp (.pair (.comp .fst .snd) (if sis then feed else .num 0))
  (.pair .fst (.pair (.comp (headC up) (.pair .fst (.comp .fst .snd))) (.comp .snd .snd)))
def setC : Code := if up then by' .eq .id 832 else .num 0
def flagsC : Code := .comp (.pair (.ite (.ite (by' .sub .id (cutBytes n)) (setC up) (.num 1)) (by' .add (by' .mul .id 8) 1) (.num 0)) (setC up))
  (ap .add (by' .mul .fst 136) .snd)
def setBit (l : ℕ) : ℕ := if up ∧ l = 832 then 1 else 0
def readBits (l : ℕ) : ℕ := if l ≤ cutBytes n ∨ up ∧ l = 832 then 8 * l + 1 else 0
def gotC : Code := .ite (if sis then .num 1 else .comp .fst .fst)
  (.comp (headC up) (.comp (.pair (.pair (.comp .fst (.comp .fst .fst)) (.comp .snd .fst)) (.comp .fst (.comp .fst .snd))) .snd)) (.num 0)
def midC : Code := .comp (.pair .fst (.pair (.pair (.comp .fst .snd) (.pair (gotC up sis) (.comp (.comp .snd (.comp .fst .snd)) .snd)))
  (.comp (.comp .snd .snd) .snd))) (.pair (.comp (flagsC n up) (.comp .fst .fst)) .id)
def partC : Code := .comp (.comp .snd .fst) (.comp .fst .snd)
def frontC : Code := .pair (ap .low (.comp (.comp .fst .snd) (.comp .fst .snd)) (.comp .fst .fst))
  (.pair (.comp (if sis then test else .num 0) (.comp .fst .snd)) (.pair (.pair (.num 0) (.pair (.comp .snd .fst) partC)) (.comp .snd .snd)))
abbrev callC : Code := .comp .snd (.comp .snd .snd)
def ctrlC : Code := .comp (progC (cx up) 1 (prog n up sis P).tail)
  (.pair (.ite (.comp kindC callC) (.num 0) (((prog n up sis P).headD off).code (cx up) 0)) .id)
def restBy (below : Code) : Code := restC (spec n up P) 51 (deep (atC (base up ++ nth 6 ++ [true]))) below
def altBy (rest : Code) : Code := if up then altC (spec n up P) 51 rest (deep .fst) (deep (atC [true, false, true, true])) else rest
def laneC : Code := if sis then .comp (.keep 16) (deep (.comp strC callC)) else .num 0
def shaFin : Code := .comp (.comp (.comp (.comp (mainC (spec n up P) 51 (altBy n up P (restBy n up P (laneC sis))))
  (.pair (.comp (ctrlC n up sis P) .fst) .snd)) headed) (.pair (frontC sis test) (.comp (.keep 17) partC))) (midC n up sis)
def shaChain : Chain := ⟨shaStep up sis feed, shaFin n up sis P test, sis, true⟩

def flat (u : ℕ) : Tier := ⟨u, 0, 0, 0, 0, 0, 0⟩
def setTier : Tier := ⟨if sis then 31800 else 34100, 8716, 2, 0, if sis then 1088 else 3264, 0, 0⟩
def mids (k : ℕ) : List (ℕ × ℕ × Tier) :=
  ((marks n sis).zip (List.zipWith .add (adds n up sis) (more sis k))).tail.dropLast.map fun e => (e.1 / 8, cutBytes n, e.2)
def shaBill (ρ : Row) (up sis : Bool) (k q u u' v₀ v₁ : ℕ) : Bill where
  q := q + 1088 * blocks up + 7
  t₀ := u + 2176 * blocks up - 949
  t₁ := u' + 1
  t₂ := 1 + sis.toNat
  e₀ := 16 + 8 * sis.toNat
  e₁ := v₁ + 14
  e₂ := 0
  e₃ := 0
  base := ((adds ρ.n up sis).headD .zero).add (flat (v₀ + (if sis then 5730 else 6300)))
  more := mids ρ.n up sis k ++ (if up then [(832, 832, (setTier sis).add (flat (if sis then 0 else 8704)))] else []) ++ if sis then [(272, 951, flat 10880)] else []
end Rime.Counted.Kept
