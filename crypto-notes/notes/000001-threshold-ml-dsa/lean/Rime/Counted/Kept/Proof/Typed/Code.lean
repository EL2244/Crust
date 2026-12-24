import Rime.Counted.Proof.Answers.Typed
open Cost Rime.Counted.Answers
noncomputable section
namespace Rime.Counted.Kept.Typed
open Classical Cost.Val Rime.Counted Rime.Counted.Answers
open Rime.Counted.Strings (underCode)

def barrel (W : ℕ) : ℕ → Code
  | 0 => by' .low .snd W
  | k + 1 => .comp (barrel W k) (.pair .fst (.ite (by' .low (by' .shr .fst k) 1)
      (by' .low (by' .shr .snd (8 * 2 ^ k)) (W + 8 * 2 ^ k - 8)) (by' .low .snd (W + 8 * 2 ^ k - 8))))
abbrev pickC (W : ℕ) : Code := .ite (by' .shr .fst 8) (.num 0) (barrel W 8)
def spot (A : ℕ) : ℕ := if A % 2 ^ 208 = spell "rime/masked-65/session" then A / 2 ^ 1088 % 2 ^ 64 else A / 2 ^ 1168 % 2 ^ 64
abbrev spotC : Code := .ite (by' .eq (by' .low .id 208) (spell "rime/masked-65/session")) (by' .low (by' .shr .id 1088) 64) (by' .low (by' .shr .id 1168) 64)
abbrev openC : Code := .pair (by' .mul (.comp .fst .fst) 136) (.pair (.comp spotC (.comp .fst .snd)) (.pair (.comp .snd .fst) (.comp .snd .snd)))
abbrev spotZ : Code := .comp .fst .snd
abbrev blockZ : Code := .comp .fst (.comp .snd .snd)
abbrev carryZ : Code := .comp .snd (.comp .snd .snd)
abbrev windowC (W c : ℕ) (old : Code) : Code :=
  by' .low (ap .add (.comp old carryZ) (.comp (pickC W) (.pair (ap .sub (by' .add spotZ c) .fst) (by' .shl blockZ W)))) W
abbrev fieldsC : Code := .ite (.comp (underCode 5) (by' .low .id 736)) (.comp (underCode 4) (by' .low (by' .shr .id 736) 368)) (.num 0)
abbrev bitsZ : Code := by' .shl .fst 3
abbrev freshC (S e : ℕ) : Code :=
  ap .shr (ap .low (ap .add (.comp (.comp .snd (.comp .snd .snd)) carryZ) (by' .shl blockZ 22)) (ap .sub (.num e) bitsZ))
    (ap .sub (by' .add (ap .sub (.num S) bitsZ) 22) (by' .mod (by' .sub bitsZ S) 23))
abbrev failC (S e : ℕ) : Code := .ite (.comp fieldsC (freshC S e)) (.comp (.comp .fst (.comp .snd .snd)) carryZ) (.num 1)
def takeC (c S e : ℕ) : Code :=
  .comp (.pair (windowC 144 162 .fst) (.pair (windowC 64 c (.comp .fst .snd)) (.pair (failC S e) (by' .shr blockZ 1066)))) openC
abbrev lengthC : Code := .comp (ap .sub .id (by' .sub .id (2 ^ 64))) (ap .add (by' .mul (.comp .fst (.comp .fst .fst)) 136) (.comp .snd (.comp .fst .fst)))
abbrev headI : Code := .comp .fst .snd
abbrev markC (k : ℕ) : Code := .ite (by' .eq (.comp .fst .snd) k) .fst (by' .shl (by' .shr .fst 64) 64)
abbrev closeC (k : ℕ) : Code := .pair (markC k) (.ite (.comp .fst (.comp .snd .snd)) (.num 0) (.num 1))
abbrev partsC (k : ℕ) (take : Code) : Code := .pair (by' .low headI 1) (.pair (by' .low headI 2048) (.pair (by' .low (Answers.live headI lengthC) 65)
  (.pair (by' .low headI 208) (.comp (closeC k) (.comp take (.pair (.pair (.comp .fst (.comp .fst .fst)) (.comp .snd .fst)) .snd))))))
def rowT (x : Caps) : Rw := { rowOf x with wraps := 0 }

def endOf : ℕ → List Sl → ℕ | a, [] => a | a, .fix l _ :: r => endOf (a + 8 + l) r | _, .rest _ :: _ => 0
def gateOf (f : String × List Sl) : ℕ := if f.1 = "rime/masked-65/dkg/rho" ∨ f.1 = "rime/masked-65/challenges" then 0 else endOf 64 f.2
def lengths : List ℕ := (shapes ⟨0, 0, 0, 0, 0, 0, 0, 0⟩).map gateOf
def gated (g : ℕ) (e : Answers.X) : Answers.X := if g = 0 then e else and' (.st (8 + g)) e
def typedBy (P : Rw) (e : Answers.X) : Answers.X := .ite (ands [le' (.lit 64 7) (.st 2), .is (cutOf 1 26 38) 0 0 false, ors [headX "rime/keygen/description", headX "rime/keygen/sub",
  and' (not' (.shr (.st 2) 64 64)) (ors [e, viewX, ctX P, pubX P])]]) (.lit 1 1) (.lit 0 0)
def gatedX (P : Rw) : Answers.X := typedBy P (ors ((shapes P).map fun f => gated (gateOf f) (and' (headX f.1) (laidX P 64 f.2))))
def gateCx : Cx := ⟨fun i => if i < 8 then .comp (windCx.atom i) .snd else if i - 8 ∈ lengths then by' .eq .fst (i - 8) else .num 0, fun _ => .num 0⟩
abbrev shortC : Code := by' .low (ap .add (by' .mul (by' .low (.comp .fst (.comp .fst .fst)) 8) 136) (.comp .snd (.comp .fst .fst))) 11
end Rime.Counted.Kept.Typed
namespace Rime.Counted.Kept
open Rime.Counted Rime.Counted.Answers Rime.Counted.Kept.Typed
def feedT (x : Caps) : Code := takeC (170 + 64 * x.ρ.t) (8 * pubStart x) (8 * (pubStart x + pubImages x) + 22)
def testT (x : Caps) : Code := .comp ((gatedX (rowT x)).code gateCx 0) (.pair shortC (partsC (rowOf x).wraps (feedT x)))
end Rime.Counted.Kept
