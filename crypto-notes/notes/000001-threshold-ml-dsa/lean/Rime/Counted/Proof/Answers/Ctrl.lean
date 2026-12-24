import Rime.Counted.Proof.Answers.Erase
import Rime.Counted.Proof.Answers.Main
import Rime.Counted.Proof.Library.Programs.AlgTab
import Rime.Proof.Encoding.OneBase
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Answers
open Common (Bytes)
open Rime.Encoding (frame le16 le64)

structure Pars where (h ld set : ℕ) (cor en : ℕ → Bool) (len slot led : ℕ → ℕ) (cm : ℕ)
def fld (a m : ℕ) : X := .low (.shr (.var 0) (8 * a) (8 * a)) (8 * m) (8 * m)
def top (e : X) (k : ℕ) : X := .add e (.lit (2 ^ k) (k + 1))
def pk (a m : ℕ) : X := top (fld a m) (8 * m)
def past (a : ℕ) : X := .shr (.var 0) (8 * a) (8 * a)
def len (k : ℕ) : X := .is (past k) 1 1 true
def cst (a m : ℕ) (y : Bytes) : X := .is (fld a m) (body y) (8 * m) false
def headOf (s : String) (l : ℕ) : Bytes := Encoding.padded s ++ le64 l
def partyIs (j : ℕ) : X := cst 144 2 (le16 (j + 1))
def mid (j k : ℕ) : Bytes := le64 2 ++ le16 (j + 1) ++ le64 k
def off : Line := .set (.lit 0 0)
def when (b : Bool) (e : X) : Line := if b then .set e else off
def picks (l : List (X × X)) (d : X) : X := l.foldr (fun p r => .ite p.1 p.2 r) d
def cat (k : ℕ) (l : List X) (d : X) : X := l.foldr (fun e r => .add (.shl r k k) e) d
variable (n : ℕ) (up sis : Bool) (P : Pars)
def most : ℕ := match n with | 2 => 1 | 3 => 2 | 4 => 3 | _ => 6
def cutAt : ℕ := 8 * max (144 + 32 * n) (164 + 32 * most n) + 1
def coinAt (j : ℕ) : X := fld (144 + 32 * j) 32
def digLine (j : ℕ) : Line := .dig (up && P.cor j) (.var 2) (.add (.var 3) (.shl (.add (.lit (body (mid j 32)) 144) (.shl (coinAt j) 144 144)) 1088 1088))
def agrees (j : ℕ) : X := .ite (flag (P.cor j)) (.eq (.var (4 + j)) (.low (.st (14 + j)) 512 512))
  (.ite (flag (j = P.h)) (.lit 1 1) (.eq (coinAt j) (.low (.st (9 + j)) 256 256)))
def dealLine (j : ℕ) : Line := .set (ands [.var 12, flag (P.en j), .is (.shr (.var 0) (8 * (164 + 32 * P.len j)) 1568) 1 1 true,
  cst 154 10 (le16 (j + 1) ++ le64 (32 * P.len j))])
def padLine (j : ℕ) : Line := when (up && j < n) (and' (.var 24) (partyIs j))
def prog : List Line := [
  .set (.ite (.shr (.st 1) (cutAt n) (cutAt n)) (.lit 0 0) (.low (.st 1) (cutAt n) (cutAt n))),
  .set (ands [len (144 + 32 * n), cst 0 72 (headOf "rime/masked-65/dkg/rho" 64), cst 136 8 (le64 (32 * n)),
    .eq (top (.low (.shr (.var 0) (8 * (144 + 32 * P.h)) 1152) 256 256) 256) (.st 7)]),
  when up (and' (.var 1) (.eq (fld 72 64) (.low (.st 8) 512 512))),
  when up (.add (.lit (body (headOf "rime/masked-65/dkg/coin" 64)) 576) (.shl (.low (.st 5) 512 512) 576 576)),
  digLine up P 0, digLine up P 1, digLine up P 2, digLine up P 3, digLine up P 4,
  when up (and' (.var 2) (ands ((List.range n).map (agrees P)))),
  .set (ands [len 186, cst 0 72 (headOf "rime/masked-65/dkg/coin" 64), cst 136 18 (mid P.h 32), .eq (past 154) (.st 7)]),
  .set (ands [len 186, cst 0 72 (headOf "rime/masked-65/piece/key" 32), cst 104 8 (le64 64), cst 176 10 (le64 2 ++ le16 P.set)]),
  .set (ands [past 196, cst 0 72 (headOf "rime/masked-65/dkg/deal" 64), cst 136 18 (mid P.ld 2)]),
  dealLine P 0, dealLine P 1, dealLine P 2, dealLine P 3, dealLine P 4,
  .set (.ite (.var 11) (fld 72 32) (picks ((List.range n).map fun j => (.var (13 + j), .low (.shr (.var 0) (8 * (164 + 32 * P.slot j)) 1312) 256 256)) (.lit 0 0))),
  .set (ors ((List.range n).map fun j => .var (13 + j))),
  .set (.ite (or' (.var 11) (.var 19)) (.look 0 256 (.var 18)) (.lit 0 0)),
  .set (and' (.var 19) (not' (not' (.var 20)))),
  .set (and' (.var 11) (not' (not' (.var 20)))),
  .set (ands [len 202, cst 136 8 (le64 2), cst 146 8 (le64 48)]),
  .set (and' (.var 23) (cst 0 72 (headOf "rime/masked-65/dkg/image" 64))),
  when up (ands [.var 23, cst 0 72 (headOf "rime/masked-65/commit" 64), ors ((List.range n).map partyIs)]),
  padLine n up 0, padLine n up 1, padLine n up 2, padLine n up 3, padLine n up 4,
  .set (ands [.var 24, partyIs P.ld, .st 19, .eq (past 154) (.st 21)]),
  .set (and' (.var 31) (.eq (fld 72 64) (.low (.st 20) 512 512))),
  when up (and' (ors ((List.range n).map fun j => .var (26 + j))) (not' (.var 31))),
  when up (.ite (.is (.shr (.st 1) 6656 6656) 1 1 true) (.look 1 6656 (.st 1)) (.lit 0 0)),
  .set (.low (.var 34) 1 1),
  when sis (and' (not' (.st 2)) (not' (.var 35))),
  .set (or' (.var 35) (.var 36)),
  .set (or' (.var 9) (.var 35)),
  when up (.ite (.var 9) (.add (.low (.st 3) 256 256) (.shl (.low (.st 4) 512 512) 256 256)) (.low (.shr (.var 34) 1 1) 2048 2048)),
  .set (or' (.var 33) (.var 25)),
  .set (ors [.var 1, .var 10, .var 21, .var 22, .var 31, .var 40]),
  when up (and' (.var 25) (.eq (pk 72 64) (.st 22))),
  .set (.st 0),
  .set (picks [(.var 10, .lit 2 2), (.var 2, .lit 6 3), (.var 1, .lit 3 2), (.var 21, .lit 4 3), (.var 22, .lit 5 3), (.var 31, .lit 8 4),
    (.var 33, .lit 7 3)] (.lit 9 4)),
  .set (picks [(.var 2, .lit (2 ^ 512) 513), (.var 22, pk 112 64)] (pk 72 64)),
  .set (picks [(.var 21, .add (.shl (.sub (.var 20) (.lit 1 1)) 3 3) (.sub (fld 154 2) (.lit 1 1))), (.var 22, .sub (.var 20) (.lit 1 1)),
    (or' (.var 31) (.var 40), .sub (fld 144 2) (.lit 1 1))] (.lit 0 0)),
  .set (picks [(.var 2, .add (cat 256 ((List.range n).map fun j => .ite (flag (P.cor j || j = P.h)) (.lit 0 0) (coinAt j)) (.lit 0 0))
      (.shl (top (cat 512 ((List.range n).map fun j => .var (4 + j)) (.lit 0 0)) (512 * n)) (256 * n) (256 * n))),
    (.var 1, .sub (past 144) (.shl (.low (.st 7) 256 256) (256 * P.h) (256 * (n - 1)))),
    (.var 21, .sub (past 164) (picks ((List.range n).map fun j => (.var (13 + j), .shl (.var 18) (256 * P.slot j) (256 * (most n - 1)))) (.lit 0 0))),
    (.var 40, top (.var 43) 512)] (.lit 1 1)),
  when up (.sub (fld 144 2) (.lit 1 1)),
  when up (.low (past 154) 385 385),
  .set (or' (.var 10) (.var 21))]
def padBits (j : ℕ) : ℕ := 512 + 35328 * P.led j
def spec : Ms := ⟨38, 39, 32, 36, 41, 40, 42, 43, 44, 45, 46, 47, 48, 49, [(37, 2048), (25, P.cm), (1, 768), (50, 512), (22, 256)] ++
  if up then (List.range n).map fun j => (26 + j, padBits P j) else [(31, padBits P P.ld)]⟩
def parts (w : ℕ) : Wd where
  aw | 0 => (512, 0) | 1 => (w, 0) | 2 => (1, 1) | 19 => (1, 1) | 21 => (385, 385)
     | i => if i = 3 ∨ i = 7 ∨ 9 ≤ i ∧ i < 14 then (257, 257) else (513, 513)
  ak := 48
  tw | 0 => 257 | 1 => 2050 | _ => 0
  tk | 0 => 40 | 1 => 2150 | _ => 1
def keyBitsOf : ℕ → ℕ | 0 => 256 | 1 => 6656 | _ => 0
structure Pars.Ok (P : Pars) (n : ℕ) : Prop where
  (row : 2 ≤ n ∧ n ≤ 5) (h : P.h < n) (len : ∀ j, 1 ≤ P.len j ∧ P.len j ≤ most n ∧ P.slot j < most n)
def Pars.zero : Pars := ⟨0, 0, 0, fun _ => false, fun _ => false, fun _ => 0, fun _ => 0, fun _ => 0, 0⟩
theorem prog_length : (prog n up sis P).length = 51 := rfl
end Rime.Counted.Answers
