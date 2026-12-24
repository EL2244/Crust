import Rime.Counted.Proof.Answers.Erase
import Rime.Counted.Proof.Bytes.Test
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Rime.Counted.Answers
open Classical
open Rime
open Rime.Counted.Strings (nearIn pubHead)

structure Rw where (n t K low high tail wraps pub : ℕ)
inductive Ts | any | word (s : String) | set | party | try' | byte | zero
inductive Rs | entry | keys | any | wide
inductive Sl | fix (l : ℕ) (t : Ts) | rest (r : Rs)
def cutOf (i a m : ℕ) : X := .low (.shr (.st i) (8 * a) (8 * a)) (8 * m) (8 * m)
def le' (a b : X) : X := not' (.sub a b)
def maskX (k : ℕ) (v : X) : X := .low (.shv (.lit k 32) v) 1 1
def isN (e : X) (v : ℕ) : X := .is e v 19 false
def entryX (l : X) : X := let r := X.mod (.sub l (.lit 128 8)) (.lit 4416 13)
  ors [.is l 0 0 false, isN l 48, isN l 1600, ands [.sub (.lit 384 9) l, isN (.low l 6 6) 32, le' (.lit 96 7) l], ands [.sub (.lit 640 10) l, isN (.low l 7 7) 64],
    ands [.is (.low r 7 7) 0 0 false, le' r (.lit 512 10), le' (.lit 4544 13) l]]
variable (P : Rw)
def Ts.code (v : X) (l : ℕ) : Ts → X
  | any => .lit 1 1 | word s => .is v (spell s) (8 * l) false | set => maskX P.low v | party => and' v (le' v (.lit P.n 3))
  | try' => .sub (.lit P.K 8) v | byte => .sub (.lit 64 7) v | zero => .is v 0 0 false
def Ts.sem : Ts → ℕ → Prop
  | any, _ => True | word s, v => v = spell s | set, v => P.low / 2 ^ v % 2 ^ 1 = 1 | party, v => 1 ≤ v ∧ v ≤ P.n | try', v => v < P.K
  | byte, v => v < 64 | zero, v => v = 0
def Rs.code (l : X) : Rs → X | entry => entryX l | keys => .is (.low l 5 5) 0 0 false | any => .lit 1 1 | wide => le' (.lit 64 7) l
def Rs.sem (l : ℕ) : Rs → Prop | entry => entryLen l | keys => l % 2 ^ 5 = 0 | any => True | wide => 64 ≤ l
def laidX : ℕ → List Sl → X
  | a, [] => .is (.st 2) a 14 false
  | a, .fix l .any :: r => and' (.is (cutOf 1 a 8) l 14 false) (laidX (a + 8 + l) r)
  | a, .fix l t :: r => and' (.is (cutOf 1 a 8) l 14 false) (and' (t.code P (cutOf 1 (a + 8) l) l) (laidX (a + 8 + l) r))
  | a, .rest t :: _ => ands [.eq (cutOf 1 a 8) (.sub (.st 2) (.lit (a + 8) 8)), t.code (.sub (.st 2) (.lit (a + 8) 8)), le' (.lit (a + 8) 8) (.st 2)]
def slots (n : ℕ) : ℕ → List Sl → List Slot
  | _, [] => [] | a, .fix l t :: r => (l, t.sem P) :: slots n (a + 8 + l) r | a, .rest t :: _ => [(n - (a + 8), fun _ => t.sem (n - (a + 8)))]
abbrev fr (l : ℕ) : Sl := .fix l .any
abbrev wo (s : String) (l : ℕ) : Sl := .fix l (.word s)
def shapes : List (String × List Sl) := [
  ("rime/keygen/identity", [fr 32]), ("rime/keygen/run", [fr 32, fr 64, fr 32]),
  ("rime/keygen/draw", [fr 64, fr 64, wo "nonce" 5]), ("rime/keygen/draw", [fr 64, fr 64, wo "role" 4]),
  ("rime/keygen/draw", [fr 64, fr 64, wo "kem" 3]), ("rime/keygen/draw", [fr 64, fr 64, wo "sig" 3]),
  ("rime/keygen/draw", [fr 64, fr 64, wo "m" 1, fr 2, fr 1568]), ("rime/keygen/entry", [.rest .entry]),
  ("rime/keygen/round", [fr 64, fr 2, fr 2, fr 64]), ("rime/keygen/pair", [fr 32, fr 64, fr 2, fr 2, fr 1568]),
  ("rime/keygen/pad", [fr 64]), ("rime/keygen/tag", [fr 64, .rest .keys]),
  ("rime/keygen/give", [fr 64]), ("rime/keygen/group", [fr 64, fr 64, fr 64]),
  ("rime/keygen/mac", [fr 32, fr 64, fr 2, .rest .any]), ("rime/keygen/box", [fr 32, fr 64]),
  ("rime/keygen/certify", [fr 64, fr 2, .rest .wide]), ("rime/masked-65/id", [fr 64]),
  ("rime/masked-65/piece", [fr 64, .fix 2 .set, .fix 1 .byte]), ("rime/masked-65/piece/key", [fr 32, fr 64, .fix 2 .set]),
  ("rime/masked-65/dkg/draw", [fr 64, wo "coin" 4, .fix 2 .zero]), ("rime/masked-65/dkg/draw", [fr 64, wo "root" 4, .fix 2 .zero]),
  ("rime/masked-65/dkg/draw", [fr 64, wo "seed" 4, .fix 2 .set]), ("rime/masked-65/dkg/draw", [fr 64, wo "opening" 7, fr 64]),
  ("rime/masked-65/root/key", [fr 32]), ("rime/masked-65/dkg/coin", [fr 64, .fix 2 .party, fr 32]),
  ("rime/masked-65/dkg/deal", [fr 64, .fix 2 .party, .fix 2 .party, .rest .keys]),
  ("rime/masked-65/dkg/rho", [fr 64, fr (32 * P.n)]), ("rime/masked-65/dkg/pairkey", [fr 64]),
  ("rime/masked-65/dkg/image", [fr 64, .fix 2 .party, fr 48]), ("rime/masked-65/handle", [fr 48]),
  ("rime/masked-65/token", [fr 64, .fix 2 .party, fr 64, fr 32]), ("rime/masked-65/nonce", [fr 64, .fix 2 .try']),
  ("rime/masked-65/coin", [fr 64, fr 64, .fix 2 .try']), ("rime/masked-65/mask", [fr 64, .fix 2 .try']), ("rime/masked-65/commit", [fr 64, .fix 2 .party, fr 48]),
  ("rime/masked-65/challenges", [fr 64, fr (48 * P.K)])]
def headX (s : String) : X := .is (.st 3) (spell s) 208 false
def viewX : X := let m := cutOf 1 146 8
  ands [headX "rime/keygen/view", isN (cutOf 1 64 8) 64, isN (cutOf 1 136 8) 2, .is (.low m 6 6) 0 0 false, le' (.add (.lit 162 8) m) (.st 2),
    .eq (cutOf 4 10 8) (.sub (.st 2) (.add (.lit 162 8) m))]
def ctX : X := ands [headX "rime/masked-65/session", isN (cutOf 1 64 8) 64, .eq (cutOf 1 136 8) (.sub (.st 2) (.lit (144 + P.tail) 19)), le' (.lit (144 + P.tail) 19) (.st 2),
  isN (cutOf 4 0 8) 2, maskX P.high (cutOf 4 8 2), isN (cutOf 4 10 8) (64 * P.t), isN (.low (.shr (.st 4) (8 * (18 + 64 * P.t)) 1168) 64 64) P.wraps]
def pubX : X := ands [headX "rime/keygen/public", isN (.st 2) P.pub, .eq (cutOf 1 64 8) (.sub (.st 2) (.lit 72 7)), .st 5]
def typedX : X := .ite (ands [le' (.lit 64 7) (.st 2), .is (cutOf 1 26 38) 0 0 false, ors [headX "rime/keygen/description", headX "rime/keygen/sub",
  and' (not' (.shr (.st 2) 64 64)) (ors [ors ((shapes P).map fun f => and' (headX f.1) (laidX P 64 f.2)), viewX, ctX P, pubX P])]]) (.lit 1 1) (.lit 0 0)
def rowOf (x : Caps) : Rw := ⟨x.ρ.n, x.ρ.t, x.ρ.K, setMask x.ρ.n (x.ρ.t - 1), setMask x.ρ.n x.ρ.t, ctTail x, 192 * bits 1 * x.ρ.K, pubStart x + pubImages x⟩
def winds : Wd where
  aw | 0 => (1, 0) | 1 => (2048, 0) | 2 => (65, 0) | 3 => (208, 0) | 4 => (3200, 0) | 5 => (1, 1) | _ => 0
  ak := 13
  tw _ := 0
  tk _ := 1

variable {P} {av σ : ℕ → ℕ} {tv : ℕ → ℕ → ℕ} {a b e : X} {x : Caps}
theorem val_cut (i a m) : (cutOf i a m).val σ av tv = slice (av i) a m := rfl
theorem yes_sub : Yes av tv σ (.sub a b) ↔ b.val σ av tv < a.val σ av tv := by unfold Yes; simp only [X.val]; omega
theorem yes_le : Yes av tv σ (le' a b) ↔ a.val σ av tv ≤ b.val σ av tv := by rw [le', yes_not, yes_sub, not_lt]
theorem yes_mask {k} : Yes av tv σ (maskX k e) ↔ k / 2 ^ e.val σ av tv % 2 ^ 1 = 1 := by unfold Yes maskX; simp only [X.val]; omega
theorem yes_isN {v} : Yes av tv σ (isN e v) ↔ e.val σ av tv = v := yes_is
theorem yes_entry : Yes av tv σ (entryX e) ↔ entryLen (e.val σ av tv) := by
  simp only [entryX, ors, ands, yes_or, yes_and, yes_is, yes_isN, yes_sub, yes_le, yes_zero, or_false, X.val, entryLen]
theorem Ts.yes {l} (t : Ts) : Yes av tv σ (t.code P e l) ↔ t.sem P (e.val σ av tv) := by
  cases t <;> simp only [Ts.code, Ts.sem, yes_one, yes_is, yes_mask, yes_and, yes_le, yes_sub, X.val]
  exact and_congr_left' Nat.one_le_iff_ne_zero.symm
theorem Rs.yes (t : Rs) : Yes av tv σ (t.code e) ↔ t.sem (e.val σ av tv) := by
  cases t <;> simp only [Rs.code, Rs.sem, yes_one, yes_is, yes_entry, yes_le, X.val]
theorem yes_laid : ∀ (l : List Sl) a, Yes av tv σ (laidX P a l) ↔ laidOut (av 1) (av 2) a (slots P (av 2) a l)
  | [], a => yes_is
  | .rest t :: _, a => by
    simp only [laidX, ands, yes_and, yes_eq, yes_le, Rs.yes, val_cut, X.val, slots, laidOut]
    exact and_congr_right' (and_congr_right' (by omega))
  | .fix l t :: r, a => by
    have := yes_laid r (a + 8 + l)
    cases t <;> simp only [laidX, yes_and, yes_is, Ts.yes, val_cut, slots, laidOut, this, Ts.sem, true_and]
theorem forms_eq (n : ℕ) : forms x n = (shapes (rowOf x)).map fun f => (f.1, slots (rowOf x) n 64 f.2) := rfl
theorem regroup {a b p q l f v c h n e u : Prop} : (a ∧ b ∧ (p ∨ q ∨ l ∧ (f ∨ v ∨ c ∨ h ∧ n ∧ e ∧ u))) ↔
    (a ∧ b ∧ (p ∨ q ∨ l ∧ (f ∨ v ∨ c))) ∨ (n ∧ a ∧ b ∧ l ∧ h ∧ e) ∧ u := by tauto
theorem yes_typed : (typedX (rowOf x)).val σ av tv = if nearIn x (av 1) (av 2) (av 3) (slice (av 4) 10 8) (av 4) ∨
    pubHead x (av 1) (av 2) (av 3) ∧ av 5 ≠ 0 then 1 else 0 := by
  have h (s) : Yes av tv σ (headX s) ↔ av 3 = spell s := yes_is
  have f : Yes av tv σ (ors ((shapes (rowOf x)).map fun f => and' (headX f.1) (laidX (rowOf x) 64 f.2))) ↔
      ∃ f ∈ forms x (av 2), av 3 = spell f.1 ∧ laidOut (av 1) (av 2) 64 f.2 := by
    simp only [yes_ors, forms_eq, List.mem_map, exists_exists_and_eq_and, yes_and, h, yes_laid]
  have s : Yes av tv σ (.shr (.st 2) 64 64) ↔ ¬ av 2 < 2 ^ 64 := by unfold Yes; simp only [X.val]; omega
  have c : Yes av tv σ (ctX (rowOf x)) ↔ av 3 = spell "rime/masked-65/session" ∧ slice (av 1) 64 8 = 64 ∧ slice (av 1) 136 8 = av 2 - (144 + ctTail x) ∧ 144 + ctTail x ≤ av 2 ∧
      laidOut (av 4) (ctTail x) 0 [aSet x x.ρ.t, free (64 * x.ρ.t), free (192 * bits 1 * x.ρ.K)] := by
    have : ctTail x = 0 + 8 + 2 + 8 + 64 * x.ρ.t + 8 + 192 * bits 1 * x.ρ.K := by unfold ctTail; omega
    simp only [ctX, ands, yes_and, h, yes_isN, yes_eq, yes_le, yes_mask, val_cut, X.val, rowOf, laidOut, aSet, free, true_and, ← this, and_true]
    rfl
  rw [typedX, val_ite]
  refine if_congr ?_ rfl rfl
  simp only [ands, yes_and, yes_le, yes_is, val_cut, X.val]
  rw [ors, ors, ors, ors, ors, ors, ors, ors, ors]
  simp only [yes_or, yes_and, yes_not, s, f, c, h, yes_zero, or_false, not_not, viewX, pubX, ands, yes_isN, yes_is, yes_le, yes_eq, val_cut, X.val, yes_st,
    nearIn, pubHead]
  exact regroup
end Rime.Counted.Answers
