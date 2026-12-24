import Moulin.Proof.Renyi.HTabMDefs

namespace MoulinTracked.Proof.Lines35.Zero

open Moulin.Proof.Renyi.H.Htab

set_option maxRecDepth 100000

def runsN : Nat → List (Nat × Nat)
  | 0 => [(7, 6), (8, 68), (9, 12), (11, 3)]
  | 1 => [(11, 1), (10, 8), (8, 76), (7, 4)]
  | _ => [(11, 1), (10, 8), (8, 76), (7, 4)]
def runN : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (w, n) :: r, x => if x < n then w else runN r (x - n)
def wt (t j : Nat) : Nat := runN (runsN t) j
def half (t : Nat) : Nat := [374, 374, 374].getD t 0
def gen (t : Nat) : Nat := (1 + 2 ^ (96 * 21)) * ((List.range 89).map fun j => 1 + 2 ^ (96 * wt t j)).prod
def cnts (t : Nat) : List Nat := (List.range (2 * half t + 1)).map fun j => (gen t >>> (96 * j)) % 2 ^ 96
def c1 (i : Nat) : Nat := [1, 4, 6, 4, 1].getD i 0
def rr (i : Nat) : Nat := [18449017715164953816, 18449277377233014305, 18449551079044832285, 18449838821225150828, 18450140604430767767].getD i 0
def qq (i : Nat) : Nat := [18451291636856556349, 18451811028656719787, 18452358511516680839, 18452934087936015452, 18453537760542616220].getD i 0
def s0 : Nat := 18446568650056881917
def qg : Nat := 18446393228072444714
def cnum : Nat := 4747242842088985260370739501001230629
def AL (t i : Nat) : List Nat := List.zipWith (· * ·) (cnts t) (Glist 64 (qq i) (rr i) (half t))
def pk (t i : Nat) (l : List Nat) : Nat :=
  c1 i * (packR (400 * (18 + i)) 10 l <<< (400 * (8228 - (18 + i) * half t)))
def XA (t : Nat) : Nat := ((List.range 5).map fun i => pk t i (AL t i)).sum
def XB (t : Nat) : Nat := ((List.range 5).map fun i => pk t i (AL t i).reverse).sum
def SA (t : Nat) : Nat := ((List.range 5).map fun i => c1 i * (AL t i).sum).sum
def gL : List Nat := Glist 64 qg s0 1880
def mid (t : Nat) : Nat := ((XA t * packR 400 12 gL * XB t) >>> (400 * (2 * 8228 + 1880))) % 2 ^ 400
def chk (t m : Nat) : Bool :=
  Nat.blt (SA t ^ 2 * gL.sum) (2 ^ 400) &&
    Nat.ble (cnum * (mid t + gL.headD 0 * SA t ^ 2) * 2 ^ 40) ((2 ^ 40 + m) * 2 ^ (120 + 188 + 192))

theorem chk0 : chk 0 980 = true := by decide +kernel
theorem chk1 : chk 1 980 = true := by decide +kernel
theorem chk2 : chk 2 980 = true := by decide +kernel

end MoulinTracked.Proof.Lines35.Zero
