import Moulin.Proof.Renyi.HTabMDefs

namespace MoulinTracked.Proof.Lines18.Zero

open Moulin.Proof.Renyi.H.Htab

set_option maxRecDepth 100000

def runsN : Nat → List (Nat × Nat)
  | 0 => [(8, 80), (12, 2), (11, 8), (12, 1), (7, 2)]
  | 1 => [(8, 11), (6, 5), (4, 4), (0, 1), (9, 70), (0, 2)]
  | _ => [(8, 60), (7, 2), (4, 3), (10, 26), (4, 2)]
def runN : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (w, n) :: r, x => if x < n then w else runN r (x - n)
def wt (t j : Nat) : Nat := runN (runsN t) j
def half (t : Nat) : Nat := [400, 393, 398].getD t 0
def gen (t : Nat) : Nat := (1 + 2 ^ (96 * 22)) * ((List.range 93).map fun j => 1 + 2 ^ (96 * wt t j)).prod
def cnts (t : Nat) : List Nat := (List.range (2 * half t + 1)).map fun j => (gen t >>> (96 * j)) % 2 ^ 96
def c1 (i : Nat) : Nat := [1, 4, 6, 4, 1].getD i 0
def rr (i : Nat) : Nat := [18448836500482271032, 18449075465552472881, 18449327351004267260, 18449592157366773870, 18449869885196259738].getD i 0
def qq (i : Nat) : Nat := [18450929164600387647, 18451407152048363987, 18451910990060470715, 18452440680753657149, 18452996226353537984].getD i 0
def s0 : Nat := 18445672119837966764
def qg : Nat := 18444600228258410153
def cnum : Nat := 12128122386397472548758505675590593347
def AL (t i : Nat) : List Nat := List.zipWith (· * ·) (cnts t) (Glist 64 (qq i) (rr i) (half t))
def pk (t i : Nat) (l : List Nat) : Nat :=
  c1 i * (packR (400 * (18 + i)) 10 l <<< (400 * (8800 - (18 + i) * half t)))
def XA (t : Nat) : Nat := ((List.range 5).map fun i => pk t i (AL t i)).sum
def XB (t : Nat) : Nat := ((List.range 5).map fun i => pk t i (AL t i).reverse).sum
def SA (t : Nat) : Nat := ((List.range 5).map fun i => c1 i * (AL t i).sum).sum
def gL : List Nat := Glist 64 qg s0 760
def mid (t : Nat) : Nat := ((XA t * packR 400 11 gL * XB t) >>> (400 * (2 * 8800 + 760))) % 2 ^ 400
def chk (t m : Nat) : Bool :=
  Nat.blt (SA t ^ 2 * gL.sum) (2 ^ 400) &&
    Nat.ble (cnum * (mid t + gL.headD 0 * SA t ^ 2) * 2 ^ 40) ((2 ^ 40 + m) * 2 ^ (120 + 196 + 192))

theorem chk0 : chk 0 1300 = true := by decide +kernel
theorem chk1 : chk 1 1300 = true := by decide +kernel
theorem chk2 : chk 2 1300 = true := by decide +kernel

end MoulinTracked.Proof.Lines18.Zero
