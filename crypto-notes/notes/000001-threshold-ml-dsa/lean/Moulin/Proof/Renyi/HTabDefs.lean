import Moulin.Proof.Renyi.NumTabDefs

namespace Moulin.Proof.Renyi.H.Htab
open Moulin.Proof.Renyi.Tab (low packT mapD chk F2 D2 nrmz mulP small smallF)

def rows : List (List ℤ) := [[(-639), (-730), 166, 93, 579, (-476), (-371), (-731), (-1011), (-148), (-64), (-272), 304, 148],
  [124, (-499), (-573), 258, 343, 678, (-905), (-678), (-474), (-1811), (-503), 450, (-257), (-679)],
  [(-344), 230, 1057, 2000, 1124, (-344), 320, 680, (-461), 648, (-305), (-180), (-347), (-165)],
  [997, 687, 848, 687, 998, 686, (-369), 848, 996, 558, (-848), 475, (-765), 995]]

def V : ℕ := 11184513

def gEH (l : ℕ) : ℕ := if l % 2 = 0 then D2 l * V ^ l else 0
def gOH (l : ℕ) : ℕ := if l % 2 = 0 then 0 else D2 l * V ^ l

def pwF : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, x, n => if n = 0 then 1 else
      let h := pwF f x (n / 2)
      if n % 2 = 1 then h * h * x else h * h

end Moulin.Proof.Renyi.H.Htab
