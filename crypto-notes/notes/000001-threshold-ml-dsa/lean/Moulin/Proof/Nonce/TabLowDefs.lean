import Moulin.Proof.Nonce.TabDefs

namespace Moulin.Proof.Nonce.Htab
open Moulin.Proof.Renyi.Tab (packT mapD chk F2 D2 nrmz mulP small smallF)

def twoPt (r i : ℕ) : ℕ := 2 * r ^ (2 * i)

def one0 (i : ℕ) : ℕ := if i = 0 then 1 else 0

def rowQ (W d J : ℕ) : List ℕ → ℕ
  | [] => packT W (nrmz J one0) d 0
  | r :: rs => mulP W d J (packT W (nrmz J (twoPt r)) d 0) (rowQ W d J rs)

def rowOK (W d hb J : ℕ) : List ℕ → Bool
  | [] => smallF d hb (nrmz J one0)
  | r :: rs => rowOK W d hb J rs && smallF d hb (nrmz J (twoPt r)) &&
      small W d hb (rowQ W d J (r :: rs)) (rowQ W d J (r :: rs))

def gE4 (l : ℕ) : ℕ := if l % 2 = 0 then D2 l * V4t ^ l else 0
def gO4 (l : ℕ) : ℕ := if l % 2 = 0 then 0 else D2 l * V4t ^ l

def lowOK (J : ℕ) (ub : List (ℕ × ℕ)) (j x y : ℕ) : Bool :=
  if 2 ≤ j ∧ j ≤ J then
    Nat.ble (160 ^ (2 * j) * ((x - y) + (y - x)) ^ 2 * 2 ^ (ub.getD j (0, 0)).2)
      ((ub.getD j (0, 0)).1 * 161 ^ (2 * j) * 2 ^ 42 * V4t ^ (2 * j) * F2 j * (F2 J / F2 j) ^ 2)
  else true

def mixQ (W d J : ℕ) : ℕ := ((List.range 8).map fun c => wts.getD c 0 * rowQ W d J (rowsAbs.getD c [])).sum

def lowFin (W d hb J : ℕ) (ub : List (ℕ × ℕ)) (m : ℕ) : Bool :=
  smallF d hb (nrmz J gE4) && smallF d hb (nrmz J gO4) && small W d hb m m &&
    chk W (lowOK J ub) d 0 (mulP W d J m (packT W (nrmz J gE4) d 0)) (mulP W d J m (packT W (nrmz J gO4) d 0))

def lowChk (W d hb J : ℕ) (ub : List (ℕ × ℕ)) : Bool :=
  ((List.range 8).all fun c => rowOK W d hb J (rowsAbs.getD c [])) && lowFin W d hb J ub (mixQ W d J)

end Moulin.Proof.Nonce.Htab
