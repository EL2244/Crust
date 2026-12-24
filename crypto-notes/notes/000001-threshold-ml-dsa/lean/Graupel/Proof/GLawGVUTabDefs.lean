import Graupel.Proof.Rejection.NumTabDefs

namespace Mldsa.LawG.VU
open Mldsa.LawG.Tab (low packT mapD chk F2 D2 F1 H nq nrmz mulP small smallF mT mG)

def V : ℕ := 12531020
def rowsA : List (ℕ × ℕ) := [(36, 14), (28, 7), (26, 4), (27, 7), (38, 10), (17, 16), (35, 22), (26, 24),
  (26, 26), (21, 31), (19, 27), (17, 32), (19, 32), (17, 40), (16, 137)]
def rowsB : List (ℕ × ℕ) := [(40, 27), (36, 21), (32, 25), (32, 41), (28, 49), (28, 68), (24, 77), (24, 63),
  (20, 75), (20, 99), (20, 112), (16, 134), (16, 137), (16, 202), (16, 140)]
def groupsA : List (List (ℕ × ℕ)) := [[(28, 7), (27, 7), (21, 31), (19, 27), (16, 137)],
  [(36, 7), (38, 5), (35, 11), (26, 13)],
  [(26, 1)],
  [(26, 3), (17, 5)],
  [(17, 1)],
  [(17, 1), (19, 1)]]
def groupsB : List (List (ℕ × ℕ)) := [[(40, 27), (36, 21), (32, 25), (32, 41), (28, 49), (24, 77), (24, 63), (20, 75), (20, 99), (16, 137)],
  [(16, 67), (16, 101)],
  [(28, 17), (16, 35)],
  [],
  [(20, 7)]]

def gE (l : ℕ) : ℕ := if l % 2 = 0 then D2 l * V ^ l else 0
def gO (l : ℕ) : ℕ := if l % 2 = 0 then 0 else D2 l * V ^ l

def hermOK (J : ℕ) (ub : List (ℕ × ℕ)) (j x y : ℕ) : Bool :=
  if 2 ≤ j ∧ j ≤ J then
    Nat.ble (96 ^ (2 * j) * ((x - y) + (y - x)) ^ 2 * 2 ^ (ub.getD j (0, 0)).2)
      ((ub.getD j (0, 0)).1 * 97 ^ (2 * j) * 769 ^ 8 * V ^ (2 * j) * F2 j * nq J j ^ 2)
  else true
/-- The test of hermOK, with both sides divided by 64 ^ j / 2048. -/
def hermCut (J : ℕ) (ub : List (ℕ × ℕ)) (j x y : ℕ) : Bool :=
  if 2 ≤ j ∧ j ≤ J then
    Nat.ble (9 ^ j * ((x - y) + (y - x)) ^ 2 * 2 ^ (4 * j + 11 + (ub.getD j (0, 0)).2))
      ((ub.getD j (0, 0)).1 * 97 ^ (2 * j) * 769 ^ 8 * 3132755 ^ (2 * j) * H j * nq J j ^ 2)
  else true

def hermChk (W d hb J : ℕ) (ub : List (ℕ × ℕ)) : Bool :=
  let a := packT W (nrmz J (mG 33 groupsA)) d 0
  let b := packT W (nrmz J (mG 33 groupsB)) d 0
  let e := packT W (nrmz J gE) d 0
  let o := packT W (nrmz J gO) d 0
  let c := mulP W d J a b
  let c2 := mulP W d J c c
  let m := mapD W (fun i x => x * 769 ^ i) d 0 c2
  smallF d hb (nrmz J (mG 33 groupsA)) && smallF d hb (nrmz J (mG 33 groupsB)) &&
  smallF d hb (nrmz J gE) && smallF d hb (nrmz J gO) &&
  small W d hb c c &&
  chk W (fun i x _ => Nat.ble ((x * 769 ^ i) >>> hb) 0) d 0 c2 c2 &&
  chk W (hermCut J ub) d 0 (mulP W d J m e) (mulP W d J m o)

def expOK (J n : ℕ) (ub : List (ℕ × ℕ)) (j x : ℕ) : Bool :=
  if j ≤ J then
    Nat.ble (x * 769 ^ j * 2 ^ (ub.getD j (0, 0)).2)
      ((ub.getD j (0, 0)).1 * 769 ^ n * (2 * V) ^ j * F1 j * nq J j)
  else true

def expChk (W d hb J : ℕ) (u4 : List (ℕ × ℕ)) : Bool :=
  let a := packT W (nrmz J (mT 33 rowsA)) d 0
  let b := packT W (nrmz J (mT 33 rowsB)) d 0
  let c := mulP W d J a b
  smallF d hb (nrmz J (mT 33 rowsA)) && smallF d hb (nrmz J (mT 33 rowsB)) &&
  small W d hb c c &&
  chk W (fun j x _ => expOK J 4 u4 j x) d 0 (mulP W d J c c) (mulP W d J c c)

end Mldsa.LawG.VU
