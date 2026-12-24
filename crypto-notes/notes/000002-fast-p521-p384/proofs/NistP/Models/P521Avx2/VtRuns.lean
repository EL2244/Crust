import NistP.Models.P521Avx2.VtModel
import NistP.Models.Vartime.P521Avx2Tables
import NistP.Models.Vartime.P521Witnesses
/-!
# P-521 on four AVX2 lanes, variable time: runs that are decided

The theorems on these sums allow `Z = 0`.  Here the lists of steps are well formed, and they and the functions `coreMul2`,
`coreHalf` give `Z ≠ 0` and the right point on one input each (all by `native_decide`).  The functions for the stages are written for
these runs; they are not shown to meet the hypotheses of `mul2_rel` and `half_rel`.
-/
namespace NistP.Models.P521Avx2.Vt
open NistP.Link NistP.Models.Vartime.P521Avx2

def fetchRow (t : Nat) (a : List P521.F) : List P521.F :=
  let e := a.map fun u => if u.val < 1024 then fixed t u.val else let q := fixed t (-1 - u).val; (q.1, -q.2)
  e.map (·.1) ++ e.map (·.2)

/-- The stages that both sums have. -/
def common (id : Nat) (a : List P521.F) : List P521.F :=
  ((vtProgs.lookup id).map (·.eval a)).getD [a.tail.getD (a.headD 0).val 0]

def mul2Stage : Nat → List P521.F → List P521.F
  | 0, a => (digits (a.getD 0 0).val).map Nat.cast
  | 1, a => (tens (a.getD 0 0).val).map Nat.cast
  | 2, a => fetchRow 0 a
  | 3, a => [(turn ((a.getD 1 0).val == 1) 512 (a.getD 0 0).val : Int)]
  | 4, a => [(turn ((a.getD 1 0).val == 1) 0 (a.getD 0 0).val : Int)]
  | id, a => common id a

def halfStage : Nat → List P521.F → List P521.F
  | 0, a => (groups ((a.getD 0 0).val / 2 + 2 ^ 269) (a.getD 0 0).val).map Nat.cast
  | 1, a => (List.range 27).map fun j => (word ((a.getD 1 0).val == 1) (a.getD 0 0).val 27 j : Int)
  | 2, a => fetchRow 0 a
  | 3, a => fetchRow 1 a
  | 4, a => [(a.getD 0 0).val % 2, (a.getD 0 0).val / 2 % 2].map Nat.cast
  | id, a => common id a

def lengths (l : List Nat) (id : Nat) : Nat := (l ++ [0, 0, 0, 0, 1, 1, 67, 0, 55, 31]).getD id 0

theorem nets_ok : (netOk (lengths [106, 53, 8, 1, 1]) mul2Net.1 4 && netOk (lengths [55, 27, 8, 8, 2]) halfNet.1 10) = true := by
  native_decide

open NistP.Models.Vartime.Witnesses (multiple gives)

def gives' (k : ℤ) (r : List P521.F) : Bool := gives k (r.getD 0 0) (r.getD 1 0) (r.getD 2 0)

theorem mul2Net_decided : gives' (3 ^ 300 + (5 ^ 200 + 1) * 7 ^ 150) (evalNet mul2Stage mul2Net.1 mul2Net.2
    [3 ^ 300, 5 ^ 200 + 1, (multiple (7 ^ 150)).1, (multiple (7 ^ 150)).2]) = true := by native_decide

theorem halfNet_decided :
    gives' (7 ^ 90 * 7 ^ 150 - 11 ^ 70 * 13 ^ 120 - ((2 * 3 ^ 160 + 1) + (2 * 5 ^ 110 + 1) * 2 ^ 260))
      (evalNet halfStage halfNet.1 halfNet.2 [3 ^ 160, 5 ^ 110, 1, 7 ^ 90, 11 ^ 70, 2, (multiple (7 ^ 150)).1,
        (multiple (7 ^ 150)).2, (multiple (13 ^ 120)).1, (multiple (13 ^ 120)).2]) = true := by native_decide

def toList (r : P521.F × P521.F × P521.F) : List P521.F := [r.1, r.2.1, r.2.2]

theorem coreMul2_decided : gives' (3 ^ 300 + (5 ^ 200 + 1) * 7 ^ 150)
    (toList (coreMul2 (fixed 0) (3 ^ 300) (5 ^ 200 + 1) (multiple (7 ^ 150)))) = true := by native_decide

theorem coreHalf_decided : gives' (7 ^ 90 * 7 ^ 150 - 11 ^ 70 * 13 ^ 120 + 3 ^ 160 + 5 ^ 110 * 2 ^ 260)
    (toList (coreHalf (fixed 0) (fixed 1) ([7 ^ 90, 11 ^ 70, 3 ^ 160, 5 ^ 110].getD · 0) (· == 1)
      (multiple (7 ^ 150)) (multiple (13 ^ 120)))) = true := by native_decide

end NistP.Models.P521Avx2.Vt
