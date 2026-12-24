import NistP.Protocol.BatchDecidesDefs

/-!
# A batch without exceptional additions (definitions)

What the rounds of `batch_add` add to the columns, as points of the group, and the condition that no sum of some points of
one table with signs vanishes, and no round and no step of Horner's rule adds equal or opposite points. Under it the model
decides (`batchRun_of_ordinary`). On a true batch it fails only at one of a counted list of relations
(`ordinary_relations`); no list is given for false batches.
-/
namespace NistP.Vartime
open Finset Api
variable (C : Curve)

/-- What round `g` of a call adds to column `i`: round 0 the points `R_j` with the signs of their weights, round `g + 1` the
keys of list `g` with the signs of their factors. -/
noncomputable def roundPoint (count : ℕ) (e A z R : Bytes) : (g i : ℕ) → C.Point
  | 0, i =>
    let q := groupSize C.toParams
    if i < min count q * 130 then
      ∑ m ∈ range (tableCount q count (dealtKeys C.toParams count e A) (i / 130)),
        sgn (!plusSign 130 (beNat (lane 16 (i / 130 + q * m) z)) (i % 130)) •
          pointC C (lane (C.bytes + 1) (i / 130 + q * m) R)
    else 0
  | g + 1, i =>
    let l := (dealtKeys C.toParams count e A).getD g []
    ∑ m ∈ range l.length, sgn (!plusSignMod (columns C.toParams) C.n (l.getD m default).2 i) •
      pointC C (l.getD m default).1

variable {C}

/-- The columns after the first `g` rounds of a call. -/
noncomputable def colsAfter (col : ℕ → C.Point) (count : ℕ) (e A z R : Bytes) (g i : ℕ) : C.Point :=
  col i + ∑ j ∈ range g, roundPoint C count e A z R j i

/-- The columns after a call. -/
noncomputable def colsAdd (col : ℕ → C.Point) (count : ℕ) (e A z R : Bytes) : ℕ → C.Point :=
  colsAfter col count e A z R ((dealtKeys C.toParams count e A).length + 1)

/-- The tables of a call are free, and no round adds equal or opposite points. -/
structure AddOrdinary (col : ℕ → C.Point) (count : ℕ) (e A z R : Bytes) : Prop where
  tables : ∀ t < 2 * groupSize C.toParams,
    Free (tableCount (groupSize C.toParams) count (dealtKeys C.toParams count e A) t)
      fun m => pointC C (tablePoint C.toParams R (dealtKeys C.toParams count e A) t m)
  weights : ∀ i < min count (groupSize C.toParams) * 130,
    col i ≠ roundPoint C count e A z R 0 i ∧ col i ≠ -roundPoint C count e A z R 0 i
  keys : ∀ g < (dealtKeys C.toParams count e A).length, ∀ i < columns C.toParams,
    colsAfter col count e A z R (g + 1) i ≠ roundPoint C count e A z R (g + 1) i ∧
      colsAfter col count e A z R (g + 1) i ≠ -roundPoint C count e A z R (g + 1) i

variable (C) in
/-- The columns after `batch_start`. -/
noncomputable def colsStart (s : Bytes) (i : ℕ) : C.Point :=
  sgn (plusSignMod (columns C.toParams) C.n (beNat s % C.n) i) • C.G

/-- The columns after `k` turns of the loop over `m` signatures, `most` at a time (`batchLoop`). -/
noncomputable def colsLoop (col : ℕ → C.Point) (most m : ℕ) (e A z R : Bytes) : (k : ℕ) → ℕ → C.Point
  | 0 => col
  | k + 1 =>
    let i := most * k
    if i < m then colsAdd (colsLoop col most m e A z R k) (min most (m - i)) (e.drop (C.bytes * i))
      (A.drop ((C.bytes + 1) * i)) (z.drop (16 * i)) (R.drop ((C.bytes + 1) * i))
    else colsLoop col most m e A z R k

variable (C) in
/-- In no call of the run over `m` signatures does a sum of some points of one table with signs vanish or a round add equal
or opposite points, and no step of Horner's rule adds equal or opposite points. -/
def RunOrdinary (s : Bytes) (m : ℕ) (e A z R : Bytes) : Prop :=
  let most := callSize (groupSize C.toParams) m
  let cols := colsLoop (colsStart C s) most m e A z R
  (∀ k, most * k < m → AddOrdinary (cols k) (min most (m - most * k)) (e.drop (C.bytes * (most * k)))
    (A.drop ((C.bytes + 1) * (most * k))) (z.drop (16 * (most * k))) (R.drop ((C.bytes + 1) * (most * k)))) ∧
  HornerOrdinary (columns C.toParams) (cols m)

end NistP.Vartime
