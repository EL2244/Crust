import NistP.Protocol.BatchApi

/-!
# When the routines for batches give up (definitions)

The converse of the contracts of `NistP.Protocol.BatchApi`: sums that give up only for equal or opposite
operands, tables that give up only if a sum of some of their points with signs `-1` or `1` vanishes (not only a whole
entry: the jobs add parts of the entries), and Horner's rule that gives up only at an exceptional addition.
-/
namespace NistP.Vartime
open Finset Api
variable {C : Curve}

/-- No sum of the first `k` points with coefficients `-1`, `0` or `1`, not all zero, is the point at infinity. -/
def Free (k : ℕ) (P : ℕ → C.Point) : Prop :=
  ∀ c : ℕ → ℤ, (∀ i < k, c i = -1 ∨ c i = 0 ∨ c i = 1) → (∃ i < k, c i ≠ 0) → ∑ i ∈ range k, c i • P i ≠ 0

/-- Horner's rule over the columns `N - 1` down to `1` meets no accumulator that is equal or opposite to the column
that it adds. -/
def HornerOrdinary (N : ℕ) (col : ℕ → C.Point) : Prop :=
  ∀ i, 1 ≤ i → i + 1 < N →
    (∑ j ∈ Ioo i N, (2 : ℤ) ^ (j - i) • col j) ≠ col i ∧ (∑ j ∈ Ioo i N, (2 : ℤ) ^ (j - i) • col j) ≠ -col i

/-- Routines that, on finite points of the curve and at most eight a table, give up only at equal or opposite operands, at a vanishing sum of some points of one table with signs, or
at an exceptional addition of Horner's rule. -/
structure Routines.Decisive (o : Routines C) : Prop where
  sums : ∀ {m P Q p q}, AllAff m P p → AllAff m Q q → (∀ i < m, P i ≠ Q i ∧ P i ≠ -Q i) →
    (o.sums m p q).2 = false
  tables : ∀ {sizes : ℕ → ℕ} {P : ℕ → ℕ → C.Point} {mem : ℕ → Aff C},
    (∀ t < 2 * groupSize C.toParams, sizes t ≤ 8) →
    (∀ t < 2 * groupSize C.toParams, AllAff (sizes t) (P t) fun i => mem (256 * groupSize C.toParams + 8 * t + i)) →
    (∀ t < 2 * groupSize C.toParams, Free (sizes t) (P t)) → (o.tables sizes mem).2 = false
  horner : ∀ {col st}, AllAff (columns C.toParams) col st → HornerOrdinary (columns C.toParams) col →
    (o.horner st).2.2 ≠ 0

/-- The number of relations for `m` signatures: for each call of `batch_add`, of which there are at most `m`, those of
the `2 q` tables and of the `q + 1` rounds over `N` columns; then those of Horner's rule, counted from above for the upper half
of the columns and from below for the lower half. -/
def batchCount (c : Params) (m : ℕ) : ℕ :=
  let q := groupSize c
  let N := columns c
  m * (2 * q * 3 ^ 8 + (q + 1) * (4 * N)) + (2 ^ ((N - 1) / 2 + 3) + 2 ^ (N - (N - 1) / 2 + 2))

/-- The same with `8 N` for Horner's rule, for batches of two or more signatures. This term bounds `n - 1` times a probability;
it is not the size of a list. -/
def batchCountTwo (c : Params) (m : ℕ) : ℕ :=
  let q := groupSize c
  let N := columns c
  m * (2 * q * 3 ^ 8 + (q + 1) * (4 * N)) + 8 * N

/-- Compressed points, one after the other. -/
def encodeAll {m : ℕ} (P : Fin m → C.Point) : Bytes := (List.ofFn fun j => C.encodeC (P j)).flatten

/-- The weight of signature `j`, from the string `z`. -/
def weightOf (c : Params) (z : Bytes) (j : ℕ) : ℕ := (beNat (lane 16 j z) ||| 1) * 2 ^ (130 * (j % groupSize c))

end NistP.Vartime

namespace NistP.Curve.Schnorr
open Finset Api Vartime Exec.Schnorr
variable {C : Curve}

/-- What the columns answer in `verifyByColumns` (`verifyByColumns_eq`); `infinity` is "undecided". -/
def columnsStatus (S : Suite) (o : Routines C) (room : ℕ → ℕ → Aff C) (rnd ctx : Bytes) (items : List Item) : Status :=
  let m := items.length
  let s := fun i : Item => beNat (i.sig.drop (C.bytes + 1))
  let c := fun i : Item => challenge C.toParams S (i.sig.take (C.bytes + 1)) i.pk ctx i.m
  let u := Exec.Schnorr.hash S 3 []
    (rnd ++ beBytes 8 m ++ items.flatMap fun i => i.pk ++ i.sig ++ beBytes C.bytes (c i)) (16 * m)
  let w := fun i : Fin m => weight S i (beNat (lane 16 i u))
  batchRun o room (beBytes C.bytes ((∑ i, w i * s items[i]) % C.n)) m
    (List.ofFn fun i => beBytes C.bytes (w i * c items[i] % C.n)).flatten
    (items.map (·.pk)).flatten u (items.map (·.sig.take (C.bytes + 1))).flatten

/-- The key `a G`, the message, and its signature with the nonce `r` (`sign_eq`). -/
noncomputable def honestItem (S : Suite) (a r : C.S) (ctx m : Bytes) : Item :=
  ⟨C.encodeC (a • C.G), m, encodeSig C (r • C.G) (r + chal C S (r • C.G) (a • C.G) ctx m * a)⟩

/-- The suite whose hash function is read from a table `O` for the strings of at most `B` bytes, with values of `len` bytes of
which shorter values are prefixes; longer strings hash to the empty string. -/
def oracleSuite (S : Suite) {B len : ℕ} (O : {x : Bytes // x.length ≤ B} → Fin (256 ^ len)) : Suite :=
  { S with xof := fun x l => if h : x.length ≤ B then (beBytes len (O ⟨x, h⟩)).take l else [] }

end NistP.Curve.Schnorr
