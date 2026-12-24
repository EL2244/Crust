import Graupel.Keygen.Whole.Statement.Engine
/-! # Graupel's key generation: rows, groups, claims and forms

Sections 2 and 6 of specs/graupel-keygen.md. The rows of the table are linear in a vector of values at the places of the
secrets. The weights, totals and tests of the claims are those of Graupel.Keygen.Checks, on the layout of the table. -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common
open Moulin (Fp F)
open Checks (prime primeQ count Layout Upload Bits Weights Shown groupWeight groupTotal digit)

/-! ## Rows on any values -/
/-- One half of all rows, under sk and under ok. -/
abbrev Halves := rowsSk.R × rowsOk.R
/-- The payload of a switching key on the parts v. -/
def gadgetRow (r : Row) (v : Parts) : RingSk.Mod r.Q := Row.payload { r with kind := .switch } (v, 0) 0 0
section
variable (x : Place → ℤ)
def skOf : Parts := fun a k => x (.sk a k)
def okOf : Coefficients := fun k => x (.ok k)
def pairOf : Pair := (fun i => x (.s1 i), fun i => x (.s2 i))
def autoOf : Fin 128 → ℤ := fun k => x (.auto k)
def lockOf (j : Fin 5) : LockSecret :=
  fun i => if h : i.val % 256 < 240 then x (.lock j ⟨240 * (i / 256) + i % 256, by omega⟩) else 0
/-- The map φ: each row's payload less c₁ times its key, with the secrets read from x, Γ from γ and the seed values from w.
The square of sk and the products of the lock secrets with ok are read from their own places. -/
def phi (T : Table) (γ : Gamma) (w : Fin 3 → Parts) : Halves :=
  (fun i => (if rowsUnderSk[i].kind = .square then gadgetRow _ fun a k => x (.square a k)
      else rowsUnderSk[i].payload (skOf x, w) (pairOf x) γ) - T.halvesSk i * rowsSk.into (skOf x, w) i,
    payloadOkKey (skOf x, 0) (pairOf x).1 + payloadOkLock (lockOf x) +
      (0, 0, 0, fun r : Fin 20 => if r.val / 2 % 2 = 1 then
        LockRing.element (fun k => x (.product ⟨r / 4, by omega⟩ k)) * lockGadget (r % 2) else 0) -
      T.halvesOk * rowsOk.into (okOf x))
end

/-! ## Groups -/
/-- The 54 groups of 61,440 errors: a row under sk, a row of the switch to ok, the key row with the zero rows, and the four
rows of a lock secret. -/
inductive Group | sk (i : Fin rowsUnderSk.length) | ok (i : Fin rowsUnderOk.length) | small | lock (j : Fin 5)
  deriving Fintype
/-- The number of a group: the order of the table's file, with the three seed rows last. -/
def Group.number : Group → ℕ
  | sk i => i + if i.val < 6 then 6 else if i.val < 33 then 12 else if i.val < 36 then 18 else 9
  | ok i => 12 + i | small => 0 | lock j => 1 + j
def Group.Seed (g : Group) : Prop := 51 ≤ g.number
def Group.primes : Group → List ℕ
  | sk i => rowsUnderSk[i].primes | ok i => rowsUnderOk[i].primes | small => chainPrimes.take 6 | lock _ => lockPrimes
/-- The group with the number b. The tie has the number 54, which no group has. -/
def group (b : ℕ) : Option Group := if h : ∃ g : Group, g.number = b then some h.choose else none
abbrev Errors := Group → Parts
/-- The errors of the seed rows, which enter their rows divided by tp, and the errors of all other rows. -/
def Errors.seeds (e : Errors) (b : Fin 3) : Parts := (group (51 + b)).elim 0 e
def Errors.rows (e : Errors) : Halves :=
  (fun i => if (Group.sk i).Seed then 0 else RingSk.reduce _ (RingSk.element (e (.sk i))),
    fun i => RingSk.reduce _ (RingSk.element (e (.ok i))), ringElement (e .small 0), fun z => ringElement (e .small z.succ),
    fun r => LockRing.element (e (.lock ⟨r / 4, by omega⟩) ⟨r % 4, by omega⟩))
/-- Integer coefficients of the rows of a group, times tp on a seed row. They are read modulo the primes of the group, so any
choice of representatives serves. -/
def Group.read (y : Halves) : Group → Parts
  | sk i => let v := invFun (RingSk.reduce _ ∘ RingSk.element) (y.1 i); if (sk i).Seed then partsMul tp v else v
  | ok i => invFun (RingSk.reduce _ ∘ RingSk.element) (y.2.1 i)
  | small => Fin.cons (invFun ringElement y.2.2.1) fun z => invFun ringElement (y.2.2.2.1 z)
  | lock j => fun a => invFun LockRing.element (y.2.2.2.2 ⟨4 * j + a, by omega⟩)
def flat (v : Parts) (j : Fin 61440) : ℤ := v ⟨j / 15360, by omega⟩ ⟨j % 15360, by omega⟩

/-! ## The rounding of Γ -/
/-- The weights W, their quotients by 2 ^ 24 rounded to integers, and the tie's vector 2 ^ 24 γ - W a. -/
def weight (k : Fin 128) : ℤ := if k = 0 then 3478207438 else 141967651
def rounded (k : Fin 128) : ℤ := if k = 0 then 207 else 8
def tie (γ a : Fin 128 → ℤ) : Fin 61440 → ℤ := Checks.padded fun k => 2 ^ 24 * γ k - weight k * a k
/-- The public part of Γ for the opened values a. -/
def nearGamma (a : Fin 128 → ℤ) : Gamma := fun k => (weight k * a k + 2 ^ 23) / 2 ^ 24

/-! ## The claims -/
/-- A numbering of the places. No test reads the order. -/
def places : Place ≃ Fin 222784 :=
  Fintype.equivFinOfCardEq (by rw [← Fintype.card_congr (proxy_equiv% Place)]; simp [Fintype.card_sigma])
/-- The 54 groups and the tie. -/
abbrev layout : Layout where
  G := 55
  X := 222784
  holds b := {l | (group b).elim (l.val < 3) (prime l ∈ ·.primes)}
  boundSq b := if b.val < 51 then 42193 ^ 2 else if b.val < 54 then 2665511 ^ 2 else 2 ^ 75
  pick b r i := if i.val = 512 * b + r then 1 else if b.val = 54 ∧ i.val = 512 * 55 + r then 2 ^ 16 else 0
  key := ⟨fun k => places (.ok k), fun _ _ h => Place.ok.inj (places.injective h)⟩
/-- The public part of an upload: the table, t, and the maps from the secrets and Γ to the rows and to t. -/
def upload (T : Table) : Upload layout where
  ct b := (group b).elim 0 fun g => flat (g.read (T.bodiesSk, T.bodiesOk))
  lin b j i :=
    let x : Place → ℤ := i.elim (fun i => Pi.single (places.symm i) 1) 0; let γ : Gamma := i.elim 0 (Pi.single · 1)
    (group b).elim (-tie γ (autoOf x) j) fun g => flat (g.read (phi x T γ 0)) j
  t := T.t
  A r i := image T.A (pairOf (Pi.single (places.symm i) 1)) r
  secret := 0; centre := 0; u := 0; mask := 0; mask₂ := 0; mask₃ := 0; honest := ∅; point := 0; d := 0
  digitMask := 0; digitMaskT := 0; digitMaskS := 0; maskPoint := 0
variable (T : Table) (bits : Bits) (w : Weights layout)
/-- The weights of a claim on the long row (section 6.2). -/
def Target.weight : (t : Target) → Cell → ZMod t.p
  | rows l c, .secret p => groupWeight (upload T) bits l (w.1 l c) (.inl (.inl (places p)))
  | rows l c, .bare (.gamma k) => groupWeight (upload T) bits l (w.1 l c) (.inl (.inr k))
  | rows l c, .bare (.mask i) => groupWeight (upload T) bits l (w.1 l c) (.inr i)
  | key c, .secret p => ∑ r, w.2.1 c r * (upload T).A r (places p)
  | shares l c, .secret (.ok k) => w.2.2 l c k
  | _, _ => 0
/-- The total of a claim, if it has one. -/
def Target.total (shown : Shown layout) : (t : Target) → Option (ZMod t.p)
  | rows l c => some (groupTotal (upload T) bits shown l (w.1 l c))
  | key c => some (∑ r, w.2.1 c r * T.t r)
  | shares .. => none

/-! ## The forms -/
/-- The 5,390 forms: the two bits, the values of K2 and K3, and the digit sums. -/
inductive Form | bit (b : Fin 2) | second (r : Fin 512) | third (r : Fin 512) | digit (d : Digit)
  deriving Fintype
/-- The entry of Π in row r and column j. -/
def entry (r : Fin 512) (j : ℕ) : ℤ := Projection.ternary (bits r (.ofNat _ j))
/-- The factor of a form at a value of the long row. -/
def Form.factor : Form → Cell → ℤ
  | bit b, .bit b' => if b = b' then 1 else 0
  | second r, .bare (.mask i) => entry bits r i
  | second r, .bare (.second r') => if r = r' then 1 else 0
  | third r, .bare (.gamma k) => entry bits r k
  | third r, .secret (.auto k) => -rounded k * entry bits r k
  | third r, .bare (.third r') => if r = r' then 1 else 0
  | digit d, c => Checks.digit (d.1.weight T bits w c).valMinAbs d.2 + if c = .bare (.digit d) then 1 else 0
  | _, _ => 0
/-- A form on the values z, where one is the holder's share of 1. The constant 116,906 centres the first entry of the vector
u of section 6.1. -/
def Form.on (f : Form) (z : Cell → Fp) (one : Fp) : Fp :=
  ∑ c, f.factor T bits w c * z c - match f with | third r => one * (116906 * entry bits r 0 : ℤ) | _ => 0
end Graupel.Keygen.Whole
