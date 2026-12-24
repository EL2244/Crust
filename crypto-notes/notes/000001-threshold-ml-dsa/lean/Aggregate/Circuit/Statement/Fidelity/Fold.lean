import Aggregate.Circuit.Statement.Fidelity.Outer
import Aggregate.Circuit.Statement.Fidelity.Paths
/-! # Circuit rows for the fold of claims

This module records the rows that the outer circuit makes to run the fold of claims of section 8 of specs/aggregate-proof-system.md. It fixes which coordinates
of a point are constant and in which order the free ones get rounds. It
builds the transcript, which absorbs the claims, draws gamma, runs the rounds and makes the final check against the
accumulator of the statement. It also ties the accumulator words of the statement to the folded point and value, as
item 4 of the outer relation requires. -/

namespace Aggregate.Iop.Fidelity.Fold

open Aggregate.Iop.Fidelity.Transcript

variable {R : Type} [Add R] [Mul R] (O : Ops R)

/-- The number of coordinates of a point of the stacked tables, NV in the specification. It is the sum of the column bits
`S.mu`, the row bits `S.m`, the two selector coordinates and the table bits `S.lty`. -/
def vars (S : Stack) : Nat := S.mu + S.m + 2 + S.lty

/-- The constant of coordinate `k` if it is fixed, and `none` if it is free. A column coordinate (`k` below `S.mu`) has
the constant 0 if `k` is at least `cz`, and a row coordinate (the next `S.m` values of `k`) has the constant 0 if `k`
- `S.mu` is at least 18. Above the row coordinates, each `k` from the last coordinate `vars S` - 1 on has the constant
1, and all other coordinates are free. -/
def fixedAt (S : Stack) (cz k : Nat) : Option Nat :=
  if k < S.mu then (if cz ≤ k then some 0 else none)
  else if k < S.mu + S.m then (if 18 ≤ k - S.mu then some 0 else none)
  else if vars S ≤ k + 1 then some 1 else none

/-- The list of the numbers from `hi - 1` down to `lo`. -/
def down (lo hi : Nat) : List Nat := (List.range' lo (hi - lo)).reverse

/-- The free coordinates in the order of the fold's rounds. It lists the column coordinates from `S.mu` - 1 down to 0,
then the row coordinates from the top down, then the table and selector coordinates from `vars S` - 1 down. It keeps
only the coordinates that `fixedAt` leaves free. -/
def orderFixed (S : Stack) (cz : Nat) : List Nat :=
  (down 0 S.mu ++ down S.mu (S.mu + S.m) ++ down (S.mu + S.m) (vars S)).filter fun k =>
    (fixedAt S cz k).isNone

/-- The test that every claim has the right constant at every fixed coordinate. For each coordinate with a constant and
each claim, it checks that the claim's coordinate plus the constant is the empty linear form, which in characteristic
2 means that the two are equal. -/
def held (S : Stack) (cz : Nat) (claims : List (Claim R)) : Bool :=
  (List.range (vars S)).all fun k => (fixedAt S cz k).all fun x =>
    claims.all fun p => (add O (p.1.getD k []) (const O x)).isEmpty

/-- A claim as one list of elements: the coordinates of its point from the highest down to coordinate 0, then its value. -/
def asList (c : Claim R) : List (Lc R) := c.1.reverse ++ [c.2]

/-- Absorbs four free words into the transcript and requires the element of E_4 with these limbs to equal `x`. It returns
that element. -/
def tied (x : Lc R) : T R (Lc R) := do
  let w ← readKs O 4
  lift (assertEq O (joined O w) x)
  pure (joined O w)

/-- Absorbs the elements of `xs` in turn, each as four free words that `tied` ties to it, and then makes a Boundary. It
returns the absorbed elements. The definition `body` calls it on runs of up to four elements. -/
def piece (xs : List (Lc R)) : T R (List (Lc R)) := do
  let l ← seqT (tied O) xs
  boundary O
  pure l

/-- The sum of g^i times entry i of `xs`, computed by the Horner rule from the last entry down. With the claims' values as
entries it gives sum_j gamma^j v_j. -/
def powers (g : Lc R) (xs : List (Lc R)) : M R (Lc R) :=
  turns (fun a x => do
    let t ← mul O a g
    pure (add O t x)) xs.reverse.tail (xs.getLastD [])

/-- Runs `n` rounds of the fold, each reading c0 and c2, drawing a challenge r and setting the claim to c0 + r (claim + c2
+ r c2). The recorder is flushed before each round and after the last. It returns the final claim and the challenges
in the order of drawing. -/
def rounds : Nat → Lc R → T R (Lc R × List (Lc R))
  | 0, t => do
    lift (flush O)
    pure (t, [])
  | n + 1, t => do
    lift (flush O)
    let u ← Paths.round O t
    let x ← rounds n u.1
    pure (x.1, u.2 :: x.2)

/-- Element `i` of the accumulator in the statement, whose limbs are statement words 32 + 4 i to 35 + 4 i. Elements 0 to
NV - 1 are the point's coordinates from NV - 1 down to 0, and element NV is the value. -/
def accAt (i : Nat) : Lc R := joined O ((List.range 4).map fun l => var O (stmt (32 + 4 * i + l)))

/-- Requires element `i` of `xs` to equal element `i` of the statement's accumulator, for each `i`. It also requires
statement words 23 to 31 to be zero. -/
def tieAcc (xs : List (Lc R)) : M R Unit := do
  let _ ← each O xs.zipIdx fun x => assertEq O (accAt O x.2) x.1
  scope O (do
    let _ ← seq (fun i => zeroK O (var O (stmt i))) (List.range' 23 9)
    pure ())

/-- Multiplies `e` by the one-coordinate factor eq(l_k, accumulator element k) for each place `k` in `ks`. Here `l` is a
claim in the form of `asList`, so place `k` matches element `k` of the accumulator. -/
def factors (l : List (Lc R)) (ks : List Nat) (e : Lc R) : M R (Lc R) :=
  turns (fun e k => mul O e (eq1 O (l.getD k []) (accAt O k))) ks e

/-- The value eq(P_j, A) for one claim `l`, as a product over the places in `free` only, starting from one. It takes the
places four at a time with a flush of the recorder before each group. The fixed coordinates contribute 1, since `held`
makes them equal to the accumulator's constants. -/
def eqOf (free : List Nat) (l : List (Lc R)) : M R (Lc R) :=
  turns (fun e ks => do flush O; factors O l ks e) (chunks 4 free.length free) (one O)

/-- Coordinate `k` of the folded point A. It is the constant of `fixedAt` if the coordinate is fixed, and otherwise the
challenge of the round that `orderFixed` assigns to `k`. -/
def point (S : Stack) (cz : Nat) (rs : List (Lc R)) (k : Nat) : Lc R :=
  match fixedAt S cz k with
  | some x => const O x
  | none => (((orderFixed S cz).zip rs).lookup k).getD []

/-- The fold of claims on its transcript, from the absorption of J onward. It absorbs J, the words of `key` and each
claim's point and value four elements at a time, draws gamma, and runs one round for each free coordinate from the
claim sum_j gamma^j v_j. It then reads v, ties the folded point and v to the statement's accumulator, and requires the
accumulator's value times sum_j gamma^j eq(P_j, A) to equal the last claim. -/
def body (S : Stack) (cz : Nat) (key : List (Lc R)) (claims : List (Claim R)) : T R Unit := do
  let a := vars S
  absorb O (const O claims.length)
  let _ ← seqT (absorb O) key
  boundary O
  let lists ← seqT (fun c => do
    let got ← seqT (fun xs => do lift (flush O); piece O xs) (chunks 4 (a + 1) (asList c))
    pure got.flatten) claims
  lift (flush O)
  let g ← chal O
  let t ← lift (powers O g (lists.map fun l => l.getD a []))
  let x ← rounds O (orderFixed S cz).length t
  let v ← readE O
  boundary O
  lift do
    tieAcc O ((down 0 a).map (point O S cz x.2) ++ [v])
    let ws ← seq (eqOf O ((List.range a).filter fun k => (fixedAt S cz (a - 1 - k)).isNone)) lists
    flush O
    let w ← powers O g ws
    assertMul w (accAt O a) x.1

/-- The whole fold of claims, under the circuit's salt. It first requires a non-empty list of fewer than 2^16 claims, each
with `vars S` coordinates and the right constants at the fixed ones, and it requires `level` to be a form over K. It
then runs `body` on a transcript whose tag is the field sum `level` + 1, which is 65534 when `level` is 65535, and
returns the transcript's last state. -/
def fold (S : Stack) (cz : Nat) (level : Lc R) (key : List (Lc R)) (claims : List (Claim R)) :
    M R (Tr R) := do
  need (!claims.isEmpty && claims.all fun c => c.1.length == vars S)
  need (decide (claims.length < 2 ^ 16))
  need (held O S cz claims)
  needK O [level]
  scope O (do
    let r ← body O S cz key claims (new O (salt O) (add O level (one O)))
    pure r.2)

end Aggregate.Iop.Fidelity.Fold
