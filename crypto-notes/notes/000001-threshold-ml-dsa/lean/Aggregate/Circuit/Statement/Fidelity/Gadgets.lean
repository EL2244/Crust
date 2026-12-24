import Aggregate.Circuit.Statement.Fidelity.Recorder
/-! # Gadgets of the outer circuit: row recorders

This module defines the small gadgets from which the outer circuit is built. Some build linear forms, run loops,
allocate hinted witness words or set the builder's flag `bad` when an assertion fails. The others record rows of the
constraint system of section 5 of specs/aggregate-proof-system.md: linear rows, product rows, groups of products and
AND instances. They follow that section's rules for running a verifier: an inverse or square root is a hint with a row
that fixes it, and a bit decomposition is hinted with Boolean rows and a row that recomposes the word. The forms are
linear combinations of witness and statement words, and the parameter `lb` stands for the map from a coefficient and
an index to that limb, as an element of the base field K inside `R`. -/

namespace Aggregate.Iop.Fidelity

variable {R : Type} [Add R] [Mul R] (O : Ops R) (lb : R → Nat → R)

/-- The form of the constant `e`: `e` times statement word 0, which holds 1. It is the empty form when `e` is zero. -/
def cst (e : R) : Lc R := if O.isZero e then [] else [(stmt 0, e)]

/-- The linear form of the constant 1. It is built by `const`, so it is a multiple of statement word 0, which the
statement fixes to 1. -/
def one : Lc R := const O 1

/-- The form `a + 1`. On a bit it gives the complement. -/
def compl (a : Lc R) : Lc R := add O a (one O)

/-- The form `a + b + 1`, which is the one-coordinate factor of eq(a, b) in a binary field. It makes no row. -/
def eq1 (a b : Lc R) : Lc R := add O (add O a b) (one O)

/-- Adds neighbouring forms of the list two by two. A last form without a partner is kept as it is. -/
def pairUp : List (Lc R) → List (Lc R)
  | a :: b :: l => add O a b :: pairUp l
  | l => l

omit [Mul R] in
/-- One pass of pairing halves the list, rounded up. -/
theorem pairUp_length : ∀ l : List (Lc R), (pairUp O l).length = (l.length + 1) / 2
  | [] => by simp [pairUp]
  | [_] => by simp [pairUp]
  | a :: b :: l => by simp only [pairUp, List.length_cons, pairUp_length l]; omega

/-- The sum of a list of forms, by repeated pairing until one form is left. Forms are kept sorted, so the order of the
additions does not change the result. -/
def sum : List (Lc R) → Lc R
  | [] => []
  | [a] => a
  | a :: b :: l => sum (pairUp O (a :: b :: l))
termination_by l => l.length
decreasing_by rw [pairUp_length]; simp only [List.length_cons]; omega

/-- The sum of `xs_i` times the constant `O.ck k_i`, for the integers `ks`. It records no row. -/
def lincombK (xs : List (Lc R)) (ks : List Nat) : Lc R :=
  sum O (List.zipWith (fun x k => scale O x (O.ck k)) xs ks)

/-- Cuts a form over E_4 into four forms over K. Form `l` replaces each coefficient by its limb `l`, given by `lb`, and
drops the terms whose limb is zero. -/
def limbsOf (a : Lc R) : List (Lc R) := (List.range 4).map fun l =>
  (a.map fun t => (t.1, lb t.2 l)).filter fun t => !O.isZero t.2

/-- Cuts a list into pieces of `n` entries in order, with the last piece shorter if need be. The second argument bounds
the number of pieces and makes the recursion terminate. -/
def chunks {α : Type} (n : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | f + 1, l => if l.isEmpty then [] else l.take n :: chunks n f (l.drop n)

/-- Records an assertion of the builder itself and makes no row. If `ok` is false, it sets the flag `bad` of the state,
which marks the circuit as malformed. -/
def need (ok : Bool) : M R Unit := modify fun s => { s with bad := s.bad || !ok }

/-- Asserts, through `need`, that every form in `l` passes the test `kv`. It makes no row. -/
def needK (l : List (Lc R)) : M R Unit := need (l.all (kv O))

/-- Joins forms as the limbs of one form over E_4, with limb `i` taken from `w_i` against the basis `O.y`. It marks the
builder as failed unless `fits` holds for them. -/
def join (w : List (Lc R)) : M R (Lc R) := do
  need (fits O (w.map some))
  pure (joinAt O O.y (w.map some) 0 [])

/-- The form `lincombK` of `xs` and `ks`: the sum of each form of `xs` times the field constant `O.ck k`, for the matching
entry `k` of `ks`. It marks the builder as failed unless each form of `xs` passes `kv`, the test for forms over K. It
records no row. -/
def combK (xs : List (Lc R)) (ks : List Nat) : M R (Lc R) := do
  needK O xs
  pure (lincombK O xs ks)

/-- Runs the step `f` on each element of the list in order, passing the carried value from one step to the next. It
returns the value after the last step. -/
def turns {ι α : Type} (f : α → ι → M R α) : List ι → α → M R α
  | [], a => pure a
  | i :: l, a => do
    let b ← f a i
    turns f l b

/-- Runs `f` over the list and carries a value from one turn to the next. It flushes before each turn and once after the
loop. -/
def eachFold {ι α : Type} (l : List ι) (a : α) (f : α → ι → M R α) : M R α := do
  let r ← turns (fun a i => do flush O; f a i) l a
  flush O
  pure r

/-- Runs `p` with a call of `flush` before and after it. So the rows that `p` records are not grouped with those around
them. -/
def scope {α : Type} (p : M R α) : M R α := do
  flush O
  let r ← p
  flush O
  pure r

/-- Takes the next four witness words as a hint and returns the element of E_4 whose limb `i` is word `words + i`,
weighted by `O.y i`. It advances the word counter by four and records no row. -/
def hintE : M R (Lc R) := fun s =>
  ((List.range 4).map fun i => (wire (s.words + i), O.y i), { s with words := s.words + 4 })

/-- Records a linear row that requires the form `a` to be zero. The row takes the next number of the linear-row counter
`nL`. -/
def assertZero (a : Lc R) : M R Unit := modify fun s =>
  { s with lin := (s.nL, a) :: s.lin, nL := s.nL + 1 }

/-- Records a linear row that requires `a + b = 0`, that is `a = b` in a binary field. -/
def assertEq (a b : Lc R) : M R Unit := assertZero (add O a b)

/-- Records the product row `a b = c`. It marks the builder as failed unless `a` has its coefficients in K. -/
def assertMulKE (a b c : Lc R) : M R Unit := do
  needK O [a]
  assertMul a b c

/-- Reserves the next AND position with `andSlot` and ties its first two columns to the forms `a` and `b`. It returns the
variables of the two input columns and of the output column, which item 6 of the constraint system fixes to their
bitwise AND. -/
def andWires (a b : Lc R) : M R (Lc R × Lc R × Lc R) := do
  let n ← andSlot
  eqK O (var O (andCol n 0)) a
  eqK O (var O (andCol n 1)) b
  pure (var O (andCol n 0), var O (andCol n 1), var O (andCol n 2))

/-- Hints an element `c` of E_4 and records the product row `a b = c`. It returns `c`. -/
def mul (a b : Lc R) : M R (Lc R) := do
  let c ← hintE O
  assertMul a b c
  pure c

/-- Takes a hinted element `c` of E_4 and records the row `a a = c`. It returns `c`. -/
def sq (a : Lc R) : M R (Lc R) := mul O a a

/-- Hints an element `w` of E_4 and records the product row `a b = w + d`. So the returned `w` equals `a b + d`. -/
def mulAdd (a b d : Lc R) : M R (Lc R) := do
  let w ← hintE O
  assertMul a b (add O w d)
  pure w

/-- Records that the products of the pairs in `ab` sum to c + prev. While more than 16 pairs remain, it hints a partial
sum `p`, records a group stating that the first 16 products sum to p + prev, and goes on with `p` as `prev`. The last
group states that the remaining products, 16 at most, sum to `c` plus the current `prev`. -/
def chainFrom (c : Lc R) (ab : List (Lc R × Lc R)) (prev : Lc R) : M R Unit :=
  if ab.length ≤ 16 then group ab (add O c prev) else do
    let p ← hintE O
    group (ab.take 16) (add O p prev)
    chainFrom c (ab.drop 16) p
termination_by ab.length
decreasing_by rw [List.length_drop]; omega

/-- Records the rows that state `a_0 b_0 + ... + a_(n-1) b_(n-1) = c`, 16 products a group. It marks the builder as failed
if the two lists differ in length. -/
def assertDot (a b : List (Lc R)) (c : Lc R) : M R Unit := do
  need (a.length == b.length)
  chainFrom O c (a.zip b) []

/-- Records one group row stating that the sum of `a_i b_i` equals `c`. It marks the builder as failed if there are more
than 16 products or the lists differ in length. -/
def assertGroup (a b : List (Lc R)) (c : Lc R) : M R Unit := do
  need (a.length ≤ 16)
  assertDot O a b c

/-- Takes a hinted element `c` of E_4 and records rows stating that `c` is the sum of `a_i b_i`. It returns `c`. -/
def dot (a b : List (Lc R)) : M R (Lc R) := do
  let c ← hintE O
  assertDot O a b c
  pure c

/-- Takes a hinted element `w` of E_4 and records the linear row `w = a`. It returns `w`, a fresh variable that stands for
the form `a`. -/
def fix (a : Lc R) : M R (Lc R) := do
  let w ← hintE O
  assertEq O w a
  pure w

/-- Fixes the form `a` in a fresh element of E_4, as `fix` does. It returns the four forms over K of its limbs. -/
def split (a : Lc R) : M R (List (Lc R)) := do
  let w ← fix O a
  pure (limbsOf O lb w)

/-- Takes a hinted element `i` and records the row `a i = 1`, so `i` is the inverse of `a`. The row also shows that `a` is
not zero. -/
def inv (a : Lc R) : M R (Lc R) := do
  let i ← hintE O
  assertMul a i (one O)
  pure i

/-- Takes a hinted element `r` and records the row `r r = v`, so `r` is the square root of `v`. It returns `r`. -/
def sqrtHint (v : Lc R) : M R (Lc R) := do
  let r ← hintE O
  assertMul r r v
  pure r

/-- Records Boolean rows for the given words of K, four words a row. -/
def allBits (b : List (Lc R)) : M R Unit := do
  let _ ← seq (assertBits O) (chunks 4 b.length b)

/-- Takes 64 hinted words of K and records Boolean rows for them. It records a linear row over K stating that `a` is the
sum of `X^i` times word `i`, so word `i` is bit `i` of `a`. It returns the 64 bits, lowest first. -/
def bits (a : Lc R) : M R (List (Lc R)) := do
  let out ← seq (fun _ => hintK O) (List.range 64)
  let s ← combK O out ((List.range 64).map (2 ^ ·))
  allBits O out
  zeroK O (add O a s)
  pure out

/-- Records the rows that require the bitwise AND of the word `a` with the constant `mask` to equal the constant `want`.
It calls `and` on `a` and `mask`, then ties the result to `want` with `eqK`. -/
def assertMasked (a : Lc R) (mask want : Nat) : M R Unit := do
  let x ← and O a (const O mask)
  eqK O x (const O want)

/-- The product of a list of forms, with one product row for each factor after the first. The empty list gives 1, and one
factor is returned with no row. -/
def prod : List (Lc R) → M R (Lc R)
  | [] => pure (one O)
  | f :: r => turns (mul O) r f

/-- The value eq(a, b), the product of the forms `a_i + b_i + 1`, with its product rows. It marks the builder as failed if
the two points differ in length. -/
def eqEval (a b : List (Lc R)) : M R (Lc R) := do
  need (a.length == b.length)
  prod O (List.zipWith (eq1 O) a b)

/-- The form `a + r (a + b)`, with one product row for `r (a + b)`. It is the line through `a` at 0 and `b` at 1, taken at
`r`. -/
def lerp (a b r : Lc R) : M R (Lc R) := do
  let p ← mul O r (add O a b)
  pure (add O a p)

/-- Computes the new claim `c0 + r (t + c2 + r c2)` of a round with two sent values, as in the rounds of sections 7.3 and
8 of specs/aggregate-proof-system.md. It uses two product rows: one for `r c2` and one from `mulAdd`. -/
def nextClaim (t c0 c2 r : Lc R) : M R (Lc R) := do
  let x ← mul O r c2
  mulAdd O r (add O (add O x c2) t) c0

/-- Builds the table of eq(r, j) for all j < 2^|r| with products made by `m`, where no coordinate gives (1), one
coordinate `x` gives (1 + x, x), and two coordinates give four entries from one product. A longer point is cut into
its lowest `k` coordinates and the rest, with `k` equal to `cut r.length`, and entry i is the product of entry i mod
2^k of the low table and entry i div 2^k of the high table. The argument `hc` says that both parts are shorter than
the point. -/
def halves (m : Lc R → Lc R → M R (Lc R)) (cut : Nat → Nat) (hc : ∀ n, 2 < n → 0 < cut n ∧ cut n < n) :
    List (Lc R) → M R (List (Lc R))
  | [] => pure [one O]
  | [x] => pure [add O x (one O), x]
  | [x, z] => do
    let p ← m x z
    pure [sum O [one O, x, z, p], add O x p, add O z p, p]
  | x :: z :: w :: t => do
    let r := x :: z :: w :: t
    let k := cut r.length
    let lo ← halves m cut hc (r.take k)
    let hi ← halves m cut hc (r.drop k)
    each O (List.range (2 ^ r.length)) fun i => m (lo.getD (i % 2 ^ k) []) (hi.getD (i / 2 ^ k) [])
termination_by r => r.length
decreasing_by
  · have := hc (x :: z :: w :: t).length (by simp); rw [List.length_take]; omega
  · have := hc (x :: z :: w :: t).length (by simp); rw [List.length_drop]; omega

/-- The table of eq(r, j) for all `j < 2^|r|`, built by `halves` with product rows over E_4. The low part has 2
coordinates when the point has at most 4 coordinates, and 4 coordinates otherwise. -/
def eqWires (r : List (Lc R)) : M R (List (Lc R)) :=
  halves O (mul O) (fun n => if n ≤ 4 then 2 else 4) (fun _ _ => by split <;> omega) r

/-- The table of eq(b, j) for all `j < 2^|b|`, built by `halves` from products of forms over K. On bits `b` it is 1 at the
index that `b` spells and 0 elsewhere. Each split takes the lower half of the coordinates. -/
def onehot (b : List (Lc R)) : M R (List (Lc R)) := halves O (mulKK O) (· / 2) (fun _ _ => by omega) b

/-- Extends a table of eq by one highest coordinate `x`. It returns the entries `t_i + t_i x`, then the entries `t_i x`,
with one product row for each entry of `t`. -/
def grow (t : List (Lc R)) (x : Lc R) : M R (List (Lc R)) := do
  let hi ← seq (fun a => mul O a x) t
  pure (List.zipWith (add O) t hi ++ hi)

/-- The table of eq(r, j) for all `j < 2^|r|`, built coordinate by coordinate with `grow`. With `some s`, every entry is
multiplied by `s`, and the build starts from the table `(s)`. With `none`, it starts from `(1 + r_0, r_0)`, and the
empty point gives the table `(1)`. -/
def eqTabScaled : Option (Lc R) → List (Lc R) → M R (List (Lc R))
  | some s, r => turns (grow O) r [s]
  | none, [] => pure [one O]
  | none, x :: r => turns (grow O) r [add O (one O) x, x]

/-- The table of eq(`r`, j) for all j below 2^n, where n is the length of `r`. It is `eqTabScaled` with no scale factor. -/
def eqTab (r : List (Lc R)) : M R (List (Lc R)) := eqTabScaled O none r

/-- The first `len` entries of the table of eq(`r`, j), under the requirement that `len` is at most 2^n for n the length
of `r`. A point of at most two coordinates takes them from `eqTab` directly. A longer point is cut after `h` = n div 2
coordinates, and entry `i` is entry i mod 2^h of the lower table times entry i div 2^h of the upper table. -/
def eqFirst (r : List (Lc R)) (len : Nat) : M R (List (Lc R)) := do
  need (len ≤ 2 ^ r.length)
  if r.length ≤ 2 then do
    let t ← eqTab O r
    pure (t.take len)
  else do
    let h := r.length / 2
    let a ← eqTab O (r.take h)
    let b ← eqTab O (r.drop h)
    each O (List.range len) fun i => mul O (a.getD (i % 2 ^ h) []) (b.getD (i / 2 ^ h) [])

/-- Computes eq(`p`, `x`) for the integer `x` and records the rows of the product. Coordinate i of `p` enters as itself
where bit i of `x` is set, and as its complement 1 + p_i elsewhere. -/
def eqAt (p : List (Lc R)) (x : Nat) : M R (Lc R) :=
  prod O (p.zipIdx.map fun r => if x.testBit r.2 then r.1 else compl O r.1)

/-- Cuts the point `p` into runs of four coordinates and builds, with `eqWires`, the table of eq values over the corners
of each run. The result holds one table for each run, lowest run first. -/
def eqTabs (p : List (Lc R)) : M R (List (List (Lc R))) := seq (eqWires O) (chunks 4 p.length p)

/-- Builds the tensor product of a list of pairs: the pair at position `k` weighs bit `k` of the entry's index, its first
value for bit 0 and its second for bit 1. Each entry is the product of its weights, and the first pair gives the
lowest bit. An empty list refuses. -/
def tensor : List (Lc R × Lc R) → M R (List (Lc R))
  | [] => do need false; pure []
  | f :: r => turns (fun t g => each O (List.range (2 * t.length)) fun i =>
      mul O (t.getD (i % t.length) []) (if i < t.length then g.1 else g.2)) r [f.1, f.2]

/-- Contracts the vector `v` against the tables `tabs` in turn: each step cuts the current vector into runs as long as the
table and replaces each run by its dot product with the table. It requires that exactly one value remains and returns
it, which is the extension of `v` at the point that the tables encode. -/
def fold16 (v : List (Lc R)) (tabs : List (List (Lc R))) : M R (Lc R) := do
  let w ← turns (fun v t => each O (chunks t.length v.length v) fun x => dot O (t.take x.length) x) tabs v
  need (w.length == 1)
  pure (w.getD 0 [])

/-- Extends the list of monomials `m`, which starts with one, by the bit `b`. It returns `m`, then `b`, then `b` times
each later element of `m`, so that each new monomial takes `b` as its highest bit. -/
def monomials (m : List (Lc R)) (b : Lc R) : M R (List (Lc R)) := do
  let x ← seq (fun a => mulKK O a b) m.tail
  pure (m ++ b :: x)

/-- Builds the selectors for the bits `b`. For more than three bits it uses the one-hot selectors of `onehot`. Otherwise
it returns the products of all non-empty subsets of the bits, the subset with index `s` at position `s` - 1. -/
def selectors (b : List (Lc R)) : M R (List (Lc R)) :=
  if 3 < b.length then onehot O b else do
    let m ← turns (monomials O) b [one O]
    pure m.tail

/-- Turns the values `v` at the corners of a cube of dimension `k` into the coefficients of its multilinear monomials.
Coefficient `s` is the sum, in characteristic 2, of `v` over the subsets of the bits of `s`. -/
def corners (v : Nat → Lc R) : Nat → Nat → Lc R
  | 0, s => v s
  | k + 1, s => if s.testBit k then add O (corners v k s) (corners v k (s ^^^ 2 ^ k)) else corners v k s

/-- Records the equation that words `o` to `o` + 3 (within the first seven) of `cur` equal those of the entry of `ent`
that the selectors `sel` pick, each run joined into one value. With more than three bits it is a dot product with
one-hot selectors. Otherwise it uses the monomial coefficients from `corners`: one product row for one bit, and one
grouped row for two or three. -/
def selectedAt (e : Nat) (sel : List (Lc R)) (ent : List (List (Lc R))) (cur : List (Lc R))
    (o : Nat) : M R Unit := do
  let v ← seq (fun d => join O (((d.take 7).drop o).take 4)) ent
  let x ← join O (((cur.take 7).drop o).take 4)
  if 3 < e then assertDot O sel v x else
    let w := corners O (fun s => v.getD s []) e
    if e = 1 then assertMulKE O (sel.getD 0 []) (w 1) (add O x (w 0))
    else assertGroup O sel ((List.range (2 ^ e - 1)).map fun s => w (s + 1)) (add O x (w 0))

/-- Requires that the seven words of `cur` equal those of the entry of `ent` that `sel` picks. With no bit, each word
equals that of the sole entry. Otherwise it records `selectedAt` on words 0 to 3 and on words 4 to 6. -/
def selected (e : Nat) (sel : List (Lc R)) (ent : List (List (Lc R))) (cur : List (Lc R)) :
    M R Unit := do
  if e = 0 then
    let _ ← seq (fun i => eqK O (cur.getD i []) ((ent.getD 0 []).getD i [])) (List.range 7)
  else
    let _ ← seq (selectedAt O e sel ent cur) [0, 4]

/-- Hints a word `p`, records the one row (a + y1 b)(a + y2 b) = a + (y1 + y2) p + y1 y2 b with y1 = `O.y 1` and y2 = `O.y
2`, and returns `p`. Suppose that `a`, `b` and `p` lie in K and that 1, y1 + y2 and y1 y2 are independent over K. Then
the row makes `a` and `b` bits and `p` their product. -/
def twoBits (a b : Lc R) : M R (Lc R) := do
  let p ← hintK O
  assertMul (add O a (scale O b (O.y 1))) (add O a (scale O b (O.y 2)))
    (add O (add O a (scale O p (O.y 1 + O.y 2))) (scale O b (O.y 1 * O.y 2)))
  pure p

/-- Makes the selection bits `b` Boolean and returns their selectors. For two bits it uses `twoBits`, giving the bits and
their product. Otherwise it records Boolean rows with `allBits` and returns `selectors`. -/
def newSel (e : Nat) (b : List (Lc R)) : M R (List (Lc R)) :=
  if e = 2 then do
    let p ← twoBits O (b.getD 0 []) (b.getD 1 [])
    pure [b.getD 0 [], b.getD 1 [], p]
  else do
    allBits O b
    selectors O b

/-- Selects one of the 2^`e` entries of `ent`, each a digest of seven words, and requires that `cur` equals it. It
requires that `ent` has 2^`e` entries, hints `e` bits, makes them Boolean and builds their selectors, then records
`selected`. It returns the bits and the selectors. -/
def selectNew (e : Nat) (ent : List (List (Lc R))) (cur : List (Lc R)) :
    M R (List (Lc R) × List (Lc R)) := do
  need (ent.length == 2 ^ e)
  let b ← seq (fun _ => hintK O) (List.range e)
  let sel ← newSel O e b
  selected O e sel ent cur
  pure (b, sel)

/-- Computes the cyclic correlation of the 64 values `s` with the eq table of the six coordinates `a`. Output `d` is the
sum over `c` below 64 of eq(`a`, `c`) times `s` at (`c` - `d`) mod 64, which is Rs(`d`) of section 7.1 of specs/aggregate-proof-system.md. It folds one
coordinate a step, with one row for each of the 64 values. -/
def correlate (a s : List (Lc R)) : M R (List (Lc R)) := do
  let t ← eachFold O [5, 4, 3, 2, 1, 0] s fun prev k => each O (List.range 64) fun e =>
    mulAdd O (a.getD k []) (add O (prev.getD e []) (prev.getD ((e + 2 ^ k) % 64) [])) (prev.getD e [])
  pure ((List.range 64).map fun d => t.getD ((64 - d) % 64) [])

/-- A term of a Horner sum. The constructor `lin` holds one value, and `prod` holds two values whose product is the term. -/
inductive Hx (R : Type)
  | lin (v : Lc R)
  | prod (a b : Lc R)

/-- One step of Horner's rule: returns `g` times `s` plus the term. For a product term it hints the result and records one
grouped row `g` `s` + `a` `b` = result. -/
def hornerStep (g s : Lc R) : Hx R → M R (Lc R)
  | .lin v => mulAdd O g s v
  | .prod a b => do
    let o ← hintE O
    assertGroup O [g, a] [s, b] o
    pure o

/-- The value of the highest term of a Horner sum: the value of `lin`, or the product of `prod` with one row. -/
def hornerTop : Hx R → M R (Lc R)
  | .lin v => pure v
  | .prod a b => mul O a b

/-- Evaluates the 64 terms `x` by Horner's rule with squarings: starting from term 63, each step for `i` from 62 down to 0
squares the accumulator, multiplies it by the challenge `ch` at `i` / `step` and adds term `i`. The result is the sum
of xi_i frob^i(term i), with xi_0 = 1 and xi_(i+1) = xi_i times the challenge at `i` / `step` raised to 2^i. -/
def horner (step : Nat) (ch : List (Lc R)) (x : Nat → Hx R) : M R (Lc R) := do
  let top ← hornerTop O (x 63)
  eachFold O (List.range 63).reverse top fun acc i => do
    let s ← sq O acc
    hornerStep O (ch.getD (i / step) []) s (x i)

/-- Computes the target of a ring switch from the values `s`, where u_i for i below 64 is the combination of `s` with the
coefficients in K that `tab i` lists, fixed with `fix`. Then `horner` returns the sum of xi_i u_i^(2^i), with xi_0 =
1, xi_(i+1) = xi_i g_i^(2^i), and g_i the entry i div `step` of `ch`. If `step` is 32 and entry z of `tab i` is
frob^-i(X^z), the result is h_grp of section 9 of specs/aggregate-inner-proof.md, with `s` as sl and `ch` as (ch_0,
ch_1). -/
def rsTarget (step : Nat) (tab : Nat → List Nat) (ch s : List (Lc R)) : M R (Lc R) := do
  let u ← each O (List.range 64) fun i => fix O (lincombK O s (tab i))
  horner O step ch fun i => .lin (u.getD i [])

end Aggregate.Iop.Fidelity
