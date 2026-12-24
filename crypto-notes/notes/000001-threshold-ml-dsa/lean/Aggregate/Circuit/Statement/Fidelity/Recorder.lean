/-! # Recording the outer circuit's rows

This module defines a state monad that records the rows of the outer proof's constraint system (section 5 of specs/aggregate-proof-system.md) as the circuit
runs a verifier. It provides linear forms over the variables of free words, call
instances, AND slots and statement words, together with product rows, grouped rows, packed linear rows and bit checks.
On these it builds the calls of the inner hash at tag 0, with each input lane tied to a form, set to zero or left
free, and the climb of a shard's descriptor up the tree of shards that item 2 of the outer relation requires. It then
gives `placed`, which places the bitmap words of an inner proof at a shard number, `union`, the bitwise OR of words,
the sizes `Dims` of an outer circuit and the salt words of its
statement. -/
namespace Aggregate.Iop.Fidelity

/-- The operations on coefficients that the recording needs beyond sums and products. `isZero` tests for zero, `isK` tests
whether a coefficient lies in the base field K, and `ck` maps an integer to a constant coefficient. `y p` stands for
basis element p over K of the field of matrix entries (E_4 in the specification), and these elements pack up to four
forms over K into one row. -/
structure Ops (R : Type) where
  isZero : R → Bool
  isK : R → Bool
  ck : Nat → R
  y : Nat → R

/-- A linear form, as a list of pairs (variable, coefficient). A variable is its kind times 2^60 plus its index. The type
imposes no order, but `add` expects lists sorted by rising variable. -/
abbrev Lc (R : Type) := List (Nat × R)

/-- The variable of free witness word `i`, of kind 0. -/
def wire (i : Nat) : Nat := i
/-- The variable of column `c` of call instance `id`, of kind 1. Each instance has 64 columns. -/
def unitCol (id c : Nat) : Nat := 2 ^ 60 + 64 * id + c
/-- The variable of column `k` of AND slot `s`, of kind 2. Columns 0 and 1 are the inputs and column 2 is their AND. -/
def andCol (s k : Nat) : Nat := 2 * 2 ^ 60 + 4 * s + k
/-- The variable of statement word `i`, of kind 3. Statement word 0 is the constant 1. -/
def stmt (i : Nat) : Nat := 3 * 2 ^ 60 + i

/-- The state of the recording. `plain` holds rows a times b equals c, `grp` holds rows whose sum of products equals c,
and `lin` holds linear rows, each with its number among rows of its kind; `pend` holds forms that wait to be packed
into a linear row. `ran` and `ands` list the call instances and AND slots opened, `nP`, `nG`, `nL`, `words`, `units`
and `nand` count rows, free words, calls and AND slots, and `bad` records that the builder would have refused. -/
structure Sh (R : Type) where
  plain : List (Nat × Lc R × Lc R × Lc R) := []
  grp : List (Nat × List (Lc R × Lc R) × Lc R) := []
  lin : List (Nat × Lc R) := []
  pend : List (Lc R) := []
  ran : List Nat := []
  ands : List Nat := []
  nP : Nat := 0
  nG : Nat := 0
  nL : Nat := 0
  words : Nat := 0
  units : Nat := 0
  nand : Nat := 0
  bad : Bool := false

/-- The state monad over the recording `Sh`. -/
abbrev M (R : Type) := StateM (Sh R)

variable {R : Type} [Add R] [Mul R] (O : Ops R)

/-- The sum of two sorted linear forms. It merges the coefficients of each shared variable and drops those whose sum is
zero. -/
def add : Lc R → Lc R → Lc R
  | [], b => b
  | a, [] => a
  | x :: a, z :: b =>
    if x.1 < z.1 then x :: add a (z :: b) else if z.1 < x.1 then z :: add (x :: a) b
    else if O.isZero (x.2 + z.2) then add a b else (x.1, x.2 + z.2) :: add a b
termination_by a b => a.length + b.length

/-- The form `a` with every coefficient multiplied by `e`. Terms whose coefficient becomes zero are dropped. -/
def scale (a : Lc R) (e : R) : Lc R :=
  (a.map fun t => (t.1, t.2 * e)).filter fun t => !O.isZero t.2

/-- The form that is variable `v` with coefficient 1. -/
def var (v : Nat) : Lc R := [(v, O.ck 1)]
/-- The constant `k`, as `k` times statement word 0. It is the empty form when `k` maps to zero. -/
def const (k : Nat) : Lc R := if O.isZero (O.ck k) then [] else [(stmt 0, O.ck k)]
/-- Whether every coefficient of the form lies in K. -/
def kv (a : Lc R) : Bool := a.all fun t => O.isK t.2

/-- Adds to `s` each present form of the list, multiplied by `w` of its position, counting positions from `p`. Absent
forms are skipped but still take a position. -/
def joinAt (w : Nat → R) : List (Option (Lc R)) → Nat → Lc R → Lc R
  | [], _, s => s
  | none :: l, p, s => joinAt w l (p + 1) s
  | some x :: l, p, s => joinAt w l (p + 1) (add O s (scale O x (w p)))

/-- Whether a linear row is well formed: at most four forms, each with all coefficients in K. The builder refuses
otherwise. -/
def fits (l : List (Option (Lc R))) : Bool := decide (l.length ≤ 4) && l.all fun x => x.all (kv O)

/-- Records one linear row that packs up to four forms over K, form `p` times the basis element `y p`. It records nothing
if every form is absent, and it sets `bad` if the forms do not fit. -/
def linRow (l : List (Option (Lc R))) : M R Unit := modify fun s =>
  if l.all Option.isNone then s else
    { s with lin := (s.nL, joinAt O O.y l 0 []) :: s.lin, nL := s.nL + 1, bad := s.bad || !fits O l }

/-- Packs the pending forms into one linear row and empties the pending list. It records no row if no form is pending. -/
def flush : M R Unit := fun s => linRow O (s.pend.map some) { s with pend := [] }

/-- Requires the form `a` to vanish. The form waits in the pending list, and four pending forms make one linear row. -/
def zeroK (a : Lc R) : M R Unit := fun s =>
  let t := { s with pend := s.pend ++ [a] }
  if t.pend.length = 4 then flush O t else ((), t)

/-- Requires the forms `a` and `b` to be equal, by requiring their sum to vanish (addition is XOR). -/
def eqK (a b : Lc R) : M R Unit := zeroK O (add O a b)

/-- Takes a new free witness word and returns its variable. It increments the count of words. -/
def hintK : M R (Lc R) := fun s => (var O (wire s.words), { s with words := s.words + 1 })

/-- Records the plain row `a` times `b` equals `c`. -/
def assertMul (a b c : Lc R) : M R Unit := modify fun s =>
  { s with plain := (s.nP, a, b, c) :: s.plain, nP := s.nP + 1 }

/-- Records a grouped row: the sum over the pairs of their products equals `c`. It sets `bad` if there are more than 16
pairs. -/
def group (ab : List (Lc R × Lc R)) (c : Lc R) : M R Unit := modify fun s =>
  { s with grp := (s.nG, ab, c) :: s.grp, nG := s.nG + 1, bad := s.bad || decide (16 < ab.length) }

/-- Takes a fresh witness word `c` with `hintK` and records the product row `a` times `b` = `c`. It returns the form of
`c`. -/
def mulKK (a b : Lc R) : M R (Lc R) := do
  let c ← hintK O
  assertMul a b c
  pure c

/-- Records one product row that checks up to four forms `b` as bits. With v = sum over p of `O.y p` times form p, the row
states v times v = sum over p of `O.y p` squared times form p. An empty list makes no row, and `bad` is set unless
there are at most four forms, each with all coefficients in K. -/
def assertBits (b : List (Lc R)) : M R Unit :=
  if b.isEmpty then pure () else fun s =>
    let l := b.map some
    let v := joinAt O O.y l 0 []
    assertMul v v (joinAt O (fun p => O.y p * O.y p) l 0 []) { s with bad := s.bad || !fits O l }

/-- Takes the next free AND slot. It returns the slot's number `nand`, increments `nand` and adds the number to `ands`. -/
def andSlot : M R Nat := fun s => (s.nand, { s with nand := s.nand + 1, ands := s.nand :: s.ands })

/-- Opens a fresh AND slot `n` and ties its column 0 to `a` and its column 1 to `b` with pending linear rows. It returns
the variable of column 2, which item 6 of the constraint system makes equal to `a` AND `b`. -/
def and (a b : Lc R) : M R (Lc R) := do
  let n ← andSlot
  eqK O (var O (andCol n 0)) a
  eqK O (var O (andCol n 1)) b
  pure (var O (andCol n 2))

/-- The bitwise OR of the words `a` and `b`. It records one AND slot on `a` and `b` and returns the form `a` + `b` + n,
where n is the output of that slot. -/
def or (a b : Lc R) : M R (Lc R) := do
  let n ← and O a b
  pure (add O (add O a b) n)

/-- Runs `f` on each element of the list in order and collects the results. -/
def seq {ι α : Type} (f : ι → M R α) : List ι → M R (List α)
  | [] => pure []
  | i :: l => do
    let a ← f i
    let r ← seq f l
    pure (a :: r)

/-- Runs `f` on each element of the list in order, flushing the pending forms before each turn and after the last. So
forms of different turns never share a linear row. -/
def each {ι α : Type} (l : List ι) (f : ι → M R α) : M R (List α) := do
  let r ← seq (fun i => do flush O; f i) l
  flush O
  pure r

/-- Opens the next call instance of the permutation and returns its number. It records the number in `ran`. -/
def openUnit : M R Nat := fun s => (s.units, { s with units := s.units + 1, ran := s.units :: s.ran })

/-- The form that must vanish at rate lane `i` of call `id`. A lane past the end of `m` must be zero, a lane with no form
is free and gives no form, and a lane with form `v` must equal `v`. -/
def tie (id : Nat) (m : List (Option (Lc R))) (i : Nat) : Option (Lc R) :=
  match m[i]? with
  | none => some (var O (unitCol id i))
  | some none => none
  | some (some v) => some (add O (var O (unitCol id i)) v)

/-- The words that call `id` absorbs: the given form for a fixed lane, and the lane's own column for a free lane. -/
def absorbed (id : Nat) (m : List (Option (Lc R))) : List (Lc R) :=
  m.zipIdx.map fun x => x.1.getD (var O (unitCol id x.2))

/-- Opens one call instance, ties its input lanes and returns its number. Two linear rows set columns 16 to 23, the
capacity lanes 17 to 24, to `cap` 0 to 7. Up to four rows tie columns 0 to 15 to `m` through `tie`, four columns a
row, and a group of four free lanes makes no row. -/
def unitA (m : List (Option (Lc R))) (cap : Nat → Lc R) : M R Nat := do
  let id ← openUnit
  let _ ← seq (fun g => linRow O ((List.range 4).map fun p =>
    some (add O (var O (unitCol id (16 + (4 * g + p)))) (cap (4 * g + p))))) (List.range 2)
  let _ ← seq (fun g => linRow O ((List.range 4).map fun p => tie O id m (4 * g + p))) (List.range 4)
  pure id

/-- Flushes the pending forms if `b` holds, and does nothing otherwise. -/
def flushIf (b : Bool) : M R Unit := if b then flush O else pure ()

/-- Records the n + 1 calls of one hash on the given words, 16 words a call, and returns all absorbed words and the number
of the last call. The first call takes the given capacity, and each later call takes columns 56 to 63 of the call
before it, which hold output lanes 17 to 24. It flushes the pending forms before each call but the last, and before
and after the last call only if `loop` holds. -/
def calls (loop : Bool) : Nat → List (Option (Lc R)) → (Nat → Lc R) → M R (List (Lc R) × Nat)
  | 0, m, cap => do
    flushIf O loop
    let id ← unitA O m cap
    flushIf O loop
    pure (absorbed O id m, id)
  | n + 1, m, cap => do
    flush O
    let id ← unitA O (m.take 16) cap
    let r ← calls loop n (m.drop 16) fun l => var O (unitCol id (56 + l))
    pure (absorbed O id (m.take 16) ++ r.1, r.2)

/-- The capacity lanes of a hash's initial state, where index `l` stands for lane 17 + `l`. Indices 0 to 5 hold salt words
0 to 5, and index 7 holds salt word 6. Index 6 holds the constant `dom` times 2^16 plus `len` times 2^40, which is the
word for tag 0. -/
def firstCap (salt : Nat → Lc R) (dom len : Nat) (l : Nat) : Lc R :=
  if l < 6 then salt l else if l = 6 then const O (dom * 2 ^ 16 + len * 2 ^ 40) else salt 6

/-- Records the inner hash of the words `m` under the salt, the domain `dom` and the tag 0, with one call per 16 words and
at least one call. It returns the absorbed words and the digest, which is columns 49 onward of the last call (its
output lanes from 0). -/
def hashIn (salt : Nat → Lc R) (dom : Nat) (m : List (Option (Lc R))) :
    M R (List (Lc R) × (Nat → Lc R)) := do
  let n := (m.length - 1) / 16
  let r ← calls O (n != 0) n m (firstCap O salt dom m.length)
  pure (r.1, fun i => var O (unitCol r.2 (49 + i)))

/-- Records the climb along the digits `ds` of a shard's number, starting from the digest `cur`. For each digit `d` it
hashes a node of 14 free words under the domain 0x1e, and seven grouped rows require (d + 1) times left word i plus d
times right word i to equal word i of the current digest. It returns the words of each node and the last digest. -/
def climb (salt : Nat → Lc R) : List (Lc R) → (Nat → Lc R) → M R (List (List (Lc R)) × (Nat → Lc R))
  | [], cur => pure ([], cur)
  | d :: ds, cur => do
    let h ← hashIn O salt 0x1e (List.replicate 14 none)
    let _ ← seq (fun i => group [(add O d (const O 1), h.1.getD i []), (d, h.1.getD (7 + i) [])] (cur i))
      (List.range 7)
    let r ← climb salt ds h.2
    pure (h.1 :: r.1, r.2)

/-- The form `d` if `b` is true, and `d` + 1 otherwise. For a binary digit `d` in characteristic 2 and statement word 0
equal to 1, its value is 1 if the digit equals `b` and 0 otherwise. -/
def side (d : Lc R) (b : Bool) : Lc R := if b then d else add O d (const O 1)

/-- Multiplies the form `p` by one factor for each listed digit: the digit at position i gives its `side` for bit `l` + i
of `u`. Each product takes one new free word and one product row. It returns the last product, or `p` if the list is
empty. -/
def own (u : Nat) : List (Lc R) → Nat → Lc R → M R (Lc R)
  | [], _, p => pure p
  | d :: ds, l, p => do
    let q ← mulKK O p (side O d (u.testBit l))
    own u ds (l + 1) q

/-- The bitmap words `bits` of one inner proof as they count at shard number `u`. It multiplies each word by the product
over i of the `side` of digit i of `ds` for bit i of `u`, so for binary digits the words stay if `ds` spells the low
bits of `u` and vanish otherwise. With no digits it returns `bits` and records no row. -/
def placed (ds bits : List (Lc R)) (u : Nat) : M R (List (Lc R)) :=
  match ds with
  | [] => pure bits
  | d :: r => do
    let s ← own O u r 1 (side O d (u.testBit 0))
    seq (fun x => mulKK O s x) bits

/-- The sizes of an outer circuit. `height` is the height of the tree of shards, `words` the number of words of an inner
proof's bitmap, `k` the number of inner proofs, `coms` the number of words of `com`, `payload` the statement index
of the first word after the accumulator, and `pre` the constant words of a shard's descriptor before `com`. -/
structure Dims where
  (height words k coms payload : Nat)
  pre : List Nat

/-- Salt word `l` of the inner hash, which is statement word 16 + `l`. -/
def salt (l : Nat) : Lc R := var O (stmt (16 + l))

/-- The bitwise OR of the word `v` and all listed words. It applies `or` once for each listed word, in order, and returns
`v` for the empty list. -/
def union : List (Lc R) → Lc R → M R (Lc R)
  | [], v => pure v
  | x :: l, v => do
    let w ← or O v x
    union l w

end Aggregate.Iop.Fidelity
