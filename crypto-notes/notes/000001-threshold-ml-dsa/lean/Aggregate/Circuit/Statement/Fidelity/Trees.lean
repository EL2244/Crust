import Aggregate.Circuit.Statement.Fidelity.Gadgets
import Aggregate.Circuit.Statement.Fidelity.Transcript
/-! # Sumcheck rounds and product trees inside the circuit

This module records, as rows of the outer constraint system, the round forms of section 1 of specs/aggregate-inner-proof.md: Plain, Poly_d, EqR_d, EqDiff, End2,
End4, Dense and Bottom. A point is a function from the naturals to
linear combinations of wires, and a state pairs the running claim with its point. Each loop of rounds calls `flush`
before each round and once after the last. This `flush` acts on the row recorder and is not the Flush of the
transcript. The rows are those of the matrices in section 5 of specs/aggregate-proof-system.md. -/

namespace Aggregate.Iop.Fidelity.Tree

open Aggregate.Iop.Fidelity.Transcript

variable {R : Type} [Add R] [Mul R] (O : Ops R)

/-- A point is a function that maps each coordinate index to a linear combination of wires. Coordinates that are never set
hold whatever the builder gives them, often the empty combination, which is zero. -/
abbrev Pt (R : Type) := Nat → Lc R

/-- `ofList l` is the point whose coordinate k is entry k of `l`. Coordinates past the end of `l` are the empty
combination, which is zero. -/
def ofList (l : List (Lc R)) : Pt R := fun k => l.getD k []
/-- `toList n p` lists the first `n` coordinates of the point `p`, lowest first. -/
def toList (n : Nat) (p : Pt R) : List (Lc R) := (List.range n).map p

/-- `put p k v` is the point `p` with coordinate `k` replaced by `v`. -/
def put (p : Pt R) (k : Nat) (v : Lc R) : Pt R := fun i => if i = k then v else p i
/-- `cat m a b` is the concatenation a || b. Its first `m` coordinates come from `a`, and coordinate m + k is coordinate k
of `b`. -/
def cat (m : Nat) (a b : Pt R) : Pt R := fun k => if k < m then a k else b (k - m)
/-- `frm m p` drops the first `m` coordinates of `p`. Its coordinate k is coordinate m + k of `p`. -/
def frm (m : Nat) (p : Pt R) : Pt R := fun k => p (m + k)

/-- `halve v x` folds the table `v` at the challenge `x` and records one row for each disjoint pair of entries 2i and 2i +
1. Each pair (p0, p1) becomes p0 + x (p0 + p1). A missing second entry counts as zero. -/
def halve (v : List (Lc R)) (x : Lc R) : M R (List (Lc R)) :=
  seq (fun p => mulAdd O x (add O (p.getD 0 []) (p.getD 1 [])) (p.getD 0 [])) (chunks 2 v.length v)

/-- `mle v r` folds the table `v` by the coordinates of `r` in turn, lowest first, and returns the last entry left. If `v`
has at most 2^|r| entries, this is the multilinear extension at `r` of `v` filled with zeros. -/
def mle (v r : List (Lc R)) : M R (Lc R) := do
  let w ← turns (halve O) r v
  pure (w.getLastD [])

/-- `next claim a0 a1 b0 b1` hints a new wire o and returns it as the new claim. One group of rows, as in item 2 of the
constraint system, requires a0 b0 + a1 b1 = o + claim. -/
def next (claim a0 a1 b0 b1 : Lc R) : M R (Lc R) := do
  let o ← hintE O
  assertGroup O [a0, a1] [b0, b1] (add O o claim)
  pure o

/-- `rise r m` is the sum of m_i r^i over the entries of `m`. It is computed by Horner's rule from the last entry, with
one row for each step. -/
def rise (r : Lc R) (m : List (Lc R)) : M R (Lc R) :=
  turns (fun acc x => mulAdd O r acc x) m.dropLast.reverse (m.getLastD [])

/-- `empty` records a row whose three sides are all empty. It is a filler that keeps a round's rows in step with the rows
at a layer's end. -/
def empty : M R Unit := assertMul [] [] []

/-- `join4 m0 m1 mm x0 x1 x2 s` hints a new wire equal to x0 + m0 (x0 + x1) + m1 (x0 + x2) + mm s. One group of rows, as
in item 2 of the constraint system, fixes that wire. With mm = m0 m1 and s the sum of the four children, this is the
new claim of End4. -/
def join4 (m0 m1 mm x0 x1 x2 s : Lc R) : M R (Lc R) := do
  let o ← hintE O
  assertGroup O [m0, m1, mm] [add O x0 x1, add O x0 x2, s] (add O o x0)
  pure o

/-- `eqRound diff tau claim` reads m0 and m1, draws r, and returns the new claim with r. The new claim is claim + tau (m0
+ m1) + m0 r + m1 r^2 if `diff` is false (EqR_2), and claim + tau m0 + r (m0 + m1 + r m1) if `diff` is true (EqDiff).
It records one row for the factor of r, then a filler row, then one group of rows that fixes the new claim. -/
def eqRound (diff : Bool) (tau claim : Lc R) : T R (Lc R × Lc R) := do
  let m ← readEs O 2
  let r ← chal O
  let s := add O (m.getD 0 []) (m.getD 1 [])
  let t ← lift (mulAdd O r (m.getD 1 []) (if diff then s else m.getD 0 []))
  lift empty
  let c ← lift (next O claim tau r (if diff then m.getD 0 [] else s) t)
  pure (c, r)

/-- `layerEnd claim` is End2 inside the circuit. It reads a and b, draws mu, and records a row that requires a b = claim.
It returns the new claim a + mu (a + b) together with mu. -/
def layerEnd (claim : Lc R) : T R (Lc R × Lc R) := do
  let m ← readEs O 2
  let mu ← chal O
  let t ← lift (mulAdd O [] [] (add O (m.getD 0 []) (m.getD 1 [])))
  lift (assertMul (m.getD 0 []) (m.getD 1 []) claim)
  let c ← lift (next O (add O claim (m.getD 0 [])) (m.getD 0 []) mu (m.getD 1 []) t)
  pure (c, mu)

/-- `eqRoundD d pad tau claim` is the round EqR_d(tau). It reads c_1 to c_d, draws r, and returns claim + tau (c_1 + ... +
c_d) + sum c_i r^i together with r. If `pad` is true, it also records a filler row, as the rounds of arity 4 in a
product tree do. -/
def eqRoundD (d : Nat) (pad : Bool) (tau claim : Lc R) : T R (Lc R × Lc R) := do
  let m ← readEs O d
  let r ← chal O
  let t ← lift (rise O r m)
  lift (if pad then empty else pure ())
  let c ← lift (next O claim tau r (sum O m) t)
  pure (c, r)

/-- `plainRound claim` is the round Plain. It reads c0 and c2, draws y, and returns the new claim c0 + y (claim + c2 + y
c2) together with y. -/
def plainRound (claim : Lc R) : T R (Lc R × Lc R) := do
  let c0 ← readE O
  let c2 ← readE O
  let r ← chal O
  let c ← lift (nextClaim O claim c0 c2 r)
  pure (c, r)

/-- `polyRound d claim` is the round Poly_d. It reads c0, c2 to cd and draws y. It sets c1 = claim + c2 + ... + cd as a
linear combination, with no row, and returns sum c_i y^i by Horner's rule together with y. -/
def polyRound (d : Nat) (claim : Lc R) : T R (Lc R × Lc R) := do
  let m ← readEs O d
  let r ← chal O
  let co := m.getD 0 [] :: m.tail.foldl (add O) claim :: m.tail
  let c ← lift (turns (fun acc x => mulAdd O acc r x) co.dropLast.reverse (co.getLastD []))
  pure (c, r)

/-- `quadRows v m claim` records the rows of End4 on the children `v` and the draws `m`. It requires v_0 v_1 v_2 v_3 =
claim through three products. It returns the new claim, which is the sum over j of eq((m_0, m_1), j) v_j. -/
def quadRows (v m : List (Lc R)) (claim : Lc R) : M R (Lc R) := do
  let a ← mul O (v.getD 0 []) (v.getD 1 [])
  let b ← mul O (v.getD 2 []) (v.getD 3 [])
  let mm ← mul O (m.getD 0 []) (m.getD 1 [])
  assertMul a b claim
  join4 O (m.getD 0 []) (m.getD 1 []) mm (v.getD 0 []) (v.getD 1 []) (v.getD 2 []) (sum O v)

/-- `quadEnd claim` is End4 inside the circuit. It reads four children, draws two challenges, records the rows of
`quadRows`, and returns the new claim with the two draws. -/
def quadEnd (claim : Lc R) : T R (Lc R × List (Lc R)) := do
  let v ← readEs O 4
  let m ← chals O 2
  let o ← lift (quadRows O v m claim)
  pure (o, m)

/-- `along round ks st` runs `round` once for each coordinate k of `ks`, in list order, on coordinate k of the point and
the running claim. The round's draw then replaces coordinate k. It calls `flush` on the row recorder, not on the
transcript, before each round and not after the last. -/
def along (round : Lc R → Lc R → T R (Lc R × Lc R)) : List Nat → Lc R × Pt R → T R (Lc R × Pt R)
  | [], st => pure st
  | k :: ks, st => do
    lift (flush O)
    let o ← round (st.2 k) st.1
    along round ks (o.1, put st.2 k o.2)

/-- `closed p` runs `p`, then calls `flush` on the row recorder, and returns the result of `p`. It ends a loop of rounds
or of layers. The call of `flush` does not touch the transcript. -/
def closed {α : Type} (p : T R α) : T R α := do
  let a ← p
  lift (flush O)
  pure a

/-- `eqRoundsD d n st` runs EqR_d over coordinates 0 to n - 1 of the state's point, in rising order. Each draw replaces
its coordinate, and one flush follows the loop. -/
def eqRoundsD (d n : Nat) (st : Lc R × Pt R) : T R (Lc R × Pt R) :=
  closed O (along O (eqRoundD O d false) (List.range n) st)

/-- `plainRounds n claim` runs `n` Plain rounds from `claim`, with one flush after the loop. It returns the final claim
and a point whose coordinates 0 to n - 1 hold the draws in the order they were drawn. -/
def plainRounds (n : Nat) (claim : Lc R) : T R (Lc R × Pt R) :=
  closed O (along O (fun _ => plainRound O) (List.range n) (claim, fun _ => []))

/-- `layers h` is the schedule of a product tree of height `h`. It lists h mod 2 layers of arity 2 (entry 1), then floor(h
/ 2) layers of arity 4 (entry 2). Each entry is the count of coordinates that the layer adds to the position. -/
def layers (h : Nat) : List Nat := List.replicate (h % 2) 1 ++ List.replicate (h / 2) 2

/-- `layerCoords nr np` gives the order of the rounds within one layer of Dense. The order is row coordinates nr - 1 down
to 3, then the `np` position coordinates rising, which sit from `nr` on, then row coordinates 2, 1 and 0. -/
def layerCoords (nr np : Nat) : List Nat :=
  (List.range (nr - 3)).reverse.map (· + 3) ++ (List.range np).map (nr + ·) ++ [2, 1, 0]

/-- `shiftIn nr a pt y` puts the first `a` coordinates of `y` in front of the position part of `pt`. The row coordinates
below `nr` are kept, and the old position coordinates move up by `a`. This is pos = y || pos. -/
def shiftIn (nr a : Nat) (pt y : Pt R) : Pt R :=
  fun k => if k < nr then pt k else if k < nr + a then y (k - nr) else pt (k - a)

/-- `layer nr np a st` runs one layer of a product tree. For `a` = 1, it runs EqR_2 rounds in the order of `layerCoords`,
a flush, then End2, and puts the End2 draw in front of the position. Otherwise it runs EqR_4 rounds with filler rows,
a flush, then End4, and puts its two draws in front of the position. -/
def layer (nr np a : Nat) (st : Lc R × Pt R) : T R (Lc R × Pt R) :=
  if a = 1 then do
    let o ← along O (eqRound O false) (layerCoords nr np) st
    lift (flush O)
    let e ← layerEnd O o.1
    pure (e.1, shiftIn nr 1 o.2 fun _ => e.2)
  else do
    let o ← along O (eqRoundD O 4 true) (layerCoords nr np) st
    lift (flush O)
    let e ← quadEnd O o.1
    pure (e.1, shiftIn nr 2 o.2 (ofList e.2))

/-- `layersFrom nr as np st` runs the layers of the schedule `as` in turn from the state `st`. The count `np` of position
coordinates grows by each layer's entry. -/
def layersFrom (nr : Nat) : List Nat → Nat → Lc R × Pt R → T R (Lc R × Pt R)
  | [], _, st => pure st
  | a :: as, np, st => do
    let o ← layer O nr np a st
    layersFrom nr as (np + a) o

/-- `dense nr np h st` is Dense(h; row, pos) inside the circuit, with one flush at its end. The point holds the `nr` row
coordinates from 0 and the `np` position coordinates from `nr`. It takes the claim on the roots of the product trees
to a claim on their leaves. -/
def dense (nr np h : Nat) (st : Lc R × Pt R) : T R (Lc R × Pt R) :=
  closed O (layersFrom O nr (layers h) np st)

/-- `BotOut` holds the two claims that Bottom leaves. The bit claim has the points `row`, `word` and `bit` and the value
`value`. The table claim has the weights rb_0 to rb_3 in the first four coordinates of `rb`, the input position `tp`,
the point `rt` = nib || word, and the value `dv`. -/
structure BotOut (R : Type) where
  (row word bit : Pt R)
  value : Lc R
  (rb tp rt : Pt R)
  dv : Lc R

/-- `botRows rb x mu claim` records step 5 of Bottom after x_0 to x_3 are read. Each factor is f_b = 1 + rb_b + rb_b x_b.
The rows require mu (f_0 f_1 + f_2 f_3) = claim + f_0 f_1, where mu is the End2 draw. -/
def botRows (rb : Pt R) (x : List (Lc R)) (mu claim : Lc R) : M R Unit := do
  let f ← seq (fun b => mulAdd O (rb b) (x.getD b []) (compl O (rb b))) (List.range 4)
  let a ← mul O (f.getD 0 []) (f.getD 1 [])
  let b ← mul O (f.getD 2 []) (f.getD 3 [])
  assertMul mu (add O a b) (add O claim a)

/-- `bot nr w st` is Bottom(w; row, pos) inside the circuit, where the state's point holds the `nr` row coordinates and
then the position. It runs steps 1 to 6 of Bottom: w + 8 Plain rounds, the test mv dv = claim, two EqDiff passes
around End2, and the factor test. It then draws nu_0 and nu_1 and returns the bit claim and the table claim, with the
points assembled as that step prescribes. -/
def bot (nr w : Nat) (st : Lc R × Pt R) : T R (BotOut R) := do
  let o ← plainRounds O (w + 8) (compl O st.1)
  let r := o.2
  let nib : Pt R := fun k => if k < 3 then r (w + 5 + k) else r 4
  let word : Pt R := fun k => r (5 + k)
  let dv ← readE O
  let mv ← readE O
  lift (assertMul mv dv o.1)
  let k := nr + w + 4
  let g := nr - 3
  let m := nr + w - 5
  let p : Pt R := fun i =>
    if i < g then st.2 (3 + i) else if i < m then word (2 + (i - g))
    else if i < m + 4 then nib (i - m) else if i < m + 6 then word (i - (m + 4))
    else st.2 (i - (m + 6))
  let e0 ← lift (prod O ((List.range 4).map fun b => compl O (r b)))
  let a ← along O (eqRound O true) (List.range k) (add O mv e0, p)
  lift (flush O)
  let e ← layerEnd O a.1
  let c ← closed O (along O (eqRound O true) (List.range k) (e.1, a.2))
  let x ← readEs O 4
  lift (botRows O r x e.2 c.1)
  let nu ← chals O 2
  let value ← lift (mle O x nu)
  let q := c.2
  pure ⟨fun t => if t < 3 then q (m + 6 + t) else q (t - 3),
    fun t => if t < 2 then q (m + 4 + t) else q (g + (t - 2)),
    fun t => if t < 2 then ofList nu t else q (m + (t - 2)),
    value, r, fun t => st.2 (nr + t), fun t => if t < 4 then nib t else word (t - 4), dv⟩

/-- `tree4 nr np w st` runs Dense of height w + 4 - np, then Bottom with `w` word coordinates on its output. It returns
Bottom's two claims. -/
def tree4 (nr np w : Nat) (st : Lc R × Pt R) : T R (BotOut R) := do
  let l ← dense O nr np (w + 4 - np) st
  bot O nr w l

end Aggregate.Iop.Fidelity.Tree
