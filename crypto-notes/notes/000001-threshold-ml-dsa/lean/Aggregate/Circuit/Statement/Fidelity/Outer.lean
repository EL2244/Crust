import Aggregate.Circuit.Statement.Fidelity.Recorder
/-! # The outer circuit's statement checks for one or four inner proofs

This module records, as rows over linear forms, part of the outer circuit that section 8 of specs/moraine-two-layer.md states. It
checks that statement word 1 is 65535, climbs each shard's descriptor to `top`, ties the shown words of each inner
proof to the statement, and hands all claims to the fold of claims. The inner verifier and the fold are parameters. It
also builds the point of the claim on each message table, as section 8 of specs/aggregate-proof-system.md places it. -/

namespace Aggregate.Iop.Fidelity

variable {R : Type} [Add R] [Mul R] (O : Ops R)

/-- A claim holds the linear forms of its point's coordinates and the linear form of its value. -/
abbrev Claim (R : Type) := List (Lc R) × Lc R

/-- The output of the inner verifier for one inner proof. `claims` holds its claims on the stacked tables, and `slot`,
`row` and `value` hold the slot point, row point and value of its claim on the message table. `rest` holds any other
data that a caller wants to keep. -/
structure Left (R β : Type) where
  claims : List (Claim R)
  (slot row : List (Lc R))
  value : Lc R
  rest : β

/-- The sizes of a point in the stack of tables. `mu` is the count of column coordinates, `m` the count of row
coordinates, and `lty` the count of bits of the table number. -/
structure Stack where
  (mu m lty : Nat)

/-- `resize l n` pads `l` with zero forms up to length `n`, or cuts it to its first `n` forms. -/
def resize (l : List (Lc R)) (n : Nat) : List (Lc R) := (l ++ List.replicate (n - l.length) []).take n

/-- `bitForms x n` lists the lowest `n` bits of `x`, lowest first, as constant forms: 1 for a set bit and the zero form
otherwise. -/
def bitForms (x n : Nat) : List (Lc R) :=
  (List.range n).map fun i => if x.testBit i then const O 1 else []

/-- The point of the claim on the message table of inner proof `c`, as section 8 of specs/aggregate-proof-system.md places
it. The column part is the two bits of `c`, then `slot`, then zeros up to `mu` coordinates. Then come `row` without
its coordinates 4 and 5, padded to `mu + m` coordinates in all, the selector (coordinates 4 and 5 of `row`) and the
table number 14 in `lty` bits. -/
def stackPoint (S : Stack) (slot row : List (Lc R)) (c : Nat) : List (Lc R) :=
  resize (resize (bitForms O c 2 ++ slot) S.mu ++ row.take 4 ++ row.drop 6) (S.mu + S.m) ++
    (row.drop 4).take 2 ++ bitForms O 14 S.lty

/-- Tests that `stackPoint` has room for its parts. It holds if `c < 4`, `slot` plus two bits fits in `mu` coordinates,
`row` has at least 6 coordinates and at most `m + 2`, and 14 fits in `lty` bits. -/
def pointFits (S : Stack) (slot row : List (Lc R)) (c : Nat) : Bool :=
  decide (c < 4 ∧ 2 + slot.length ≤ S.mu ∧ 6 ≤ row.length ∧ row.length - 2 ≤ S.m ∧ 14 < 2 ^ S.lty)

/-- `demand b` marks the recording as failed if `b` is false. The flag stays set once set. -/
def demand (b : Bool) : M R Unit := modify fun s => { s with bad := s.bad || !b }

/-- What the outer circuit holds of one inner proof. `hashed` holds the input words of the shard's descriptor hash (the
fixed prefix, then com), `digits` the binary digits of the shard number, `bits` the bitmap words and `digest` the
seven words of the message digest. `kids` holds the lists of child words that `climb` returns, `root` gives word i of
the top that the climb reaches, and `left` holds the output of the inner verifier. -/
structure InnerRows (R β : Type) where
  (hashed digits bits digest : List (Lc R))
  kids : List (List (Lc R))
  root : Nat → Lc R
  left : Left R β

variable {α β : Type}

/-- The words of one inner proof that the statement shows, in its order: the shard's digits, the bitmap words, then the
message digest. -/
def InnerRows.shown (l : InnerRows R β) : List (Lc R) := l.digits ++ l.bits ++ l.digest

/-- Records the work for inner proof `j`. It hashes the shard's descriptor under `salt` with domain 0x1d, from the
constants `D.pre` and `D.coms` free words of com, then climbs from it along `D.height` hinted digits. It takes
`D.words` bitmap words and the seven words of the message digest as hints, and runs `verify` on `j`, the message
digest, com and the bitmap. -/
def innerRows (D : Dims) (verify : Nat → (digest com bits : List (Lc R)) → M R (Left R β)) (j : Nat) :
    M R (InnerRows R β) := do
  let h ← hashIn O (salt O) 0x1d (D.pre.map (fun x => some (const O x)) ++ List.replicate D.coms none)
  let ds ← seq (fun _ => hintK O) (List.range D.height)
  let c ← climb O (salt O) ds h.2
  let bits ← seq (fun _ => hintK O) (List.range D.words)
  let dg ← seq (fun _ => hintK O) (List.range 7)
  let o ← verify j dg (h.1.drop D.pre.length) bits
  pure ⟨h.1, ds, bits, dg, c.1, c.2, o⟩

/-- The count of statement words that one inner proof shows. It adds the shard's digits (`height`), the bitmap words
(`words`) and the seven words of the message digest. -/
def Dims.shown (D : Dims) : Nat := D.height + D.words + 7

/-- The words that the fold of claims absorbs after the count of claims: the system's key (statement words 2 to 8), then
the message digest of each inner proof in turn. -/
def foldKey (ls : List (InnerRows R β)) : List (Lc R) :=
  (List.range 7).map (fun i => var O (stmt (2 + i))) ++ ls.flatMap (·.digest)

/-- The claims that enter the fold, inner proof by inner proof. Each inner proof gives its claims on the stacked tables,
then its claim on the message table at the point that `stackPoint` builds from its index. -/
def foldClaims (S : Stack) (ls : List (InnerRows R β)) : List (Claim R) :=
  ls.zipIdx.flatMap fun x =>
    x.1.left.claims ++ [(stackPoint O S x.1.left.slot x.1.left.row x.2, x.1.left.value)]

/-- Records the outer circuit for `D.k` inner proofs (section 8 of specs/moraine-two-layer.md), and runs `innerRows` for each of them. It
requires statement word 1 to be 65535, each climbed top to equal statement words 9 to 15, and the `D.k * D.shown`
statement words from `D.payload` on to equal the shown words in order. It marks failure unless `pointFits` holds for
every inner proof, runs `fold` on the constant 65535, `foldKey` and `foldClaims`, and ends with `flush`. -/
def outerRows (D : Dims) (S : Stack) (verify : Nat → (digest com bits : List (Lc R)) → M R (Left R β))
    (fold : Lc R → List (Lc R) → List (Claim R) → M R α) : M R (List (InnerRows R β) × α) := do
  eqK O (var O (stmt 1)) (const O 65535)
  let outs ← each O (List.range D.k) (innerRows O D verify)
  let _ ← each O outs fun l => seq (fun i => eqK O (var O (stmt (9 + i))) (l.root i)) (List.range 7)
  let _ ← each O (List.range (D.k * D.shown)) fun x =>
    eqK O (var O (stmt (D.payload + x)))
      (((outs.map InnerRows.shown).getD (x / D.shown) []).getD (x % D.shown) [])
  demand (outs.zipIdx.all fun x => pointFits S x.1.left.slot x.1.left.row x.2)
  let a ← fold (const O 65535) (foldKey O outs) (foldClaims O S outs)
  flush O
  pure (outs, a)

end Aggregate.Iop.Fidelity
