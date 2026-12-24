import GyreHelped.Engine.Statement.Shares
/-! # Dealing in helped Gyre's engine

The helpers of a batch need fresh random sharings and covers that no single helper knows, with no dealer that must be
trusted. Each helper *deals* some of each kind, every helper *takes* its points of all dealings, and a fixed linear map
*extracts* from the `M` dealings of one number `M - h` outputs that are uniform whatever the `h` corrupt dealers did. Key
generation deals the holders' keys and the helpers' blinds in two *forms* each, and in setting B each helper hands its points
to the holders under a fresh *mask*. This file writes all of these as functions of the pairs' *streams*, and states what
the proofs need of them.

**Streams.** Each ordered pair of parties shares a stream for each dealing: a function from places to `ℤ/q`. In the design a
stream is a pseudorandom function under the pair's key; in the game of the engine, a stream between two honest parties is an
entry of a uniform table that nobody else reads, and the adversary names the values of a stream with a corrupt end. A place
is a use with a number (`place`), and each kind of dealing has uses of its own: points of random sharings, points of covers
and pads in a batch; points of shares, of each level and pads for forms; points of masks and pads for masks. So several kinds
of dealing may share one stream, and the places that each reads are listed (`batchPlaces`, `formPlaces`, `maskPlaces`).

**Random sharings** (`randomPoly`). Dealer `i` takes the points of its random sharing number `u` at the `D₀ + 1` helpers that
follow it from its streams with them (`seeded`), puts the polynomial of degree at most `D₀` through them, and sends each
other helper its point under a pad. **Covers** (`coverPoly`) have degree below `M` and are zero at every lane: the points at
the helpers outside `i, …, i + κ - 1` (`solved`) come from streams, and the polynomial through them and through zero at the
lanes gives the other `κ`, which the dealer sends under pads. A helper sends nothing to itself and keeps its own points.

**Taking and extraction.** A receiver's point of a dealing is the stream's value if it is seeded (or outside `solved`), and
otherwise the value that reached it less the pad: whatever the coordinator delivered (`takenRandom`, `takenCover`). Output
`o` of dealing number `u` is `∑ᵢ (i + 1)^o pᵢ,ᵤ` for `o < M - h`, and the outputs are read in order of `u`, then `o`
(`extract`, `tape`, `covers`). Since any `M - h` columns of this Vandermonde map are independent, the outputs are uniform
whatever the corrupt dealers send.

**Forms and levels** (key generation, `sharePoly`, `levelPoly`). A dealer with a list of values `v` gives each helper its point of
a *share*, of degree `h` with `v c` at 0, and for each level `κ'` of a *level*, of degree `κ' + h - 1` with `v c` at the first `κ'`
lanes. A holder of setting B deals its key `Kᵢ` and a helper its blind, each by its coordinates over `ℤ/q`; in setting A a party
deals `Kᵢ` followed by its blind as one list. The `h` helpers of `formSeeds` take their points from streams, which fixes both
polynomials, and the dealer sends the others their points under pads.

**Masks** (setting B, `maskPoly`). Helper `a` hands each value `w` that it holds to the holders as `w - μ(0)`, and sends holder
`j` the point `μ(j + 1)` of a mask `μ` of degree `T - 1`, under a pad unless `j` takes it from a stream. A holder's share is
`∑ₐ λₐ (wₐ - μₐ(0) + μₐ(j + 1))` with the weights `λₐ` at 0 over all `M` helpers (`holderShare`).

**Hand-off sums** (`handoffSent`, `handoffHeld`). A sender sends its point less its streams with the signers, and a signer
holds, for each lane, the sum of its streams from the senders weighted as the senders' points are at that lane. These are
`Handoff.message` and `Handoff.signerShare` (`HandoffTie`), whose laws `GyreHelped.Handoff` states.

**What is stated.** Honest dealings fit their degrees and forms (`DealtFits`, `TapesFit`, `FormsFit`), `lift` has its degree, its
zeros and its lanes (`Lift`), and the holders' shares of setting B fit degree `T - 1` (`HolderShares`). *Moves*: a change of
the extracted sharings by polynomials of degree at most `D₀` that vanish at the corrupt helpers, and of the covers by vectors
that vanish there and have zero lanes, is a shift of the streams between honest helpers, additive in the change and at
the places that the dealing reads, that keeps every value that an honest helper sends, whatever was delivered (`Moves`).
For forms (`FormMoves`) and masks (`MaskMoves`) there is a fixed shift for each change, and additivity is not stated. *Absorb*:
any change of what the helpers hold that is zero at the corrupt ones is such a change of a sharing, with the lanes of the
change, plus such a change of a cover (`Absorb`).

**Where the model differs from the implementation.** It follows `proofs/gyre-helped.md`, which deals several levels, each at places
of its own, where the implementation has one. The implementation draws the points of each use from a stream of its own and
reads the pads in order, which is the same table under another naming of places. A delivery that is too short is read here as
zeros, where the implementation refuses it; and with `M = 1` a dealer is its own seed. Neither gives the adversary anything:
what a receiver takes is the same function of what reached it and of its streams. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

namespace Deal

/-- The modulus `q` is prime, so `ℤ/q` is a field. -/
instance primeQ : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩

/-! ## Places of a stream -/

/-- What a place of a stream is for. -/
inductive Use
  /-- Points of random sharings, of covers, and pads on sent points, in a batch. -/
  | random | cover | pad
  /-- Points of shares, and of the level with `κ'` lanes, and pads on sent points of forms, in key generation. -/
  | share | level (κ' : ℕ) | formPad
  /-- Points of masks, and pads on sent points of masks, in setting B. -/
  | mask | maskPad
/-- Distinct numbers for the uses. -/
def Use.tag : Use → ℕ
  | .random => 0 | .cover => 1 | .pad => 2 | .share => 3 | .formPad => 4 | .mask => 5 | .maskPad => 6 | .level κ' => κ' + 7
/-- Place number `p` of use `u`. Distinct uses and numbers give distinct places. -/
def place (u : Use) (p : ℕ) : ℕ := Nat.pair u.tag p

/-- The streams of one take among `M` helpers: `st i j x` is place `x` of the stream from dealer `i` to receiver `j`. -/
abbrev Streams (M : ℕ) := Fin M → Fin M → ℕ → Fq

/-- The `n` members of `Fin m` from `start` on, cyclically: `start mod m`, `start + 1 mod m`, and so on. -/
def within (m start n : ℕ) : Finset (Fin m) := {b | (b.val + m - start % m) % m < n}

/-- The polynomial of degree below `#C' + k` that is zero at the helpers `C'` and takes the values `ℓ` at the first `k` lanes.
With `h` helpers `C'` and the `κ` lanes of a batch it has degree at most `D₀`; with one lane, at 0, it is the share of degree `h`
with `ℓ 0` at 0 that is zero on `C'`. -/
def lift {M k : ℕ} (C' : Finset (Fin M)) (ℓ : Fin k → Fq) : Fq[X] :=
  Lagrange.interpolate (C'.disjSum univ) (Sum.elim helperPt lanePt) (Sum.elim 0 ℓ)

/-! ## Random sharings and covers -/

variable (g : Geometry)

/-- How many random sharings and covers a take extracts. -/
structure Count where (random cover : ℕ)
/-- The dealings that each helper makes so that `n` values can be extracted: `⌈n/(M - h)⌉`. -/
def dealings (n : ℕ) : ℕ := (n + (g.M - g.h) - 1) / (g.M - g.h)
/-- The `D₀ + 1` helpers after dealer `i`, which take their points of its random sharings from streams. -/
def seeded (i : Fin g.M) : Finset (Fin g.M) := within g.M (i.val + 1) (g.D₀ + 1)
/-- Dealer `i` and the `κ - 1` helpers after it, whose points of its covers are solved from the others. -/
def solved (i : Fin g.M) : Finset (Fin g.M) := within g.M i.val g.κ
/-- The points of helpers and lanes. -/
def node : Fin g.M ⊕ Fin g.κ → Fq := Sum.elim helperPt lanePt
/-- The places of a stream that a take with counts `c` reads. -/
def batchPlaces (c : Count) : Finset ℕ :=
  (range (dealings g c.random)).image (place .random) ∪ (range (dealings g c.cover)).image (place .cover) ∪
    (range (dealings g c.random + dealings g c.cover)).image (place .pad)

/-- Dealer `i`'s random sharing number `u`: the polynomial of degree at most `D₀` through the points that its seeded helpers
take from streams. -/
def randomPoly (st : Streams g.M) (i : Fin g.M) (u : ℕ) : Fq[X] :=
  Lagrange.interpolate (seeded g i) helperPt fun j => st i j (place .random u)
/-- Dealer `i`'s cover number `u`: the polynomial of degree below `M` that takes the streams' points at the helpers outside
`solved i` and zero at every lane. -/
def coverPoly (st : Streams g.M) (i : Fin g.M) (u : ℕ) : Fq[X] :=
  Lagrange.interpolate ((univ \ solved g i).disjSum univ) (node g) (Sum.elim (fun j => st i j (place .cover u)) 0)
/-- What dealer `i` sends receiver `j`: its points of its random sharings if `j` is not seeded, then of its covers if `j` is
solved, the value number `x` under the pad at place `x`. Nothing to itself. -/
def sent (c : Count) (st : Streams g.M) (i j : Fin g.M) : List Fq :=
  if i = j then [] else
  ((if j ∈ seeded g i then [] else (List.range (dealings g c.random)).map fun u => (randomPoly g st i u).eval (helperPt j)) ++
    (if j ∈ solved g i then (List.range (dealings g c.cover)).map fun u => (coverPoly g st i u).eval (helperPt j) else [])).mapIdx
    fun x v => v + st i j (place .pad x)
/-- Receiver `j`'s point of dealer `i`'s random sharing number `u`, from the values `got` that reached it from `i`: its own
point, a stream's value if it is seeded, or the value less its pad. -/
def takenRandom (st : Streams g.M) (i j : Fin g.M) (got : List Fq) (u : ℕ) : Fq :=
  if i = j then (randomPoly g st i u).eval (helperPt j)
  else if j ∈ seeded g i then st i j (place .random u)
  else got.getD u 0 - st i j (place .pad u)
/-- Receiver `j`'s point of dealer `i`'s cover number `u`: its own point, the value less its pad if it is solved (after the
values of random sharings, if any), or else a stream's value. -/
def takenCover (c : Count) (st : Streams g.M) (i j : Fin g.M) (got : List Fq) (u : ℕ) : Fq :=
  if i = j then (coverPoly g st i u).eval (helperPt j)
  else if j ∈ solved g i then
    got.getD ((if j ∈ seeded g i then 0 else dealings g c.random) + u) 0 -
      st i j (place .pad ((if j ∈ seeded g i then 0 else dealings g c.random) + u))
  else st i j (place .cover u)
/-- The extraction: output `x` is `∑ᵢ (i + 1)^o pᵢ,ᵤ` with `u = x / (M - h)` and `o = x mod (M - h)`. -/
def extract (pts : Fin g.M → ℕ → Fq) (x : ℕ) : Fq := ∑ i, helperPt i ^ (x % (g.M - g.h)) * pts i (x / (g.M - g.h))
/-- Receiver `j`'s random sharings of a take, from the values `got i` that reached it from each dealer `i`. -/
def tape (st : Streams g.M) (got : Fin g.M → List Fq) (j : Fin g.M) : ℕ → Fq :=
  extract g fun i => takenRandom g st i j (got i)
/-- Receiver `j`'s covers of a take. -/
def covers (c : Count) (st : Streams g.M) (got : Fin g.M → List Fq) (j : Fin g.M) : ℕ → Fq :=
  extract g fun i => takenCover g c st i j (got i)

/-! ## Forms and levels -/

variable {M : ℕ}
/-- The `h` helpers that take a dealer's points of its forms from streams: from helper `a + 1` on for helper `a`, and from
helper `i mod M` on for holder `i` of setting B. -/
def formSeeds (M h start : ℕ) : Finset (Fin M) := within M start h
/-- A form: the share, or the level with `κ'` lanes. -/
inductive Form | share | level (κ' : ℕ)
  deriving DecidableEq
/-- The use of the points of a form. -/
def Form.use : Form → Use | .share => .share | .level κ' => .level κ'
/-- The forms of a dealing in the order in which they are sent: the share, then the levels of the list. -/
def forms (levels : List ℕ) : List Form := .share :: levels.map .level
/-- The share of value number `c` of a dealer with values `v`: the polynomial of degree at most `h` (for `h` seeds `S`) with
`v c` at 0 and the streams' points at the seeds. `st b` is the dealer's stream with helper `b`. -/
def sharePoly (S : Finset (Fin M)) (v : ℕ → Fq) (st : Fin M → ℕ → Fq) (c : ℕ) : Fq[X] :=
  Lagrange.interpolate (insertNone S) (fun o => o.elim 0 helperPt) fun o => o.elim (v c) fun b => st b (place .share c)
/-- The level with `κ'` lanes of value number `c`: the polynomial of degree at most `κ' + h - 1` with `v c` at the first `κ'`
lanes and the streams' points at the seeds. -/
def levelPoly (κ' : ℕ) (S : Finset (Fin M)) (v : ℕ → Fq) (st : Fin M → ℕ → Fq) (c : ℕ) : Fq[X] :=
  Lagrange.interpolate ((univ : Finset (Fin κ')).disjSum S) (Sum.elim lanePt helperPt)
    (Sum.elim (fun _ => v c) fun b => st b (place (.level κ') c))
/-- The polynomial of a form of value `c`. -/
def formPoly (S : Finset (Fin M)) (v : ℕ → Fq) (st : Fin M → ℕ → Fq) (c : ℕ) : Form → Fq[X]
  | .share => sharePoly S v st c
  | .level κ' => levelPoly κ' S v st c
/-- Where the point of form `f` of value `c` stands in what a dealer sends. -/
def formIndex (levels : List ℕ) (c : ℕ) (f : Form) : ℕ := c * (levels.length + 1) + (forms levels).idxOf f
/-- What a dealer of `n` values sends helper `b`: for each value, its forms in order, the value number `x` of the list under the
pad at place `x`. Nothing to a seed, nor to the dealer itself (`self`, for a helper). -/
def formSent (levels : List ℕ) (S : Finset (Fin M)) (self : Option (Fin M)) (n : ℕ) (v : ℕ → Fq) (st : Fin M → ℕ → Fq)
    (b : Fin M) : List Fq :=
  if b ∈ S ∨ self = some b then [] else
  ((List.range n).flatMap fun c => (forms levels).map fun f => (formPoly S v st c f).eval (helperPt b)).mapIdx
    fun x y => y + st b (place .formPad x)
/-- Helper `b`'s point of form `f` of value `c`, from the values `got` that reached it: its own point, a stream's value if it is a
seed, or the value less its pad. -/
def formTaken (levels : List ℕ) (S : Finset (Fin M)) (self : Option (Fin M)) (v : ℕ → Fq) (st : Fin M → ℕ → Fq)
    (b : Fin M) (got : List Fq) (c : ℕ) (f : Form) : Fq :=
  if self = some b then (formPoly S v st c f).eval (helperPt b)
  else if b ∈ S then st b (place f.use c)
  else got.getD (formIndex levels c f) 0 - st b (place .formPad (formIndex levels c f))
/-- The places of a stream that a dealing of `n` values in forms reads. -/
def formPlaces (levels : List ℕ) (n : ℕ) : Finset ℕ :=
  ((range n ×ˢ (forms levels).toFinset).image fun p => place p.2.use p.1) ∪
    (range (n * (levels.length + 1))).image (place .formPad)

/-! ## Masks of setting B -/

variable {N : ℕ}
/-- The `T` holders from holder `a mod N` on, which take helper `a`'s points of its masks from streams. -/
def maskSeeds (N T a : ℕ) : Finset (Fin N) := within N a T
/-- The mask of value number `v`: the polynomial of degree below `T` through the points that the `T` seeds take from streams.
`st j` is the helper's stream with holder `j`. -/
def maskPoly (S : Finset (Fin N)) (st : Fin N → ℕ → Fq) (v : ℕ) : Fq[X] :=
  Lagrange.interpolate S helperPt fun j => st j (place .mask v)
/-- The values `w` that a helper holds, less its masks at 0: what it sends every holder. -/
def masked (S : Finset (Fin N)) (st : Fin N → ℕ → Fq) (w : ℕ → Fq) (v : ℕ) : Fq := w v - (maskPoly S st v).eval 0
/-- The points of the masks of `n` values that a helper sends holder `j`, under pads; nothing to a seed. -/
def maskSent (S : Finset (Fin N)) (st : Fin N → ℕ → Fq) (n : ℕ) (j : Fin N) : List Fq :=
  if j ∈ S then [] else (List.range n).map fun v => (maskPoly S st v).eval (helperPt j) + st j (place .maskPad v)
/-- Holder `j`'s point of a helper's mask of value `v`: a stream's value if it is a seed, or the value less its pad. -/
def maskTaken (S : Finset (Fin N)) (st : Fin N → ℕ → Fq) (j : Fin N) (got : List Fq) (v : ℕ) : Fq :=
  if j ∈ S then st j (place .mask v) else got.getD v 0 - st j (place .maskPad v)
/-- Holder `j`'s share of value `v`: `∑ₐ λₐ (yₐ + mₐ)`, where `yₐ` is what helper `a` sent every holder, `mₐ` the holder's point of
its mask, and `λₐ` the weight at 0 over all `M` helpers. -/
def holderShare (y m : Fin M → ℕ → Fq) (v : ℕ) : Fq := ∑ a, helperWeight univ a 0 * (y a v + m a v)
/-- The places of a stream that the masks of `n` values read. -/
def maskPlaces (n : ℕ) : Finset ℕ := (range n).image (place .mask) ∪ (range n).image (place .maskPad)

/-! ## Hand-off sums -/

/-- What a sender sends of its point `w`: `w` less its streams `r` with the signers `S`. -/
def handoffSent {V : Type} [AddCommGroup V] (S : Finset (Fin N)) (w : V) (r : Fin N → V) : V := w - ∑ j ∈ S, r j
/-- What a signer holds of lane `s`: its streams `r a` from the senders `H'`, weighted as their points are at the lane. -/
def handoffHeld {V : Type} [AddCommGroup V] [Module Fq V] {κ : ℕ} (H' : Finset (Fin M)) (r : Fin M → V) (s : Fin κ) : V :=
  ∑ a ∈ H', helperWeight H' a (lanePt s) • r a

/-! ## Claims -/

/-- **Lift.** For at most 1,024 helpers and lanes, `lift C' ℓ` has degree below `#C' + k`, is zero at the helpers `C'`, and takes
the values `ℓ` at the first `k` lanes. -/
def Lift : Prop := ∀ (M k : ℕ) (C' : Finset (Fin M)) (ℓ : Fin k → Fq), M ≤ 1024 → k ≤ 1024 →
  (lift C' ℓ).natDegree ≤ #C' + k - 1 ∧ (∀ j ∈ C', (lift C' ℓ).eval (helperPt j) = 0) ∧ ∀ s, (lift C' ℓ).eval (lanePt s) = ℓ s
/-- **Honest dealings fit.** When dealer `i`'s values reach each receiver as sent, the receivers' points of each of its random
sharings lie on its `randomPoly`, of degree at most `D₀`, and those of each of its covers on its `coverPoly`, of degree below
`M` and zero at every lane. -/
def DealtFits : Prop := ∀ (g : Geometry) (c : Count) (st : Streams g.M) (i : Fin g.M), g.Ok →
  (∀ u < dealings g c.random, ∀ j, takenRandom g st i j (sent g c st i j) u = (randomPoly g st i u).eval (helperPt j)) ∧
  (∀ u < dealings g c.cover, ∀ j, takenCover g c st i j (sent g c st i j) u = (coverPoly g st i u).eval (helperPt j)) ∧
  (∀ u, (randomPoly g st i u).natDegree ≤ g.D₀) ∧
  ∀ u, (coverPoly g st i u).natDegree < g.M ∧ toLanes g.κ (coverPoly g st i u) = 0
/-- **Tapes fit.** When every dealer's values reach every receiver as sent, each extracted random sharing fits degree `D₀`, and
each extracted cover has zero lanes. -/
def TapesFit : Prop := ∀ (g : Geometry) (c : Count) (st : Streams g.M), g.Ok →
  (∀ x < (g.M - g.h) * dealings g c.random, FitsOn univ g.D₀ fun j => tape g st (fun i => sent g c st i j) j x) ∧
  ∀ x < (g.M - g.h) * dealings g c.cover, throughLanes g.κ univ (fun j => covers g c st (fun i => sent g c st i j) j x) = 0
/-- **Moves.** A shift of the streams between honest helpers, at the places that the take reads and additive in the change
`Δ`, realizes any change `Δ` that moves each extracted random sharing by a polynomial of degree at most `D₀` that is zero at the
corrupt helpers `Ch`, and each extracted cover by a vector that is zero on `Ch` and has zero lanes: every value that an honest
dealer sends stays, and every honest receiver's random sharings and covers, as many as the take's count, move by `Δ` at its
point, whatever reached it. -/
def Moves : Prop := ∀ (g : Geometry) (c : Count) (Ch : Finset (Fin g.M)), g.Ok → #Ch ≤ g.h →
  ∃ δ : ((ℕ → Fq[X]) × (ℕ → Fin g.M → Fq)) →+ Streams g.M, ∀ Δ : (ℕ → Fq[X]) × (ℕ → Fin g.M → Fq),
    (∀ i j x, i ∈ Ch ∨ j ∈ Ch ∨ x ∉ batchPlaces g c → δ Δ i j x = 0) ∧
    ((∀ x, (Δ.1 x).natDegree ≤ g.D₀ ∧ ∀ j ∈ Ch, (Δ.1 x).eval (helperPt j) = 0) →
      (∀ x, (∀ j ∈ Ch, Δ.2 x j = 0) ∧ throughLanes g.κ univ (Δ.2 x) = 0) → ∀ st : Streams g.M,
      (∀ i j, i ∉ Ch → sent g c (st + δ Δ) i j = sent g c st i j) ∧
      ∀ (got : Fin g.M → List Fq) j, j ∉ Ch →
        (∀ x < (g.M - g.h) * dealings g c.random, tape g (st + δ Δ) got j x = tape g st got j x + (Δ.1 x).eval (helperPt j)) ∧
        ∀ x < (g.M - g.h) * dealings g c.cover, covers g c (st + δ Δ) got j x = covers g c st got j x + Δ.2 x j)
/-- **Absorb.** With `h` helpers `C'` that include the corrupt ones, any vector `G` over all helpers that is zero at the corrupt
ones is the points of `lift C'` of its lanes (through all `M` helpers), a polynomial of degree at most `D₀` that is zero on `C'`,
plus a vector that is zero at the corrupt helpers and has zero lanes. So a change `G` of what the helpers hold in a show is
taken by the show's random sharing, with the lanes of `G`, and its cover. -/
def Absorb : Prop := ∀ (g : Geometry) (Ch C' : Finset (Fin g.M)), g.Ok → Ch ⊆ C' → #C' = g.h → ∀ G : Fin g.M → Fq,
  (∀ j ∈ Ch, G j = 0) →
  (lift C' (throughLanes g.κ univ G)).natDegree ≤ g.D₀ ∧ (∀ j ∈ C', (lift C' (throughLanes g.κ univ G)).eval (helperPt j) = 0) ∧
    toLanes g.κ (lift C' (throughLanes g.κ univ G)) = throughLanes g.κ univ G ∧
    (∀ j ∈ Ch, (G - toHelpers g.M (lift C' (throughLanes g.κ univ G))) j = 0) ∧
    throughLanes g.κ univ (G - toHelpers g.M (lift C' (throughLanes g.κ univ G))) = 0
/-- **Forms fit.** For `h` seeds among `M ≤ 1024` helpers and levels of 1 to `M` lanes: the share has degree at most `h` with
`v c` at 0, and each level degree at most `κ' + h - 1` with `v c` at its first `κ'` lanes; and when a dealer's values reach each
helper as sent, each helper takes its points of each form of each dealt value. -/
def FormsFit : Prop := ∀ (M h n : ℕ) (levels : List ℕ) (S : Finset (Fin M)) (self : Option (Fin M)) (v : ℕ → Fq)
    (st : Fin M → ℕ → Fq) (c : ℕ), M ≤ 1024 → #S = h → (∀ κ' ∈ levels, 1 ≤ κ' ∧ κ' ≤ M) →
  (sharePoly S v st c).natDegree ≤ h ∧ (sharePoly S v st c).eval 0 = v c ∧
  (∀ κ' ∈ levels, (levelPoly κ' S v st c).natDegree ≤ κ' + h - 1 ∧ ∀ s : Fin κ', (levelPoly κ' S v st c).eval (lanePt s) = v c) ∧
  ∀ b, c < n → ∀ f ∈ forms levels, formTaken levels S self v st b (formSent levels S self n v st b) c f =
    (formPoly S v st c f).eval (helperPt b)
/-- **Form moves.** Let an honest dealer's value `c` move by `δ c`, its share by a polynomial `P c` of degree at most `h` with
`δ c` at 0, and its level with `κ'` lanes by `P' κ' c` of degree at most `κ' + h - 1` with `δ c` at its first `κ'` lanes, all zero
at the corrupt helpers `Ch`. Then a fixed shift of its streams with honest helpers, at the places that the dealing reads, keeps
every value that it sends, and moves each honest helper's points of its forms of each dealt value by these polynomials,
whatever reached it. -/
def FormMoves : Prop := ∀ (M h n : ℕ) (levels : List ℕ) (S : Finset (Fin M)) (self : Option (Fin M)) (Ch : Finset (Fin M))
    (δ : ℕ → Fq) (P : ℕ → Fq[X]) (P' : ℕ → ℕ → Fq[X]), M ≤ 1024 → #S = h → (∀ κ' ∈ levels, 1 ≤ κ' ∧ κ' ≤ M) →
    (∀ c, (P c).natDegree ≤ h ∧ (P c).eval 0 = δ c ∧ ∀ b ∈ Ch, (P c).eval (helperPt b) = 0) →
    (∀ κ' ∈ levels, ∀ c, (P' κ' c).natDegree ≤ κ' + h - 1 ∧ (∀ s : Fin κ', (P' κ' c).eval (lanePt s) = δ c) ∧
      ∀ b ∈ Ch, (P' κ' c).eval (helperPt b) = 0) →
  ∃ σ : Fin M → ℕ → Fq, (∀ b x, b ∈ Ch ∨ x ∉ formPlaces levels n → σ b x = 0) ∧ ∀ (v : ℕ → Fq) (st : Fin M → ℕ → Fq),
    (∀ b, formSent levels S self n (v + δ) (st + σ) b = formSent levels S self n v st b) ∧
    ∀ b ∉ Ch, ∀ (got : List Fq), ∀ c < n, ∀ f ∈ forms levels,
      formTaken levels S self (v + δ) (st + σ) b got c f = formTaken levels S self v st b got c f +
        (match f with | .share => P c | .level κ' => P' κ' c).eval (helperPt b)
/-- **Holder shares** (setting B). For `T ≥ 1` seeds among `N ≤ 1024` holders: when each helper's masks reach the holders as
sent, the holders' shares of value `v` lie on a polynomial of degree below `T` whose value at 0 is that of the helpers' values `w`
through all `M` helpers. -/
def HolderShares : Prop := ∀ (M N T n : ℕ) (S : Fin M → Finset (Fin N)) (st : Fin M → Fin N → ℕ → Fq) (w : Fin M → ℕ → Fq),
  1 ≤ T → N ≤ 1024 → (∀ a, #(S a) = T) → ∀ v < n, ∃ Q : Fq[X], Q.natDegree < T ∧
    Q.eval 0 = ∑ a, helperWeight univ a 0 * w a v ∧
    ∀ j, holderShare (fun a => masked (S a) (st a) (w a)) (fun a => maskTaken (S a) (st a) j (maskSent (S a) (st a) n j)) v =
      Q.eval (helperPt j)
/-- **Mask moves** (setting B). Let an honest helper's mask of value `v` move by `Q v`, of degree below `T` and zero at the
corrupt holders `Cs`, and its value `w v` by `Q v` at 0. Then a fixed shift of its streams with honest holders, at the places
that the masks read, keeps all that it sends, and moves each honest holder's point of the mask by `Q v`, whatever reached
it. -/
def MaskMoves : Prop := ∀ (N T n : ℕ) (S : Finset (Fin N)) (Cs : Finset (Fin N)) (Q : ℕ → Fq[X]), N ≤ 1024 → #S = T →
    (∀ v, (Q v).natDegree < T ∧ ∀ j ∈ Cs, (Q v).eval (helperPt j) = 0) →
  ∃ σ : Fin N → ℕ → Fq, (∀ j x, j ∈ Cs ∨ x ∉ maskPlaces n → σ j x = 0) ∧ ∀ (st : Fin N → ℕ → Fq) (w : ℕ → Fq),
    (∀ v < n, masked S (st + σ) (w + fun v => (Q v).eval 0) v = masked S st w v) ∧
    (∀ j, maskSent S (st + σ) n j = maskSent S st n j) ∧
    ∀ j ∉ Cs, ∀ (got : List Fq), ∀ v < n, maskTaken S (st + σ) j got v = maskTaken S st j got v + (Q v).eval (helperPt j)
/-- **The hand-off sums are the hand-off's.** With the points of helpers and lanes as those of `GyreHelped.Handoff`, and the
`T` signers `S` numbered by `e`, what a sender sends is `Handoff.message` and what a signer holds is `Handoff.signerShare`, whose
laws that file states. -/
def HandoffTie : Prop := ∀ (M κ N T : ℕ) (P : Handoff.Points M κ), P.helper = helperPt → P.lane = lanePt →
  ∀ (S : Finset (Fin N)) (e : Fin T ≃ S) (H' : Finset (Fin M)) (w : Fin M → Fq) (r : Fin M → Fin N → Fq),
    (∀ a, handoffSent S (w a) (r a) = Handoff.message w (fun a t => r a (e t)) a) ∧
    ∀ (t : Fin T) (s : Fin κ), handoffHeld H' (fun a => r a (e t)) s = Handoff.signerShare P H' (fun a t => r a (e t)) t s
end Deal
end GyreHelped.Engine
