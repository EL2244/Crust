import Nunatak.Engine.Statement.Real
/-! # Plain facts of one batch

The proof that the engine realizes the ideal preprocessing rests on a list of deterministic facts about one batch. This file
states them, each as a claim with its proof apart.

* `Sizes`: the proofs of a batch are small enough for the engine's fixed sizes (at most 751,616 slots a lane, levels of at
  most 60 values, at most 250 draws of a stream), so the functions over the engine's field are those of the check, and a
  uniform stream of 512 draws is uniform on the draws that a proof reads.
* `Lanes`: the relations of a proof hold on its lane-major tables exactly when they hold at every coordinate of every item
  of the plan; the tables of both verifiers have one shape.
* `Bridge`: a signer's half in the exchange is the adder's bit, when the signer's earlier halves are honest.
* `Causal`: which openings each value of a signer reads.
* `Split` and `Mod`: an index splits into a low part and top bits, and the adder reads an index only through its low bits.
* `SameTables`, `SameCoins`, `SameTags` and `Restrict`: what a signer computes from the honest dealer's part is what the
  dealer computed.
* `DealerHolds` and `SignerHolds`: an honest party's relations hold.
* `Rounds`: relations that hold give the roundings.
* `Schedule`: the shape of a signer's next body reads shapes alone.

None of these claims reads a host or a choice of the adversary. -/
noncomputable section
namespace Nunatak.Engine.Facts
open Classical Finset Function Common Nunatak Nunatak.Protocol Nunatak.Engine
open Nunatak.Adder (Bit Local bit)

/-! ## Shapes and sizes -/

/-- A family of relations of a batch: for each side, item and coordinate, the relations of that coordinate in order, each as
one verifier's factors and linear part. -/
abbrev Family := (s : Side) → Fin cap → Fin s.coords → List (List Bit × Bit)

/-- The family has the shape `sh`: on side `s`, the relations of every coordinate have `sh s` products, in order. -/
def Family.Shaped (rel : Family) (sh : Side → List ℕ) : Prop := ∀ s k c, (rel s k c).map (·.1.length) = sh s

/-- The products of each relation of one coordinate in the dealer's proof on side `s`: two for each dealt carry, product of
the first digit and product of a binary step. -/
def dealerShape (s : Side) : List ℕ := List.replicate (s.n - 1 + Nunatak.Adder.firstCount 3 + (s.b - 3)) 2

/-- The products of each relation of one coordinate in a signer's proof on side `s`: seven for the first step, two for each
later binary step and three for each top place. -/
def signerShape (s : Side) : List ℕ := (2 ^ 3 - 1) :: List.replicate (s.b - 3 - 1) 2 ++ List.replicate (s.n - s.b) 3

/-- The products of each relation of a lane in a batch with `f` fresh nonces and `K` attempts, when every coordinate of side
`s` has relations with the products `sh s`: a lane holds 80 coordinates of each fresh nonce, then 96 of each attempt. -/
def laneShape (f K : ℕ) (sh : Side → List ℕ) : List ℕ :=
  (List.replicate (80 * f) (sh .nonce)).flatten ++ (List.replicate (96 * K) (sh .commit)).flatten

/-- The largest count of slots of a lane in a batch whose plan is well formed: 64 fresh nonces of 80 coordinates a lane
with 70 products each, and 64 attempts of 96 coordinates a lane with 64 products each, in the dealer's proof. -/
abbrev maxSlots : ℕ := 751616

/-- The first `n` draws of a stream of the engine, as a vector. -/
def firstDraws (F : Field₂) (n : ℕ) (st : Stream F) : Fin n → F.E := fun j => Check.Field.stream F st j

/-- **Sizes.**
1. The four families of the engine's proofs have the shapes above, whatever the parties' values: the dealer's relations as
   either signer holds them, and a signer's relations as the dealer and as the other signer hold them.
2. With at most 64 fresh nonces and 64 attempts, a lane of either kind of proof has at most `maxSlots` slots.
3. At most `maxSlots` slots give sizes of at most 30 at levels 1 to 4 (so the plan's nodes are nodes), at most 60 values a
   level and at most 250 draws of the first stream.
4. So the prover's message of a level and the first verifier's pair over the engine's field are those of the check on the
   stream's first draws: a level holds its values within its 128 places, and nothing reads a draw past the count.
5. The first draws of a uniform stream are uniform.
6. A point of the field is no node, and the nodes are distinct. -/
def Sizes : Prop :=
  (∀ (L : (s : Side) → Fin cap → Fin s.coords → Local s.n) (ε : Fin 2) (r e t : (s : Side) → Fin cap → Fin s.coords → ℕ → Bit),
    Family.Shaped (fun s k c => Engine.Adder.dealerRel₁ s.shape (L s k c)) dealerShape ∧
    Family.Shaped (fun s k c => Engine.Adder.dealerRel₂ s.shape (L s k c)) dealerShape ∧
    Family.Shaped (fun s k c => Engine.Adder.signerRel₁ s.shape ε (L s k c)) signerShape ∧
    Family.Shaped (fun s k c => Engine.Adder.signerRel₂ s.shape ε (r s k c) (e s k c) (t s k c)) signerShape) ∧
  (∀ f K : ℕ, f ≤ cap → K ≤ cap → (laneShape f K dealerShape).sum ≤ maxSlots ∧ (laneShape f K signerShape).sum ≤ maxSlots) ∧
  (∀ ns : ℕ, ns ≤ maxSlots → (∀ k ∈ Icc 1 4, Check.width ns k ≤ 30) ∧ Check.Fits ns ∧ (∀ k < 5, Check.count ns k ≤ 60) ∧
    Check.draws ns ≤ 250) ∧
  (∀ (F : Field₂) (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit) (w : ℕ → F.E) (st₁ : Stream F) (pv : F.E) (pts : Fin 5 → F.E),
    pr.sum ≤ maxSlots →
    (∀ i, Check.Field.vals F (Check.Field.level F pr u v l₁ l₂ w st₁ pv pts i) =
      Check.level (Check.Field.ofBit F) (Check.Field.nodes F) pr u v l₁ l₂ w
        (Check.streamOf (firstDraws F (Check.draws pr.sum) st₁)) pv pts i) ∧
    Check.Field.pair₁ F pr u l₁ w st₁ pts =
      Check.pair₁ (Check.Field.ofBit F) (Check.Field.nodes F) pr u l₁ w
        (Check.streamOf (firstDraws F (Check.draws pr.sum) st₁)) pts) ∧
  (∀ (F : Field₂) (ns : ℕ), ns ≤ maxSlots →
    (unif (Stream F)).map (firstDraws F (Check.draws ns)) = unif (Fin (Check.draws ns) → F.E)) ∧
  (∀ (F : Field₂) (x : F.Point), ¬ Check.IsNode (Check.Field.nodes F) x.1) ∧
  (∀ F : Field₂, Set.InjOn (Check.Field.nodes F) (Set.Iio (2 ^ 16)))

/-! ## Lanes -/

/-- The relations of a proof hold on the tables `t₁` of its first verifier and `t₂` of its second: `Check.Holds` with the
shape of `t₁`. -/
def HoldsOn (t₁ t₂ : List ℕ × (ℕ → Bit) × (ℕ → Bit)) : Prop := Check.Holds t₁.1 t₁.2.1 t₂.2.1 t₁.2.2 t₂.2.2

/-- **Lanes.**
1. The tables of a family with the shape `sh` have the lane shape of the plan's counts.
2. The relations of two families of one shape hold on their tables exactly when, at every coordinate of every item of the
   plan, the two lists of relations satisfy `Adder.Holds` one by one.
3. `FalseRel` is the negation of `HoldsOn`.
4. The tables read a family only at the plan's items. -/
def Lanes : Prop :=
  (∀ (rq : Request) (rel : Family) (sh : Side → List ℕ), rel.Shaped sh →
    (batchTables rq rel).1 = laneShape rq.plan.fresh rq.plan.attempts.length sh) ∧
  (∀ (rq : Request) (rel₁ rel₂ : Family) (sh : Side → List ℕ), rel₁.Shaped sh → rel₂.Shaped sh →
    (HoldsOn (batchTables rq rel₁) (batchTables rq rel₂) ↔
      ∀ (s : Side) (k : Fin cap), k.val < rq.plan.items s → ∀ c,
        List.Forall₂ Engine.Adder.Holds (rel₁ s k c) (rel₂ s k c))) ∧
  (∀ t₁ t₂ : List ℕ × (ℕ → Bit) × (ℕ → Bit), FalseRel t₁ t₂ ↔ ¬ HoldsOn t₁ t₂) ∧
  (∀ (rq : Request) (rel rel' : Family), (∀ (s : Side) (k : Fin cap), k.val < rq.plan.items s → rel s k = rel' s k) →
    batchTables rq rel = batchTables rq rel')

/-! ## The exchange and the adder -/

/-- **Bridge.** Let a signer's bits at the places from `w` to `p - 1` of one coordinate be its honest halves on the opened
bits `e`, where `e` is at each such place the sum of its bit `m` and the other signer's bit `t`. Then its share of the carry
into place `p`, and its half there, are those of the adder's signer that reads the other's bits `t`. And the output that a
signer reads from the opened bits is the adder's `outValue`. -/
def Bridge : Prop :=
  (∀ (S : Nunatak.Adder.Shape) (L : Local S.n) (r e m t : ℕ → Bit) (p : ℕ),
    (∀ q < p, S.w ≤ q → e q = m q + t q ∧ m q = halfAt S L r e q) →
    Engine.shareAt S L r e p = Engine.Adder.shareAt S L r t p ∧ halfAt S L r e p = Engine.Adder.sent S L r t p) ∧
  (∀ (S : Nunatak.Adder.Shape) (e : ℕ → Bit), S.b ≤ S.n → outputOf S e = Engine.Adder.outValue S e)

/-- **Causal.**
1. A signer's half of opening `o` reads the opened bits below `o` alone (on the commitment side, its `r` reads the roundings
   of the nonce side, which are the last three openings of that side, or the roundings kept of old nonces).
2. The tables of signer `j`'s relations that its second verifier holds read the request, the name, the matrix, seed `C`,
   the roundings kept of old nonces, signer `j`'s own halves below the count of openings, and the opened bits below the
   last opening: the relations read the opened bits only below the last place. So two views of a run that agree on these
   give the same tables.
3. A signer's local values, the tables of its own relations that its first verifier holds, and its tables of the dealer's
   relations read no opening. -/
def Causal : Prop :=
  (∀ (F : Field₂) (M : EtaMac) (I : Inputs F M) (P : Part F M) (st st' : RunState F M) (o : ℕ),
    (∀ o' < o, Inputs.opened st o' = Inputs.opened st' o') → I.myHalf P st o = I.myHalf P st' o) ∧
  (∀ (F : Field₂) (M : EtaMac) (I I' : Inputs F M) (st st' : RunState F M) (j : Signer),
    I.A = I'.A → I.rq = I'.rq → I.sid = I'.sid → I.seedC = I'.seedC → (∀ n, I.rq.plan.fresh ≤ n → I.gOld n = I'.gOld n) →
    (∀ o < I.total, (Inputs.halvesOf st (decide (j = I.me))).getD o 0 = (Inputs.halvesOf st' (decide (j = I'.me))).getD o 0) →
    (∀ o, o + 1 < I.total → Inputs.opened st o = Inputs.opened st' o) →
    I.secondTables st j = I'.secondTables st' j) ∧
  (∀ (F : Field₂) (M : EtaMac) (I : Inputs F M) (P : Part F M) (st st' : RunState F M),
    I.loc P st = I.loc P st' ∧ I.firstTables P st = I.firstTables P st' ∧ I.dealerTables P st = I.dealerTables P st')

/-! ## Indices -/

/-- The low part `x mod q` of a point of `ℤ/kq`. -/
def lowOf (k : ℕ) (x : ZMod (k * q)) : ℕ := x.val % q

/-- The top part `⌊x/q⌋` of a point of `ℤ/kq`. -/
def topOf (k : ℕ) (x : ZMod (k * q)) : ℕ := x.val / q

/-- **Split.** The index of a point `x = q α + ξ` of `ℤ/kq` at precision `b` is `⌊2^b ξ/q⌋ + 2^b α`, whose first term is below
`2^b`; and for `k = 8` and `k = 16`, `x ↦ (ξ, α)` is a bijection onto `[0, q) × [0, k)`. -/
def Split : Prop :=
  (∀ (k b : ℕ) (x : ZMod (k * q)), index k b x = 2 ^ b * lowOf k x / q + 2 ^ b * topOf k x ∧ 2 ^ b * lowOf k x / q < 2 ^ b) ∧
  ∀ k, k = 8 ∨ k = 16 → ∃ e : ZMod (k * q) ≃ Fin q × Fin k, ∀ x, ((e x).1 : ℕ) = lowOf k x ∧ ((e x).2 : ℕ) = topOf k x

/-- Two numbers have the same bits at the places below `n`. -/
def LowEq (n x y : ℕ) : Prop := ∀ i < n, bit x i = bit y i

/-- Two sets of a signer's local values that differ only in the bits of its index at places `n` and above. -/
def LocalLowEq {n : ℕ} (L L' : Local n) : Prop := (∀ i < n, L.own i = L'.own i) ∧ L.half = L'.half ∧ L.one = L'.one

/-- **Mod.** For a shape that the adder runs:
1. the dealer's halves read the two indices only through their bits below `n`;
2. the relations that the first verifiers hold, and a signer's halves and bits at places below `n`, read the signer's index
   only through its bits below `n`, and read `r` only below `n`;
3. the relations that a second verifier holds read `r` only below `n`;
4. two numbers agree below `n` exactly when they agree modulo `2^n`, and a number `lo + 2^b v` with `lo < 2^b` is modulo
   `2^n` the number `lo + 2^b (v mod 2^(n-b))`;
5. on the commitment side the index of piece `A` or `B`, with its `η`, agrees below place 18 with `lo' + 2^14 u`, where
   `lo'` is the low index of `X'` and `u = (α' + η) mod 16` for the top part `α'` of `X'`; and `η ↦ u` is a shift of `ℤ/16`. -/
def Mod : Prop :=
  (∀ (S : Nunatak.Adder.Shape) (iA iA' iB iB' : ℕ) (sA sB : Nunatak.Adder.Seed S.n), S.Ok →
    LowEq S.n iA iA' → LowEq S.n iB iB' → Engine.Adder.dealt S iA iB sA sB = Engine.Adder.dealt S iA' iB' sA sB) ∧
  (∀ (S : Nunatak.Adder.Shape) (L L' : Local S.n), S.Ok → LocalLowEq L L' →
    Engine.Adder.dealerRel₁ S L = Engine.Adder.dealerRel₁ S L' ∧ Engine.Adder.dealerRel₂ S L = Engine.Adder.dealerRel₂ S L' ∧
    (∀ ε, Engine.Adder.signerRel₁ S ε L = Engine.Adder.signerRel₁ S ε L') ∧
    ∀ (r r' e t : ℕ → Bit) (p : ℕ), p < S.n → (∀ i < S.n, r i = r' i) →
      halfAt S L r e p = halfAt S L' r' e p ∧ Engine.Adder.sent S L r t p = Engine.Adder.sent S L' r' t p) ∧
  (∀ (S : Nunatak.Adder.Shape) (ε : Fin 2) (r r' e t : ℕ → Bit), S.Ok → (∀ i < S.n, r i = r' i) →
    Engine.Adder.signerRel₂ S ε r e t = Engine.Adder.signerRel₂ S ε r' e t) ∧
  (∀ n x y : ℕ, LowEq n x y ↔ x % 2 ^ n = y % 2 ^ n) ∧
  (∀ lo b n v : ℕ, lo < 2 ^ b → b ≤ n → (lo + 2 ^ b * v) % 2 ^ n = lo + 2 ^ b * (v % 2 ^ (n - b))) ∧
  (∀ (A : Mat) (K : Piece) (g : Vec 5 (ZMod 8)) (x : NoncePiece) (P : AttemptPiece) (eta : Eta)
    (i : Fin (Side.coords .commit)), K ≠ 2 →
    LowEq 18 (commitIndex A K g x P eta i) (2 ^ 14 * lowOf 16 (commitPoint A K g x P i) / q +
      2 ^ 14 * ((topOf 16 (commitPoint A K g x P i) + (eta i).val) % 16))) ∧
  (∀ (α : ℕ) (η : ZMod 16), (α + η.val) % 16 = ((α : ZMod 16) + η).val)

/-! ## The honest dealer's part -/

section Dealer
variable {F : Field₂} {M : EtaMac}

/-- A signer's local values on one coordinate, from the seeds `sA` and `sB` of the batch and the halves `h` that `E₂` holds at
the dealt slots: `E₁`'s from seed `A`, and `E₂`'s from seed `B` and `h`. -/
def localWith (A : Mat) (rq : Request) (s : Sid) (sA sB : Sid → Seed F M) (h : (side : Side) → Halves side) (j : Signer)
    (side : Side) (k : Fin cap) (c : Fin side.coords) : Local side.n :=
  let d := dealerCoord A rq s sA sB side k c
  localOf side.n j (if j = 0 then d.1 else d.2.1) (if j = 0 then d.2.2.1 else d.2.2.2) (h side k c)

/-- The value that a program with no draw returns when each call `x` is answered by `o x`, or `none` if it draws. A program
whose calls all lie in a table returns this value for any `o` that extends the table. -/
def answerOf {Q : Type} {R : Q → Type} {α : Type} (o : (x : Q) → R x) : Prog Q R α → Option α
  | .ret a => some a
  | .draw _ _ => none
  | .ask x k => answerOf o (k (o x))
end Dealer

/-- **Same tables.**
1. A run's local values are `localWith` on its seed with the dealer and the dealt halves of its part (which `E₁` ignores).
2. The dealer's local values of the signers are `localWith` on its own dealt halves, at the plan's items.
3. So if `E₂`'s part holds the dealer's dealt halves at the plan's items, the run's tables of the dealer's relations are the
   dealer's tables for that signer, and the tables of its own relations are the dealer's. -/
def SameTables : Prop :=
  (∀ (F : Field₂) (M : EtaMac) (I : Inputs F M) (P : Part F M) (st : RunState F M) (sA sB : Sid → Seed F M),
    I.seedD = (if I.me = 0 then sA else sB) → I.loc P st = localWith I.A I.rq I.sid sA sB (Inputs.dealtIn P) I.me) ∧
  (∀ (F : Field₂) (M : EtaMac) (A : Mat) (rq : Request) (s : Sid) (sA sB : Sid → Seed F M) (j : Signer) (side : Side)
    (k : Fin cap) (c : Fin side.coords), k.val < rq.plan.items side →
    localAtDealer A rq s sA sB j side k c = localWith A rq s sA sB (dealtHalves A rq s sA sB) j side k c) ∧
  (∀ (F : Field₂) (M : EtaMac) (I : Inputs F M) (P : Part F M) (st : RunState F M) (sA sB : Sid → Seed F M),
    I.seedD = (if I.me = 0 then sA else sB) →
    (I.me = 1 → ∀ (side : Side) (k : Fin cap), k.val < I.rq.plan.items side →
      Inputs.dealtIn P side k = dealtHalves I.A I.rq I.sid sA sB side k) →
    I.dealerTables P st = batchTables I.rq (fun side k c => if I.me = 0
        then Engine.Adder.dealerRel₁ side.shape (localAtDealer I.A I.rq I.sid sA sB 0 side k c)
        else Engine.Adder.dealerRel₂ side.shape (localAtDealer I.A I.rq I.sid sA sB 1 side k c)) ∧
    I.firstTables P st = batchTables I.rq (fun side k c =>
      Engine.Adder.signerRel₁ side.shape I.me (localAtDealer I.A I.rq I.sid sA sB I.me side k c)))

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- **Restrict.**
1. Restriction to the plan is an additive projection, for both parts.
2. So the part that a run reads from a message restricted after its pad is the plain part restricted.
3. Under a uniform pad the message is uniform on the image of the restriction, whatever the plain part.
4. On the honest dealer's plain part for `E₂` the restriction keeps the dealt halves and the levels: the dealt halves are zero
   off the plan's items and off the dealt slots, each level is zero past its count, and the shape by which the restriction
   counts is that of the dealer's tables. -/
def Restrict : Prop :=
  (∀ (F : Field₂) (M : EtaMac) (rq : Request) (x y : PartOne F M),
    PartOne.restrict rq (x + y) = PartOne.restrict rq x + PartOne.restrict rq y ∧
    PartOne.restrict rq (x - y) = PartOne.restrict rq x - PartOne.restrict rq y ∧
    PartOne.restrict rq (PartOne.restrict rq x) = PartOne.restrict rq x) ∧
  (∀ (F : Field₂) (M : EtaMac) (rq : Request) (x y : PartTwo F M),
    PartTwo.restrict rq (x + y) = PartTwo.restrict rq x + PartTwo.restrict rq y ∧
    PartTwo.restrict rq (x - y) = PartTwo.restrict rq x - PartTwo.restrict rq y ∧
    PartTwo.restrict rq (PartTwo.restrict rq x) = PartTwo.restrict rq x) ∧
  (∀ (F : Field₂) (M : EtaMac) (rq : Request) (x pad : PartOne F M),
    PartOne.restrict rq (PartOne.restrict rq (PartOne.restrict rq (x + pad)) - pad) = PartOne.restrict rq x) ∧
  (∀ (F : Field₂) (M : EtaMac) (rq : Request) (x pad : PartTwo F M),
    PartTwo.restrict rq (PartTwo.restrict rq (PartTwo.restrict rq (x + pad)) - pad) = PartTwo.restrict rq x) ∧
  (∀ (F : Field₂) (M : EtaMac) (rq : Request) (x : PartOne F M),
    (unif (PartOne F M)).map (fun pad => PartOne.restrict rq (x + pad)) = (unif (PartOne F M)).map (PartOne.restrict rq)) ∧
  (∀ (F : Field₂) (M : EtaMac) (rq : Request) (x : PartTwo F M),
    (unif (PartTwo F M)).map (fun pad => PartTwo.restrict rq (x + pad)) = (unif (PartTwo F M)).map (PartTwo.restrict rq)) ∧
  (∀ (F : Field₂) (M : EtaMac) (A : Mat) (rq : Request) (s : Sid) (sA sB : Sid → Seed F M) (two : PartTwo F M),
    two.1 = (dealtHalves A rq s sA sB .nonce, dealtHalves A rq s sA sB .commit) →
    Inputs.dealtIn (Sum.inr (PartTwo.restrict rq two) : Part F M) = dealtHalves A rq s sA sB) ∧
  (∀ (F : Field₂) (M : EtaMac) (rq : Request) (two : PartTwo F M),
    (∀ (i : Fin 5) (p : Fin 128), Check.count (planShape rq).sum i ≤ p.val → two.2.1 i p = 0) →
    (PartTwo.restrict rq two).2.1 = two.2.1) ∧
  (∀ (F : Field₂) (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit) (w : ℕ → F.E) (st₁ : Stream F) (pv : F.E) (pts : Fin 5 → F.E)
    (i : Fin 5) (p : Fin 128), Check.count pr.sum i ≤ p.val → Check.Field.level F pr u v l₁ l₂ w st₁ pv pts i p = 0) ∧
  (∀ (rq : Request) (L : (s : Side) → Fin cap → Fin s.coords → Local s.n),
    (batchTables rq fun side k c => Engine.Adder.dealerRel₁ side.shape (L side k c)).1 = planShape rq ∧
    (batchTables rq fun side k c => Engine.Adder.dealerRel₂ side.shape (L side k c)).1 = planShape rq)

/-- **Same coins.** Whatever answers the calls get:
1. a signer that computes the coins of the dealer's proof from the dealer's digests makes the calls of the dealer's proof
   and gets its weights and points;
2. the dealer's digests are the digest of the dealt halves and the digests of its levels under the salt, and its levels are
   those of its final points;
3. `E₁` reads the digests from its part, and `E₂` computes the digests of the dealt halves and levels of its part under the salt
   of its seed. -/
def SameCoins : Prop :=
  (∀ (F : Field₂) (M : EtaMac) (o : (x : Call F M) → Call.Reply F M x) (I : Inputs F M) (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit)
    (st₁ : Stream F) (pv : F.E) (salt : B32) (g0 : B64) (lv : Fin 5 → LevelVals F) (gs : Fin 6 → B64) (pts : Fin 5 → F.E)
    (wt : ℕ → F.E),
    answerOf o (proveFS pr u v l₁ l₂ st₁ pv salt I.sid g0) = some (lv, gs, pts, wt) →
    answerOf o (I.dealerCoins gs) = some (wt, pts)) ∧
  (∀ (F : Field₂) (M : EtaMac) (o : (x : Call F M) → Call.Reply F M x) (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit)
    (st₁ : Stream F) (pv : F.E) (salt : B32) (s : Sid) (g0 : B64) (lv : Fin 5 → LevelVals F) (gs : Fin 6 → B64)
    (pts : Fin 5 → F.E) (wt : ℕ → F.E),
    answerOf o (proveFS pr u v l₁ l₂ st₁ pv salt s g0) = some (lv, gs, pts, wt) →
    gs 0 = g0 ∧ (∀ i : Fin 5, gs i.succ = o (.digest salt s (.level i (lv i)))) ∧
    (∀ i, lv i = Check.Field.level F pr u v l₁ l₂ wt st₁ pv pts i)) ∧
  (∀ (F : Field₂) (M : EtaMac) (o : (x : Call F M) → Call.Reply F M x) (I : Inputs F M) (p : PartOne F M),
    answerOf o (I.digests (.inl p)) = some p.1) ∧
  (∀ (F : Field₂) (M : EtaMac) (o : (x : Call F M) → Call.Reply F M x) (I : Inputs F M) (p : PartTwo F M),
    ∃ gs : Fin 6 → B64, answerOf o (I.digests (.inr p)) = some gs ∧
      gs 0 = o (.digest (I.seedD I.sid).salt I.sid (.dealt p.1)) ∧
      ∀ i : Fin 5, gs i.succ = o (.digest (I.seedD I.sid).salt I.sid (.level i (p.2.1 i))))

/-- **Same tags.**
1. `X'` of piece `A` or `B` of an attempt does not read the rounding `g`.
2. So a signer's tags on an attempt, as the honest dealer forms them, are the true tags on its values under any rounding.
3. Decoding undoes encoding: a coefficient below `q` fits in 24 bits.
4. So the tags that a run decodes from the honest dealer's plain part, restricted, are the dealer's tags on the plan's
   attempts, and zero past them. -/
def SameTags : Prop :=
  (∀ (A : Mat) (g g' : Vec 5 (ZMod 8)) (K : Piece) (x : NoncePiece) (P : AttemptPiece), K ≠ 2 →
    xi' A g K x P = xi' A g' K x P) ∧
  (∀ (F : Field₂) (M : EtaMac) (A : Mat) (rq : Request) (s : Sid) (own other : Sid → Seed F M) (i : Signer) (key : ModPair)
    (a : Fin cap) (g : Vec 5 (ZMod 8)),
    (signingTags A rq s own other (pieceOf i) key).2 a =
      attemptTags (other s).batchKey.1 ((other s).attemptKey a)
        (xi (noncePiece own s rq.plan (rq.plan.placeOf a)),
          xi' A g (pieceOf i) (noncePiece own s rq.plan (rq.plan.placeOf a)) ((own s).attempt a)) ((own s).eta a)) ∧
  (∀ x : Fq, decodeQ (encodeQ x) = some x) ∧
  (∀ t : Tag, decodeTag (encodeTag t) = some t) ∧
  (∀ (M : EtaMac) (t : AttemptTags M), decodeAttempt (encodeAttempt t) = some t) ∧
  (∀ (F : Field₂) (M : EtaMac) (rq : Request) (x : (Fin 6 → B64) × FinalPair F × (Fin 5 → F.E))
    (U : Fin 256 → Tag) (T : Fin cap → AttemptTags M),
    Part.tags F M (.inl (PartOne.restrict rq (x.1, x.2.1, x.2.2, fun k => encodeTag (U k), fun a => encodeAttempt (T a)))) =
      some (U, fun a => if a.val < rq.plan.attempts.length then T a else 0)) ∧
  (∀ (F : Field₂) (M : EtaMac) (rq : Request)
    (x : (Halves .nonce × Halves .commit) × (Fin 5 → LevelVals F) × FinalPair F × (Fin 5 → F.E))
    (U : Fin 256 → Tag) (T : Fin cap → AttemptTags M),
    Part.tags F M (.inr (PartTwo.restrict rq (x.1, x.2.1, x.2.2.1, x.2.2.2, fun k => encodeTag (U k),
      fun a => encodeAttempt (T a)))) =
      some (U, fun a => if a.val < rq.plan.attempts.length then T a else 0))

/-! ## Relations that hold -/

/-- **Dealer holds.** The honest dealer's relations hold, on the tables that it forms for each signer from the seeds. -/
def DealerHolds : Prop :=
  ∀ (F : Field₂) (M : EtaMac) (A : Mat) (rq : Request) (s : Sid) (sA sB : Sid → Seed F M),
    HoldsOn (batchTables rq fun side k c => Engine.Adder.dealerRel₁ side.shape (localAtDealer A rq s sA sB 0 side k c))
      (batchTables rq fun side k c => Engine.Adder.dealerRel₂ side.shape (localAtDealer A rq s sA sB 1 side k c))

/-- **Signer holds.** Let a run's own half of every opening be its honest half on its present state. Then its relations
hold on the tables that the dealer and the other signer form of them, as the run itself forms them, whatever the other
signer sent. -/
def SignerHolds : Prop :=
  ∀ (F : Field₂) (M : EtaMac) (I : Inputs F M) (P : Part F M) (st : RunState F M),
    (∀ o < I.total, (Inputs.halvesOf st true).getD o 0 = I.myHalf P st o) →
    HoldsOn (I.firstTables P st) (I.secondTables st I.me)

/-- **Rounds.** Take a run of either signer of a batch with a well-formed plan, the seeds `sA` and `sB` of the batch (the run's
seed with the dealer among them), the halves `h` that `E₂` holds at the dealt slots, and the run's roundings of old nonces
equal to the rounding of their pieces. If the dealer's relations hold between the signers' values, and each signer's
relations hold between its values and the run's view of the exchange, then each fresh nonce's rounding from the openings is
the rounding of its three pieces, and each attempt's `ŵ₁` from the openings is `w₁ + η_A + η_B` of its pieces. -/
def Rounds : Prop :=
  ∀ (F : Field₂) (M : EtaMac) (I : Inputs F M) (st : RunState F M) (sA sB : Sid → Seed F M) (h : (side : Side) → Halves side),
    I.rq.plan.Ok → I.seedD = (if I.me = 0 then sA else sB) →
    (∀ j, I.rq.plan.fresh ≤ j → j < I.rq.plan.nonces →
      I.gOld j = gOf fun K => noncePiece (![sA, sB, I.seedC] K) I.sid I.rq.plan j) →
    HoldsOn (batchTables I.rq fun side k c => Engine.Adder.dealerRel₁ side.shape (localWith I.A I.rq I.sid sA sB h 0 side k c))
      (batchTables I.rq fun side k c => Engine.Adder.dealerRel₂ side.shape (localWith I.A I.rq I.sid sA sB h 1 side k c)) →
    HoldsOn (batchTables I.rq fun side k c => Engine.Adder.signerRel₁ side.shape 0 (localWith I.A I.rq I.sid sA sB h 0 side k c))
      (I.secondTables st 0) →
    HoldsOn (batchTables I.rq fun side k c => Engine.Adder.signerRel₁ side.shape 1 (localWith I.A I.rq I.sid sA sB h 1 side k c))
      (I.secondTables st 1) →
    (∀ k : Fin cap, k.val < I.rq.plan.fresh → I.gFresh st k = gOf fun K => (![sA, sB, I.seedC] K I.sid).nonce k) ∧
    (∀ a : Fin cap, a.val < I.rq.plan.attempts.length →
      I.w1Hat st a = w1Of (x's I.A (fun K => noncePiece (![sA, sB, I.seedC] K) I.sid I.rq.plan (I.rq.plan.placeOf a))
          (fun K => maskImage I.A ((![sA, sB, I.seedC] K I.sid).attempt a))
          (fun K => dither'Of ((![sA, sB, I.seedC] K I.sid).attempt a))) +
        (sA I.sid).eta a + (sB I.sid).eta a)

/-! ## The schedule of bodies -/

/-- Every value that a program can return, whatever answers its calls get and whatever it draws, satisfies `P`. -/
def Always {Q : Type} {R : Q → Type} {α : Type} (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Always P (k b)
  | .ask _ k => ∀ r, Always P (k r)

/-- **Schedule.**
1. The shape of a signer's next body (which parts it holds, and how many halves) is a function of the count of openings and
   of the shapes of the bodies sent and received so far.
2. Once all of the other signer's halves are in, the next body completes the signer's own halves.
3. A property of every value that a program can return holds of its result under every host. -/
def Schedule : Prop :=
  (∀ (F : Field₂) (M : EtaMac) (I I' : Inputs F M) (P P' : Part F M) (st st' : RunState F M), I.total = I'.total →
    st.mine.map Body.shape = st'.mine.map Body.shape → st.theirs.map Body.shape = st'.theirs.map Body.shape →
    ∃ sh : Body F, Always (fun b => b.shape = sh) (I.nextBody P st) ∧ Always (fun b => b.shape = sh) (I'.nextBody P' st')) ∧
  (∀ (F : Field₂) (M : EtaMac) (I : Inputs F M) (P : Part F M) (st : RunState F M),
    (Inputs.halvesOf st false).length = I.total → (Inputs.halvesOf st true).length ≤ I.total →
    Always (fun b => (Inputs.halvesOf st true).length + b.halves.length = I.total) (I.nextBody P st)) ∧
  (∀ {Q σ α : Type} {R : Q → Type} (P : α → Prop) (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ),
    Always P p → ∀ r ∈ (lawWith h p s).support, P r.1)

end Nunatak.Engine.Facts
