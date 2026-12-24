import Nunatak.Engine.Statement.Adder
import Nunatak.Engine.Statement.CheckField
/-! # One batch of preprocessing: the dealer's message and the signers' exchange

This file holds what the three parties compute in one batch (specs/nunatak.md, section 4): the dealer's one message
(Algorithm 6) and the exchange of the two signers (Algorithms 5 and 7), with the adder of `Statement.Adder` on each
coordinate and the check of section 5 (`Check`) on the relations of each sender (`Adder.dealerRel₁` and its kin).

Each batch has its roles, and in it the pieces `A`, `B`, `C` and seeds are those of `Statement.Basic`. The dealer keeps
nothing: its message is a function of the request, its two seeds and the oracles. A signer runs the exchange of one request
once, from its two seeds, its pieces of the old nonces that the plan names, and their roundings `g`, which it kept. -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit Local bit)

variable (F : Field₂) (M : EtaMac)

/-! ## Oracles -/
/-- A bound on the count of relations of a lane (at most 375,808 at the plan's limits), for the length of the weights. -/
abbrev relCap : ℕ := 2 ^ 24
/-- The weights of a proof, one for each relation of a lane (zero-padded in use). -/
abbrev Weights := Fin relCap → F.E
/-- What a digest of the dealer's proof reads: the dealt halves, or the number and values of one level. -/
inductive DigestIn | dealt (h : Halves .nonce × Halves .commit) | level (i : Fin 5) (v : LevelVals F)
/-- A plain body of the signers' exchange (Algorithm 7), each part present or not: in the sender's first body, the last
point of the dealer's proof and the sender's final pair of it; the sender's halves of its next openings, in order; a coin
of the receiver's own proof with the dealer's tag on it; a level of the sender's own proof; and the sender's end. -/
structure Body where
  (first : Option (F.E × FinalPair F)) (halves : List (Opening .commit)) (coin : Option (F.E × F.E))
  (level : Option (LevelVals F)) (fin : Option B32)
/-- What a MAC reads: a padded part of the dealer's message; a signer's end with the transcript before it; a message of
signing, on which no party calls the MAC, since signing's link is ideal (`Statement.Wire`'s `toLink` calls it on one such input, so that the engine notes the forger's key). -/
inductive MacIn
  | one (x : PartOne F M) | two (x : PartTwo F M)
  | fin (i : Signer) (T : List B64 × List (Body F))
  | sign (a : ℕ) (msg : Bytes) (step : ℕ) (body : List ℕ)
/-- The oracles of the engine: the name of a request (SHA3-512), a coin of the dealer's proof (`H'`, which gives the weights
at its first call and a point at each later one; each call after the first reads the digests so far and the earlier coins, the
first call's first weight among them, as the code's chain does), the weights of a signer's proof (`Weights`), a
digest (`Digest` under a salt, of the batch's name and the data) and a MAC. -/
inductive Call
  | sid (rq : Request) | coin (s : Sid) (gs : List B64) (cs : List F.E) | weights (sd : F.E) | digest (salt : B32) (s : Sid) (x : DigestIn F)
  | mac (k : B32) (x : MacIn F M)
/-- The answers of the oracles. -/
abbrev Call.Reply : Call F M → Type
  | .sid .. => Sid | .coin .. => Weights F × F.Point | .weights .. => Weights F | .digest .. => B64 | .mac .. => B32

/-! ## Pieces and indices -/
section Pieces
variable {F M}
/-- A number below `cap` as an index. -/
def toCap (j : ℕ) : Fin cap := ⟨j % cap, Nat.mod_lt _ (by norm_num)⟩
/-- Where place `j` of a plan lies: a fresh nonce of this batch (`none`), or an old nonce, by its batch and place. -/
def Plan.oldAt (p : Plan) (j : ℕ) : Option (Sid × Fin cap) := if j < p.fresh then none else p.old[j - p.fresh]?
/-- The place of the nonce of attempt `a`. -/
def Plan.placeOf (p : Plan) (a : ℕ) : ℕ := p.attempts.getD a 0
/-- The piece, under one pair key, of the nonce at place `j` of the plan of batch `s`, where `seed s'` is that key's seed
of batch `s'`. An old nonce is expanded again from its own batch. -/
def noncePiece (seed : Sid → Seed F M) (s : Sid) (p : Plan) (j : ℕ) : NoncePiece :=
  match p.oldAt j with | none => (seed s).nonce (toCap j) | some (s', n) => (seed s').nonce n
/-- The index on the nonce side of a nonce piece, at precision 16. -/
def nonceIndex (x : NoncePiece) (i : Fin (Side.coords .nonce)) : ℕ := index 8 16 (x i)
/-- `X'` of one piece of an attempt, in `ℤ/16q`, where `g` is the rounding of its nonce (read for piece `C` alone). -/
def commitPoint (A : Mat) (K : Piece) (g : Vec 5 (ZMod 8)) (x : NoncePiece) (P : AttemptPiece) : Vec 6 (ZMod (16 * q)) :=
  x'Of K (wOf A K g x (maskImage A P)) (dither'Of P)
/-- The index on the commitment side of one piece of an attempt: the index of `X'` at precision 14, and for pieces `A` and
`B` the value `η` added to its top four bits. -/
def commitIndex (A : Mat) (K : Piece) (g : Vec 5 (ZMod 8)) (x : NoncePiece) (P : AttemptPiece) (eta : Eta)
    (i : Fin (Side.coords .commit)) : ℕ :=
  index 16 14 (commitPoint A K g x P i) + if K = 2 then 0 else 2 ^ 14 * (eta i).val
/-- The local values of a signer on one coordinate: the bits of its index that it shares with the dealer, its halves (for
`E₁` from seed `A`; for `E₂` the dealer's halves at dealt slots and its halves of masks from seed `B`), and `one`. -/
def localOf (n : ℕ) (i : Signer) (own : ℕ) (seedHalf dealt : Adder.Seed n) : Local n :=
  if i = 0 then Engine.Adder.local₁ own seedHalf else Engine.Adder.local₂ own seedHalf dealt
/-- The dealer's halves for `E₂` on one coordinate (Algorithm 4), from the indices of `A` and `B` and the halves of seeds
`A` and `B`: Algorithm 4 as `Engine.Adder.dealt` has it. -/
def dealtOf (S : Adder.Shape) (iA iB : ℕ) (sA sB : Adder.Seed S.n) : Adder.Seed S.n := Engine.Adder.dealt S iA iB sA sB

/-! ## Lanes -/
/-- The relations of one lane `x`: those of each coordinate `c ≡ x` (mod 16) of the nonce side, for `f` items, then of the
commitment side, for `K` items, each coordinate's relations in order. A relation is its factors held by one verifier and its
linear part. -/
def lane (nonce : ℕ → List (List Bit × Bit)) (f : ℕ) (commit : ℕ → List (List Bit × Bit)) (K x : ℕ) :
    List (List Bit × Bit) :=
  ((List.range (f * Side.coords .nonce)).filter (· % 16 = x)).flatMap nonce ++
    ((List.range (K * Side.coords .commit)).filter (· % 16 = x)).flatMap commit
/-- Lane-major tables of one verifier, from its relations in each lane: the shape (products of each relation, read off lane
0), the factors (slot `s` of lane `x` at `x ns + s`) and the linear parts (relation `j` of lane `x` at `x nr + j`). -/
def tablesOf (L : ℕ → List (List Bit × Bit)) : List ℕ × (ℕ → Bit) × (ℕ → Bit) :=
  let pr := (L 0).map (·.1.length)
  (pr, fun p => ((L (p / pr.sum)).flatMap (·.1)).getD (p % pr.sum) 0,
    fun p => ((L (p / pr.length)).map (·.2)).getD (p % pr.length) 0)
/-- A count of the plan (fresh nonces or attempts, at most 64) as an index of a pad. -/
def toCount (n : ℕ) : Fin 65 := ⟨min n 64, by omega⟩
/-- A coordinate number of a side as an item and a coordinate. -/
def split (s : Side) (c : ℕ) : Fin cap × Fin s.coords := (toCap (c / s.coords), ⟨c % s.coords, Nat.mod_lt _ (by cases s <;> norm_num)⟩)
end Pieces

/-! ## The dealer's message -/
section Dealer
variable {F M}
/-- A call of the engine's oracles. -/
abbrev Ask (F : Field₂) (M : EtaMac) := Prog (Call F M) (Call.Reply F M)
/-- One call. -/
def ask' (x : Call F M) : Ask F M (Call.Reply F M x) := call x
/-- The five values of a signer's coins that its verifier shows: the seed of the weights, then the points 1 to 4. The fifth
point is never shown. -/
def shown (c : Coins F) : Fin 5 → F.E := fun k => if k = 0 then c.1 else (c.2 ⟨k.val - 1, by omega⟩).1
/-- The dealer's tags on the shown coins, `Δ x_k + β_k`. -/
def coinTags (κ : CoinKeys F) (c : Coins F) : Fin 5 → F.E := fun k => κ.1 * shown c k + κ.2 k
/-- The points of a coin as values. -/
def points (c : Coins F) : Fin 5 → F.E := fun k => (c.2 k).1
/-- The dealer's proof under Fiat-Shamir (section 5, Coins; Algorithm 6, step 3): the values of its five levels, the
digests `g₀, …, g₅`, the points and the weights, where `g₀` is the digest of the dealt halves, the weights come from
`H'(sid, g₀)` and `h` is the first of them (the first 32 bytes of that output, in the code), `g_i` is the digest of level `i` under the salt, and point `i` comes from `H'` on `g₀`, `h`, `g₁`, and each
earlier point followed by the next digest (the chain `x_{i+1} = x_i ‖ ρ_i ‖ g_{i+1}`). -/
def proveFS (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit) (st₁ : Stream F) (pv : F.E) (salt : B32) (s : Sid) (g0 : B64) :
    Ask F M ((Fin 5 → LevelVals F) × (Fin 6 → B64) × (Fin 5 → F.E) × (ℕ → F.E)) := do
  let first ← ask' (.coin s [g0] [])
  let w := first.1; let h := w ⟨0, by norm_num⟩
  let wt : ℕ → F.E := fun j => if hj : j < relCap then w ⟨j, hj⟩ else 0
  let lv (pts : Fin 5 → F.E) (i : Fin 5) := Check.Field.level F pr u v l₁ l₂ wt st₁ pv pts i
  let p0 : Fin 5 → F.E := fun _ => 0
  let v1 := lv p0 0; let g1 ← ask' (.digest salt s (.level 0 v1))
  let r1 := (← ask' (.coin s [g0, g1] [h])).2.1; let p1 := update p0 0 r1
  let v2 := lv p1 1; let g2 ← ask' (.digest salt s (.level 1 v2))
  let r2 := (← ask' (.coin s [g0, g1, g2] [h, r1])).2.1; let p2 := update p1 1 r2
  let v3 := lv p2 2; let g3 ← ask' (.digest salt s (.level 2 v3))
  let r3 := (← ask' (.coin s [g0, g1, g2, g3] [h, r1, r2])).2.1; let p3 := update p2 2 r3
  let v4 := lv p3 3; let g4 ← ask' (.digest salt s (.level 3 v4))
  let r4 := (← ask' (.coin s [g0, g1, g2, g3, g4] [h, r1, r2, r3])).2.1; let p4 := update p3 3 r4
  let v5 := lv p4 4; let g5 ← ask' (.digest salt s (.level 4 v5))
  let r5 := (← ask' (.coin s [g0, g1, g2, g3, g4, g5] [h, r1, r2, r3, r4])).2.1
  pure (![v1, v2, v3, v4, v5], ![g0, g1, g2, g3, g4, g5], update p4 4 r5, wt)
/-- The weights of a signer's proof from the seed of its coins. -/
def weightsOf (sd : F.E) : Ask F M (ℕ → F.E) := do
  let w ← ask' (.weights sd)
  pure fun j => if h : j < relCap then w ⟨j, h⟩ else 0

/-- What the dealer reads on each coordinate of a batch, side by side: the indices of `A` and `B` and the halves of seeds
`A` and `B`. On the commitment side the dealer needs no rounding, since pieces `A` and `B` of `W` do not read it. -/
def dealerCoord (A : Mat) (rq : Request) (s : Sid) (seedA seedB : Sid → Seed F M) :
    (side : Side) → Fin cap → Fin side.coords → ℕ × ℕ × Adder.Seed side.n × Adder.Seed side.n
  | .nonce, k, i => (nonceIndex ((seedA s).nonce k) i, nonceIndex ((seedB s).nonce k) i,
      (seedA s).halves .nonce k i, (seedB s).halvesB .nonce k i)
  | .commit, a, i =>
    let j := rq.plan.placeOf a
    (commitIndex A 0 0 (noncePiece seedA s rq.plan j) ((seedA s).attempt a) ((seedA s).eta a) i,
     commitIndex A 1 0 (noncePiece seedB s rq.plan j) ((seedB s).attempt a) ((seedB s).eta a) i,
     (seedA s).halves .commit a i, (seedB s).halvesB .commit a i)
/-- The count of items of a side in a plan: fresh nonces, or attempts. -/
def Plan.items (p : Plan) : Side → ℕ | .nonce => p.fresh | .commit => p.attempts.length
/-- The dealer's halves for `E₂` on both sides, zero past the items of the plan. -/
def dealtHalves (A : Mat) (rq : Request) (s : Sid) (seedA seedB : Sid → Seed F M) : (side : Side) → Halves side :=
  fun side k i => if k.val < rq.plan.items side then
    let d := dealerCoord A rq s seedA seedB side k i; dealtOf side.shape d.1 d.2.1 d.2.2.1 d.2.2.2 else 0
/-- Signer `j`'s local values on one coordinate, as the dealer forms them. -/
def localAtDealer (A : Mat) (rq : Request) (s : Sid) (seedA seedB : Sid → Seed F M) (j : Signer) (side : Side)
    (k : Fin cap) (i : Fin side.coords) : Local side.n :=
  let d := dealerCoord A rq s seedA seedB side k i
  localOf side.n j (if j = 0 then d.1 else d.2.1) (if j = 0 then d.2.2.1 else d.2.2.2)
    (dealtOf side.shape d.1 d.2.1 d.2.2.1 d.2.2.2)
/-- The tables of one verifier from a relation function on each side's coordinates. -/
def batchTables (rq : Request) (rel : (side : Side) → Fin cap → Fin side.coords → List (List Bit × Bit)) :
    List ℕ × (ℕ → Bit) × (ℕ → Bit) :=
  tablesOf (lane (fun c => let x := split .nonce c; rel .nonce x.1 x.2) rq.plan.fresh
    (fun c => let x := split .commit c; rel .commit x.1 x.2) rq.plan.attempts.length)
/-- Signer `i`'s tags for signing, under the keys of the seed of the dealer and the other signer: key tags on its piece
`key` of the key, and for each attempt the tags on its `(ξ, ξ')` and `η`. -/
def signingTags (A : Mat) (rq : Request) (s : Sid) (own other : Sid → Seed F M) (K : Piece) (key : ModPair) :
    (Fin 256 → Tag) × (Fin cap → AttemptTags M) :=
  (keyTags (other s).batchKey key, fun a =>
    let x := noncePiece own s rq.plan (rq.plan.placeOf a)
    attemptTags (other s).batchKey.1 ((other s).attemptKey a) (xi x, xi' A 0 K x ((own s).attempt a)) ((own s).eta a))
/-- The shape of a batch's relations: the products of each relation of a lane, which read no value. -/
def planShape (rq : Request) : List ℕ :=
  (batchTables rq fun s _ _ => Engine.Adder.dealerRel₁ s.shape ⟨fun _ => 0, fun _ => 0, 0⟩).1
/-- The dealer's part for `E₁` as it travels: the tags of attempts past the plan's are zero. -/
def PartOne.restrict (rq : Request) (p : PartOne F M) : PartOne F M :=
  (p.1, p.2.1, p.2.2.1, p.2.2.2.1, fun a => if a.val < rq.plan.attempts.length then p.2.2.2.2 a else 0)
/-- The part for `E₂` as it travels: dealt halves only at the plan's items and at dealt slots, a level's values only below its
count, and the tags of the plan's attempts alone; all else zero. So it holds just the bytes that the code sends. -/
def PartTwo.restrict (rq : Request) (p : PartTwo F M) : PartTwo F M :=
  let ns := (planShape rq).sum
  let h (s : Side) (x : Halves s) : Halves s := fun k c l =>
    if k.val < rq.plan.items s ∧ Adder.Dealt s.shape l then x k c l else 0
  ((h .nonce p.1.1, h .commit p.1.2), (fun i v => if v.val < Check.count ns i.val then p.2.1 i v else 0), p.2.2.1,
    p.2.2.2.1, p.2.2.2.2.1, fun a => if a.val < rq.plan.attempts.length then p.2.2.2.2.2 a else 0)
/-- **The dealer's message** (Algorithm 6) on a request with name `s`, from seeds `A` and `B` and its pieces `A` and
`B` of the key: its part for `E₁` and its part for `E₂`, each padded by the seed that it shares with that signer,
restricted to the plan, and followed by a MAC under that seed. The dealer keeps nothing, so equal requests get equal replies. -/
def dealer (A : Mat) (rq : Request) (s : Sid) (seedA seedB : Sid → Seed F M) (keyA keyB : ModPair) :
    Ask F M ((PartOne F M × B32) × (PartTwo F M × B32)) := do
  let dealt := (dealtHalves A rq s seedA seedB .nonce, dealtHalves A rq s seedA seedB .commit)
  let loc := localAtDealer A rq s seedA seedB
  let t₁ := batchTables rq fun side k i => Adder.dealerRel₁ side.shape (loc 0 side k i)
  let t₂ := batchTables rq fun side k i => Adder.dealerRel₂ side.shape (loc 1 side k i)
  let g0 ← ask' (.digest (seedB s).salt s (.dealt dealt))
  let (levels, gs, _, _) ← proveFS t₁.1 t₁.2.1 t₂.2.1 t₁.2.2 t₂.2.2 (seedA s).proofDealer ((seedB s).proofDealer 0)
    (seedB s).salt s g0
  -- The dealer is the first verifier of each signer's proof.
  let own (j : Signer) := batchTables rq fun side k i => Adder.signerRel₁ side.shape j (loc j side k i)
  let c₁ := (seedB s).coins 0; let c₂ := (seedA s).coins 1
  let pair₁ := Check.Field.pair₁ F (own 0).1 (own 0).2.1 (own 0).2.2 (← weightsOf c₁.1) ((seedA s).proof 0) (points c₁)
  let pair₂ := Check.Field.pair₁ F (own 1).1 (own 1).2.1 (own 1).2.2 (← weightsOf c₂.1) ((seedB s).proof 1) (points c₂)
  let tags₁ := signingTags A rq s seedA seedB 0 keyA
  let tags₂ := signingTags A rq s seedB seedA 1 keyB
  let one : PartOne F M := (gs, pair₂, coinTags ((seedB s).coinKeys 1) c₂, fun k => encodeTag (tags₁.1 k),
    fun a => encodeAttempt (tags₁.2 a))
  let two : PartTwo F M := (dealt, levels, pair₁, coinTags ((seedA s).coinKeys 0) c₁, fun k => encodeTag (tags₂.1 k),
    fun a => encodeAttempt (tags₂.2 a))
  let one' := (one + (seedA s).padOne).restrict rq; let two' := (two + (seedB s).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq
  pure ((one', ← ask' (.mac (seedA s).linkMac (.one one'))), (two', ← ask' (.mac (seedB s).linkMac (.two two'))))
end Dealer

/-! ## The signers' exchange -/
section Signer
variable {F M}
/-- A signer's share of the carry into place `p` of one coordinate, from its local values, `r` and the opened bits `e` at
earlier places (Algorithm 5). -/
def shareAt (S : Adder.Shape) (L : Local S.n) (r e : ℕ → Bit) : ℕ → Bit
  | 0 => L.firstDigit r S.w
  | p + 1 => if p + 1 ≤ S.w then L.firstDigit r S.w
    else if p < S.b then L.step r p (e p) else L.topCarry r p (e p) (shareAt S L r e p)
/-- A signer's half at place `p`. -/
def halfAt (S : Adder.Shape) (L : Local S.n) (r e : ℕ → Bit) (p : ℕ) : Bit := Adder.Local.sends r S L p (shareAt S L r e p)
/-- The output of one coordinate, as a number: the opened bits at places `b` to `n - 1`. -/
def outputOf (S : Adder.Shape) (e : ℕ → Bit) : ℕ := ∑ p ∈ range S.n, if S.b ≤ p then (e p).val * 2 ^ (p - S.b) else 0
/-- A coordinate of a side, read in a plane of the commitment side's width. -/
def wide (s : Side) (c : Fin s.coords) : Fin (Side.coords .commit) := ⟨c.val, by cases s <;> simp [Side.coords] <;> omega⟩
/-- The bodies of both signers in the order of the exchange: `E₁`'s first, then `E₂`'s first, and so on. -/
def interleave : List (Body F) → List (Body F) → List (Body F)
  | a :: as, b :: bs => a :: b :: interleave as bs
  | [], bs => bs
  | as, [] => as

/-- What a signer starts the exchange of one request with: the matrix, the request and its name, its role, its seeds with
the dealer and with the other signer, and the roundings that it kept of the old nonces, by their place in the plan. -/
structure Inputs (F : Field₂) (M : EtaMac) where
  (A : Mat) (rq : Request) (sid : Sid) (me : Signer) (seedD seedC : Sid → Seed F M) (gOld : ℕ → Vec 5 (ZMod 8))
/-- The dealer's part for one signer, as that signer reads it after its pad: `inl` for `E₁`, `inr` for `E₂`. -/
abbrev Part (F : Field₂) (M : EtaMac) := PartOne F M ⊕ PartTwo F M
/-- The state of a signer's exchange: the dealer's part once taken, the plain bodies sent and received, and whether it
failed. A failed exchange sends nothing more and keeps no fresh nonce for later plans; if it has sent its end, its batch can still be in signing with its tags
(`Statement.Real`'s `RState.ready`). -/
structure RunState (F : Field₂) (M : EtaMac) where
  (part : Option (Part F M)) (mine theirs : List (Body F)) (failed : Bool)
namespace Inputs
variable (I : Inputs F M) (P : Part F M) (st : RunState F M)
/-- The other signer. -/
def other : Signer := 1 - I.me
/-- The count of openings of the nonce side: 16 (places 3 to 18) if the plan has fresh nonces, else none. -/
def nonceOpenings : ℕ := if 0 < I.rq.plan.fresh then 16 else 0
/-- The count of openings: those of the nonce side, then 15 of the commitment side (places 3 to 17). -/
def total : ℕ := I.nonceOpenings + 15
/-- The opening of place `p` of a side. -/
def openingOf : Side → ℕ → ℕ | .nonce, p => p - 3 | .commit, p => I.nonceOpenings + (p - 3)
/-- The dealt halves that `E₂` read in its part (zero for `E₁`). -/
def dealtIn : (s : Side) → Halves s := fun s => match P with
  | .inl _ => 0 | .inr p => match s with | .nonce => p.1.1 | .commit => p.1.2
/-- The halves that a signer sent (`mine`) or received. -/
def halvesOf (mine : Bool) : List (Opening .commit) := (if mine then st.mine else st.theirs).flatMap (·.halves)
/-- The opened bit of opening `o` at a coordinate: the sum of the two halves. -/
def opened (o : ℕ) (k : Fin cap) (c : Fin (Side.coords .commit)) : Bit :=
  ((halvesOf st true).getD o 0) k c + ((halvesOf st false).getD o 0) k c
/-- The opened bits of one coordinate of a side, by place. -/
def openedOn (s : Side) (k : Fin cap) (c : Fin s.coords) : ℕ → Bit := fun p => opened st (I.openingOf s p) k (wide s c)
/-- The rounding `g` of fresh nonce `k`, from its openings. -/
def gFresh (k : Fin cap) : Vec 5 (ZMod 8) := fun c => (outputOf (Side.shape .nonce) (I.openedOn st .nonce k c) : ZMod 8)
/-- The rounding of the nonce at place `j` of the plan: from the openings if it is fresh, else the one kept. -/
def gAt (j : ℕ) : Vec 5 (ZMod 8) := if j < I.rq.plan.fresh then I.gFresh st (toCap j) else I.gOld j
/-- The masked high bits `ŵ₁` of attempt `a`, from its openings. -/
def w1Hat (a : Fin cap) : Eta := fun c => (outputOf (Side.shape .commit) (I.openedOn st .commit a c) : ZMod 16)
/-- On one coordinate: the index that the signer shares with the dealer, and `r`, the bits of the index of `C` plus one. -/
def indices : (s : Side) → Fin cap → Fin s.coords → ℕ × (ℕ → Bit)
  | .nonce, k, c => (nonceIndex ((I.seedD I.sid).nonce k) c, bit (nonceIndex ((I.seedC I.sid).nonce k) c + 1))
  | .commit, a, c =>
    let j := I.rq.plan.placeOf a
    (commitIndex I.A (pieceOf I.me) 0 (noncePiece I.seedD I.sid I.rq.plan j) ((I.seedD I.sid).attempt a)
      ((I.seedD I.sid).eta a) c,
     bit (commitIndex I.A 2 (I.gAt st j) (noncePiece I.seedC I.sid I.rq.plan j) ((I.seedC I.sid).attempt a) 0 c + 1))
/-- The signer's local values on one coordinate. -/
def loc (s : Side) (k : Fin cap) (c : Fin s.coords) : Local s.n :=
  localOf s.n I.me (I.indices st s k c).1 ((if I.me = 0 then (I.seedD I.sid).halves else (I.seedD I.sid).halvesB) s k c)
    (dealtIn P s k c)
/-- The bits that a signer sent at each place of one coordinate. -/
def sentOn (mine : Bool) (s : Side) (k : Fin cap) (c : Fin s.coords) : ℕ → Bit := fun p =>
  (halvesOf st mine).getD (I.openingOf s p) 0 k (wide s c)
/-- The signer's half of opening `o`, as a plane, zero past the items of the plan. -/
def myHalf (o : ℕ) : Opening .commit := fun k c =>
  if k.val ≥ I.rq.plan.items (if o < I.nonceOpenings then .nonce else .commit) then 0 else
  if o < I.nonceOpenings then
    if h : c.val < Side.coords .nonce then
      let c' : Fin (Side.coords .nonce) := ⟨c.val, h⟩
      halfAt (Side.shape .nonce) (I.loc P st .nonce k c') (I.indices st .nonce k c').2 (I.openedOn st .nonce k c') (3 + o)
    else 0
  else halfAt (Side.shape .commit) (I.loc P st .commit k c) (I.indices st .commit k c).2 (I.openedOn st .commit k c)
    (3 + (o - I.nonceOpenings))
/-- The tables of the dealer's proof that this signer holds: `E₁`'s as the first verifier, `E₂`'s as the second. -/
def dealerTables : List ℕ × (ℕ → Bit) × (ℕ → Bit) :=
  batchTables I.rq fun s k c => if I.me = 0 then Engine.Adder.dealerRel₁ s.shape (I.loc P st s k c)
    else Engine.Adder.dealerRel₂ s.shape (I.loc P st s k c)
/-- The tables of signer `j`'s proof that its second verifier holds: from `r`, the openings and `j`'s halves. -/
def secondTables (j : Signer) : List ℕ × (ℕ → Bit) × (ℕ → Bit) :=
  batchTables I.rq fun s k c => Engine.Adder.signerRel₂ s.shape j (I.indices st s k c).2 (I.openedOn st s k c)
    (I.sentOn st (decide (j = I.me)) s k c)
/-- The tables of the signer's own proof that its first verifier, the dealer, holds; the signer forms them too. -/
def firstTables : List ℕ × (ℕ → Bit) × (ℕ → Bit) :=
  batchTables I.rq fun s k c => Engine.Adder.signerRel₁ s.shape I.me (I.loc P st s k c)
/-- The digests `g₀, …, g₅` of the dealer's proof: read in the part by `E₁`, computed by `E₂` under its salt. -/
def digests : Ask F M (Fin 6 → B64) := match P with
  | .inl p => pure p.1
  | .inr p => do
    let salt := (I.seedD I.sid).salt
    let g (i : Fin 5) : Ask F M B64 := ask' (.digest salt I.sid (.level i (p.2.1 i)))
    pure ![← ask' (.digest salt I.sid (.dealt p.1)), ← g 0, ← g 1, ← g 2, ← g 3, ← g 4]
/-- The coins of the dealer's proof from its digests: the weights and the five points. -/
def dealerCoins (gs : Fin 6 → B64) : Ask F M ((ℕ → F.E) × (Fin 5 → F.E)) := do
  let first ← ask' (.coin I.sid [gs 0] [])
  let w := first.1; let h := w ⟨0, by norm_num⟩
  let pt (i : ℕ) (cs : List F.E) : Ask F M F.E := do pure (← ask' (.coin I.sid ((List.ofFn gs).take (i + 2)) (h :: cs))).2.1
  let r1 ← pt 0 []; let r2 ← pt 1 [r1]; let r3 ← pt 2 [r1, r2]; let r4 ← pt 3 [r1, r2, r3]; let r5 ← pt 4 [r1, r2, r3, r4]
  pure (fun j => if hj : j < relCap then w ⟨j, hj⟩ else 0, ![r1, r2, r3, r4, r5])
/-- The signer's first part: the last point of the dealer's proof and its own final pair of it. -/
def firstPart : Ask F M (F.E × FinalPair F) := do
  let (w, pts) ← I.dealerCoins (← I.digests P)
  let t := I.dealerTables P st
  pure (pts 4, match P with
    | .inl _ => Check.Field.pair₁ F t.1 t.2.1 t.2.2 w (I.seedD I.sid).proofDealer pts
    | .inr p => Check.Field.pair₂ F t.1 t.2.1 t.2.2 w p.2.1 ((I.seedD I.sid).proofDealer 0) pts)
/-- The coins of the signer's own proof that it received, with their tags. -/
def coinsIn : List (F.E × F.E) := st.theirs.filterMap (·.coin)
/-- The levels of the other signer's proof that it received. -/
def levelsIn : List (LevelVals F) := st.theirs.filterMap (·.level)
/-- The count of coins of the other's proof that it sent, and of levels of its own proof. -/
def coinsOut : ℕ := (st.mine.filterMap (·.coin)).length
def levelsOut : ℕ := (st.mine.filterMap (·.level)).length
/-- The signer's level `i` (0 to 4, the specification's `i + 1`) of its own proof, on the coins received. -/
def myLevel (i : Fin 5) : Ask F M (LevelVals F) := do
  let cs := coinsIn st
  let w ← weightsOf (cs.getD 0 (0, 0)).1
  let u := I.firstTables P st; let v := I.secondTables st I.me
  pure (Check.Field.level F u.1 u.2.1 v.2.1 u.2.2 v.2.2 w ((I.seedD I.sid).proof I.me) ((I.seedC I.sid).proof I.me 0)
    (fun k => (cs.getD (k.val + 1) (0, 0)).1) i)
/-- The dealer's final pair of the other signer's proof, and its tags on that proof's coins, as read in the part. -/
def otherFromPart : FinalPair F × (Fin 5 → F.E) := match P with
  | .inl p => (p.2.1, p.2.2.1) | .inr p => (p.2.2.1, p.2.2.2.1)
/-- The signer's test of the other signer's proof after its fifth level: its own pair as the second verifier, against the
dealer's pair. -/
def otherPasses (lv : List (LevelVals F)) : Ask F M Prop := do
  let c := (I.seedD I.sid).coins I.other
  let v := I.secondTables st I.other
  let mine := Check.Field.pair₂ F v.1 v.2.1 v.2.2 (← weightsOf c.1) (fun i => lv.getD i 0)
    ((I.seedC I.sid).proof I.other 0) (points c)
  pure (Check.Field.test F (otherFromPart P).1 mine)
/-- The transcript of the exchange before a body: the digests and the bodies so far, in order. -/
def transcript (gs : Fin 6 → B64) (mine theirs : List (Body F)) : List B64 × List (Body F) :=
  (List.ofFn gs, if I.me = 0 then interleave mine theirs else interleave theirs mine)
/-- Whether the signer takes the other's next plain body `b` (Algorithm 7): its first body has the first part, and no later
one does, with equal last points and the test of the dealer's proof (with `E₁`'s pair as the first verifier's); halves at
most up to the last opening; a coin of its own proof whose tag holds, the weights' seed only with or after the other's last
half and point `k` (no node) only after its own level `k`; a body that holds something; a level of the other's proof only after the coin before it, and with the fifth
the test of that proof; and one end, whose MAC holds. -/
def accepts (b : Body F) : Ask F M Prop := do
  let gs ← I.digests P
  let first ← I.firstPart P st
  let okFirst : Prop := match b.first with
    | none => st.theirs ≠ []
    | some (pt, pair) => st.theirs = [] ∧ pt = first.1 ∧
        (if I.me = 0 then Check.Field.test F first.2 pair else Check.Field.test F pair first.2)
  let nHalves := (halvesOf st false).length + b.halves.length
  let k := (coinsIn st).length
  let κ := (I.seedD I.sid).coinKeys I.me
  let okCoin : Prop := match b.coin with
    | none => True
    | some (x, tag) => k < 5 ∧ (if k = 0 then nHalves = I.total else k ≤ levelsOut st ∧ ∀ i, x ≠ F.nd i) ∧
        tag = κ.1 * x + κ.2 ⟨k % 5, Nat.mod_lt _ (by norm_num)⟩
  let j := (levelsIn st).length
  let okLevel ← match b.level with
    | none => pure True
    | some lv => do
      let pass ← (if j = 4 then I.otherPasses P st (levelsIn st ++ [lv]) else pure True)
      pure (j < 5 ∧ j + 1 ≤ coinsOut st ∧ pass)
  let okFin ← match b.fin with
    | none => pure True
    | some t => do
      let T := I.transcript gs st.mine st.theirs
      pure ((st.theirs.filterMap (·.fin)) = [] ∧
        t = (← ask' (.mac (I.seedC I.sid).exchangeMac (.fin I.other (T.1, T.2 ++ [{ b with fin := none }])))))
  let nonEmpty : Prop := b.first.isSome ∨ b.halves ≠ [] ∨ b.coin.isSome ∨ b.level.isSome ∨ b.fin.isSome
  pure (nonEmpty ∧ okFirst ∧ nHalves ≤ I.total ∧ okCoin ∧ okLevel ∧ okFin)
/-- The signer's next plain body, after the bodies so far: its first part in its first body; its halves of each opening
whose earlier openings are all known; the next coin of the other's proof (its weights' seed once every opening is known,
point `k` once it holds the other's level `k`, never the fifth point), with the dealer's tag; its next level once that
level's coin came; and its end once both proofs that it checks passed, which it saw when it took their last parts, and its
own fifth level is sent. -/
def nextBody : Ask F M (Body F) := do
  let gs ← I.digests P
  let mineN := (halvesOf st true).length
  let theirsN := (halvesOf st false).length
  let os := (List.range I.total).filter fun o => mineN ≤ o ∧ o ≤ theirsN
  -- Each half reads the openings before it, the halves of this body among them.
  let hs := os.foldl (fun acc o => acc ++ [I.myHalf P { st with mine := st.mine ++ [⟨none, acc, none, none, none⟩] } o]) []
  let st' := { st with mine := st.mine ++ [⟨none, hs, none, none, none⟩] }
  let first ← (if st.mine = [] then some <$> I.firstPart P st else pure none)
  let c := (I.seedD I.sid).coins I.other
  let kc := coinsOut st
  let coin := if theirsN = I.total ∧ mineN + os.length = I.total ∧ kc < 5 ∧ (kc = 0 ∨ kc ≤ (levelsIn st).length) then
    some (shown c ⟨kc % 5, Nat.mod_lt _ (by norm_num)⟩, (otherFromPart P).2 ⟨kc % 5, Nat.mod_lt _ (by norm_num)⟩)
    else none
  let kl := levelsOut st
  let level ← (if kl < 5 ∧ kl + 1 ≤ (coinsIn st).length then some <$> I.myLevel P st' ⟨kl % 5, Nat.mod_lt _ (by norm_num)⟩
    else pure none)
  let sentFin := (st.mine.filterMap (·.fin)).length > 0
  let b : Body F := ⟨first, hs, coin, level, none⟩
  if ¬ sentFin ∧ (levelsIn st).length = 5 ∧ st.theirs ≠ [] ∧ levelsOut st + (if level.isSome then 1 else 0) = 5 then do
    let T := I.transcript gs st.mine st.theirs
    pure { b with fin := some (← ask' (.mac (I.seedC I.sid).exchangeMac (.fin I.me (T.1, T.2 ++ [b])))) }
  else pure b
end Inputs
end Signer
end Nunatak.Engine
