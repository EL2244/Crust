import Refine.GlazeKeygen.Statement.Rests
/-! # The five rounds and the coordinator, on bytes (section 4 of specs/glaze-keygen.md)

A run keeps its seeds to the end, where the code keeps roots and wipes the seeds in round 3 unless the count of sets is 0. The text has no guard, second draw or
second forming of shares and rests, so the
claims on the code say that these tests pass. The count of runs, the record of g and the order of write, read and send in
step 13 are the caller's. Crypto names any functions, and nothing ties them to FIPS 203 or 204. -/
noncomputable section
namespace Refine.GlazeKeygen
open Rust Classical Finset
open Common (Bytes Fq q)
open Refine.Mldsa (read)
open Refine.Glaze (Flow cshake label two firstKept draws)
open Refine.Pingo (P Crypto take done need orElse ends within hashed slice xor getBits)

/-- n polynomials whose values lie below q. -/
def unpack (n : ℕ) : P (ℕ → Fq) := do
  let x ← orElse .Malformed (getBits (.replicate (256 * n) 23) (← take (736 * n)))
  need (∀ v ∈ x, v < q) .Malformed
  pure fun e => (x[e]! : ℕ)
/-- The value at x of the polynomial of degree below T through the points (u + 1, y u) for u < T. -/
def through (T : ℕ) (y : ℕ → Fq) (x : Fq) : Fq :=
  ∑ u ∈ range T, (∏ v ∈ (range T).erase u, (x - (v + 1)) * ((u : Fq) - v)⁻¹) * y u
def kidOf (record : Bytes) : Bytes := hashed "glaze/key-id" record 64
def tagOf (kid : Bytes) (i : ℕ) (body : Bytes) : Bytes := hashed "glaze/key-store" (kid ++ two i ++ body) 32
def context : Bytes := label "glaze/certify"

namespace Setup
variable (s : Setup)
def view (listed : Bytes) : Bytes := hashed "glaze/key-view" (s.did ++ listed) 64
def opening : ℕ := 736 * (s.c.centred + s.c.par.k) + 32
/-- (G7) and the record, from the toss, the commitments and their openings. -/
def record (sid rho salt listed : Bytes) : P Bytes := do
  let c := s.c
  let y ← (List.range c.N).mapM fun j => do
    let op ← take s.opening
    need (hashed "glaze/key-commit" (sid ++ two j ++ op) 64 = slice listed 64 j) .Test
    within (op.take (s.opening - 32)) do pure (← unpack c.centred, ← unpack c.par.k)
  done
  let F (x : Fq) (e : ℕ) := through c.T (fun j => y[j]!.2 e) x
  let u (e : ℕ) := (y.map (·.1 e)).sum
  need ((∀ j < c.N, ∀ e < 256 * c.par.k, F (j + 1) e = y[j]!.2 e) ∧ ∀ e < 256 * c.centred, |(u e).valMinAbs| < 2 ^ 18) .Test
  pure (s.did ++ sid ++ hashed "glaze/key-list" (sid ++ listed) 64 ++ salt ++ rho ++ pack c.centred u ++
    pack c.par.k fun e => F 0 e - if c.Recentred then c.image rho u e else 0)
end Setup
def toss (sid coins : Bytes) : Bytes := hashed "glaze/key-toss" (sid ++ coins) 96

/-- A run. k holds the party, its seeds so far, and sid and the salt once they are known. -/
structure Run where
  s : Setup
  (lasting run : Bytes)
  round : ℕ
  k : Held
  sent : List (Bytes × Bytes)
  (own listed rho opening : Bytes)
namespace Run
variable (C : Crypto) (r : Run)
def draw (kind x n : ℕ) : Bytes := hashed "glaze/key-draw" (r.run ++ le 1 kind ++ le 4 x) n
def keyed (nm : Bytes) (a b : ℕ) (more : Bytes) (y : Bytes × Bytes) : Bytes := nm ++ two a ++ two b ++ more ++ y.1 ++ y.2
def pairRoot (j : ℕ) : Bytes := r.k.root {r.k.i, j}
def same (a b j : ℕ) (y : Bytes × Bytes) : Bytes := hashed "glaze/key-same" (keyed r.k.sid a b [] y ++ r.pairRoot j) 32
def agree (a b j : ℕ) : Bytes := hashed "glaze/key-agree" (r.k.salt ++ two a ++ two b ++ r.pairRoot j ++ r.k.c.words (r.k.common j)) 32
def list : P Bytes := do
  let l ← take (64 * r.k.c.N)
  need (slice l 64 r.k.i = r.own) .Refused
  pure l
/-- Round 2. -/
def compare : P (Run × Bytes) := do
  let listed ← r.list
  let (seed, got) ← r.k.others.foldlM (fun (y : (ℕ → Bytes) × List (Bytes × Bytes)) j => do
    let mine := r.k.held.filter (r.k.c.dealer · = j)
    let ct ← take 1568
    let sealed ← take (32 * mine.length)
    let ss ← orElse .Malformed (C.decaps (hashed "glaze/enrol-kem" r.lasting 64) ct)
    let x := keyed r.s.did j r.k.i (slice listed 64 j) (ct, ss)
    need ((← take 32) = hashed "glaze/key-tag" (x ++ sealed) 32) .Test
    let plain := xor sealed (hashed "glaze/key-pad" x sealed.length)
    pure (fun H => if H ∈ mine then slice plain 32 (mine.idxOf H) else y.1 H, y.2 ++ [(ct, ss)])) (r.k.seed, [])
  done
  let r := { r with listed, k := { r.k with seed, sid := r.s.view listed } }
  pure (r, r.draw 0 0 64 ++ (r.k.others.zip got).flatMap fun y => r.same r.k.i y.1 y.1 y.2)
/-- The noise psi, and the mask of the pair with j. -/
def psi : Option V := r.k.c.sample r.k.c.own (cshake "glaze/key-centre" (r.k.salt ++ le 8 (word {r.k.i}) ++ r.draw 5 0 64))
def mask (j : ℕ) : Option (List ℕ) :=
  (draws (firstKept 3 (fun b => if number b % 2 ^ 23 < q then some (number b % 2 ^ 23) else none)
    (cshake "glaze/key-mask" (r.k.salt ++ le 8 (word {r.k.i, j}) ++ r.pairRoot j))) (256 * r.k.c.polys) 0).map (·.1)
/-- Step 8. -/
def part : P (ℕ → Fq) := if r.k.c.Recentred then do
    let psi ← orElse .Own r.psi
    let masks ← r.k.others.mapM fun j => ends (r.mask j)
    pure fun e => psi e + r.k.dealt e + ((r.k.others.zip masks).map fun y => (if r.k.i < y.1 then 1 else -1 : Fq) * (y.2[e]! : ℕ)).sum
  else pure 0
/-- Round 3. -/
def commit : P (Run × Bytes) := do
  let coins ← take (64 * r.k.c.N)
  let sames ← take (32 * r.k.others.length)
  done
  need ((∀ j < r.k.c.N, hashed "glaze/key-coin" (r.s.did ++ two j ++ slice coins 64 j) 64 = slice r.listed 64 j) ∧
    sames = (r.k.others.zip r.sent).flatMap fun y => r.same y.1 r.k.i y.1 y.2) .Test
  let r := { r with rho := (toss r.k.sid coins).take 32, k := { r.k with salt := (toss r.k.sid coins).drop 32 } }
  need r.k.Checked .Own
  let opening := pack r.k.c.centred (← r.part) ++ pack r.k.c.par.k (r.k.c.image r.rho r.k.weighed) ++ r.draw 3 0 32
  let own := hashed "glaze/key-commit" (r.k.sid ++ two r.k.i ++ opening) 64
  pure ({ r with opening, own }, own ++ r.k.others.flatMap fun j => r.agree r.k.i j j)
/-- Round 4. -/
def «open» : P (Run × Bytes) := do
  let listed ← r.list
  let agreed ← take (32 * r.k.others.length)
  done
  need (agreed = r.k.others.flatMap fun j => r.agree j r.k.i j) .Test
  pure ({ r with listed }, r.opening)
/-- The members of a listed set. -/
def members (N S : ℕ) : Finset ℕ := {u ∈ range N | S.testBit u}
/-- Step 13: the secrets of the string. -/
def body (kid : Bytes) : Bytes :=
  (r.k.others.flatMap fun j => hashed "glaze/key-pair" (kid ++ le 8 (word {r.k.i, j}) ++ r.pairRoot j) 32) ++
  if r.k.c.sets = [] then r.k.seeds ++ r.k.drawn else (r.k.c.sets.filter (·.testBit r.k.i)).flatMap fun S =>
    pack r.k.c.polys (r.k.share (members r.k.c.N S) ·) ++ pack r.k.c.polys (r.k.rest (members r.k.c.N S) ·)
/-- Round 5: the record, the string for the disk and the signature. -/
def certify : P (Bytes × Bytes × Bytes) := do
  let record ← r.s.record r.k.sid r.rho r.k.salt r.listed
  let kid := kidOf record
  let sig ← orElse .Own (C.sign (hashed "glaze/enrol-identity" r.lasting 32) context (kid ++ two r.k.i) (r.draw 4 0 32))
  pure (record, two r.k.i ++ record ++ r.body kid ++ tagOf kid r.k.i (r.body kid), sig)
def reply : P (Run × Bytes ⊕ Bytes × Bytes × Bytes) :=
  if r.round < 4 then (fun y => .inl ({ y.1 with round := r.round + 1 }, y.2)) <$>
    (if r.round = 1 then r.compare C else if r.round = 2 then r.commit else r.open)
  else .inr <$> r.certify C
end Run
/-- (G1). -/
def Admits (C : Crypto) (s : Setup) (seed : Bytes) (i count : ℕ) (fresh : Bytes) : Prop :=
  i < s.c.N ∧ s.both i = enrolled C seed ∧ fresh ≠ .replicate 64 0 ∧ fresh ≠ seed ∧ 1 ≤ count ∧ count ≤ 2 ^ 20
/-- Round 1. -/
def begin (C : Crypto) (seed : Bytes) (i : ℕ) (desc : Bytes) (count : ℕ) (fresh : Bytes) : P (Run × Bytes) := do
  let s ← setup C desc
  need (Admits C s seed i count fresh) .Refused
  let r : Run := ⟨s, seed, hashed "glaze/key-run" (seed ++ s.did ++ two i ++ le 4 count ++ fresh) 64, 1,
    ⟨s.c, [], [], i, fun _ => []⟩, [], [], [], [], []⟩
  let own := hashed "glaze/key-coin" (s.did ++ two i ++ r.draw 0 0 64) 64
  let mine (H : ℕ) := if s.c.dealer H = i then r.draw 1 (r.k.held.idxOf H) 32 else .replicate 32 0
  let y ← r.k.others.mapM fun j => do
    let l ← orElse .Refused (C.encaps (s.kem j) (r.draw 2 j 32))
    let x := Run.keyed s.did i j own l
    let plain := (r.k.held.filter fun H => s.c.dealer H = i ∧ H.testBit j).flatMap mine
    let sealed := xor plain (hashed "glaze/key-pad" x plain.length)
    pure (l, l.1 ++ sealed ++ hashed "glaze/key-tag" (x ++ sealed) 32)
  pure ({ r with own, sent := y.map (·.1), k := { r.k with seed := mine } }, own ++ y.flatMap (·.2))

/-! ## The coordinator -/
namespace Setup
variable (s : Setup)
/-- The bytes of the value for all in round n, from 0, and of the part from i to j. -/
def common (n : ℕ) : ℕ := [64, 64, 64, s.opening, 4627][n]!
def width (n i j : ℕ) : ℕ := if j = i ∨ 3 ≤ n then 0 else if n = 0 then
  1568 + 32 * (s.c.ordered.filter fun H => s.c.dealer H = i ∧ H.testBit j).length + 32 else 32
/-- A round, after the values seen so far: the values for all, and the reply to each party. -/
def relay (seen messages : List Bytes) : P (Bytes × List Bytes) := do
  need (messages.length = s.c.N ∧ seen.length < 5) .Refused
  let y ← messages.zipIdx.mapM fun (x, i) => within x do
    pure (← take (s.common seen.length), ← (List.range s.c.N).mapM fun j => take (s.width seen.length i j))
  pure (y.flatMap (·.1), (List.range s.c.N).map fun j => y.flatMap (·.1) ++ y.flatMap (·.2[j]!))
/-- The record, from round 4 on. -/
def relayed (seen : List Bytes) : P Bytes := do
  need (4 ≤ seen.length) .Refused
  let sid := s.view seen[0]!; let x := toss sid seen[1]!
  within seen[3]! (s.record sid (x.take 32) (x.drop 32) seen[2]!)
end Setup

end Refine.GlazeKeygen
