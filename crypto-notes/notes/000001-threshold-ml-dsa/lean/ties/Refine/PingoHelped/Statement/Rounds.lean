import Refine.PingoHelped.Statement.Pieces
/-! # Key generation on bytes

The five rounds and Load of section 4 of specs/glaze-helped.md, in the form of Refine.Pingo.Statement.Keys, on the lists of a plan. All fresh
values are hashed from a lasting seed and 64 bytes. The key check of round 3 is claimed to be the code's on the rows of Table 1 of that file alone. ML-KEM-1024
and ML-DSA-87 are the functions of C. -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest)
open List (ofFn range)
open Refine.Pingo (Crypto slice xor enrolled didOf context tagOf underKid)
open Refine.Pingo.Run (keyed below coeffs)
variable (C : Crypto)

def identityOf (keys : Bytes) (j : ℕ) : Bytes := (slice keys 4160 j).take 2592
def kemOf (keys : Bytes) (j : ℕ) : Bytes := (slice keys 4160 j).drop 2592
/-- (G0): the plan and the keys of a description. -/
def setup (desc : Bytes) : P (Plan × Bytes) := do
  let (x, keys) ← within desc do let x ← planned; pure (x, ← take (4160 * x.row.N))
  need (∀ j < x.row.N, C.valid (kemOf keys j) ∧ ∀ l < j, kemOf keys j ≠ kemOf keys l ∧ identityOf keys j ≠ identityOf keys l) .Refused
  pure (x, keys)
/-- Bytes of a contribution and of a record. -/
def Plan.part (x : Plan) : ℕ := x.steps * 10 / 8 + 4416
def Plan.record (x : Plan) : ℕ := 288 + x.part
/-- (G0), the length, (G8) and the record. -/
def verified (desc record cert : Bytes) : P (Plan × Record) := do
  let (x, keys) ← setup C desc
  need (record.length = x.record ∧ cert.length = 4627 * x.row.N) .Malformed
  need (∀ j < x.row.N, C.verify (identityOf keys j) context (hashed "pingo/key-id" record 64 ++ two j) (slice cert 4627 j)) .Test
  let y ← within record (recorded x)
  need (y.did = didOf desc) .Refused
  pure (x, y)
/-- The plan at the head of a description, with no test of the rest. -/
def planOf (desc : Bytes) : P Plan := fun s => (fun r => (r.1, s)) <$> planned desc
/-- The string on disk (party, record, seeds and tag), under the kid and the party that the caller names. -/
def loaded (desc kid : Bytes) (filed : ℕ) (cert : Bytes) : P (Record × Keyed) := do
  let all ← get
  let n := (← planOf desc).record
  let i ← num
  let record ← take n
  let seeds ← take (all.length - (n + 34))
  need (i = filed) .Refused
  let (x, y) ← underKid kid record (verified C desc record cert)
  need ((← take 32) = tagOf kid i seeds) .Test
  need (i < x.row.N) .Refused
  let k : Keyed := ⟨x, y.sid, y.salt, kid, i, fun _ => []⟩
  need (seeds.length = 32 * k.held.length) .Malformed
  pure (y, { k with seed := fun H => slice seeds 32 (k.held.idxOf H) })
/-- The head of that string: party, kid and record, with no test. -/
def headed (desc : Bytes) : P (ℕ × Bytes × Bytes) := do
  let n := (← planOf desc).record
  let i ← num
  let record ← take n
  pure (i, hashed "pingo/key-id" record 64, record)

/-- A run. k holds the plan, the party, its seeds so far, and sid and the salt once they are known. own is the last digest sent, part the
padded contribution, and listed the list of round 1 or of round 3. -/
structure Run where
  (did keys lasting run : Bytes) (round : ℕ) (k : Keyed) (sent : List (Bytes × Bytes)) (own listed rho part sd : Bytes)
namespace Run
variable (s : Run)
abbrev N : ℕ := s.k.x.row.N
def draw (what : Fin 256) (x n : ℕ) : Bytes := hashed "pingo/key-draw" (s.run ++ [what] ++ le 4 x) n
def drawOn (what : Fin 256) (x : Bytes) (n : ℕ) : Bytes := hashed "pingo/key-draw" (s.run ++ [what] ++ x) n
/-- The stream that gives the commitment of party j and then its pad. -/
def sealing (j : ℕ) (sd : Bytes) : Flow := cshake "pingo/key-commit" (s.k.sid ++ two j ++ sd)
def others : List ℕ := (range s.N).filter (· ≠ s.k.i)
def pair (j : ℕ) : ℕ := 2 ^ s.k.i ||| 2 ^ j
def same (a b j : ℕ) (y : Bytes × Bytes) : Bytes := hashed "pingo/key-same" (keyed s.k.sid a b [] y ++ s.k.root (s.pair j)) 32
/-- Round 2. -/
def compare : P (Run × Bytes) := do
  let listed ← take (64 * s.N)
  need (slice listed 64 s.k.i = s.own) .Refused
  let (seed, got) ← s.others.foldlM (fun (y : (ℕ → Bytes) × List (Bytes × Bytes)) j => do
    let mine := s.k.held.filter (s.k.x.dealer · = j)
    let ct ← take 1568
    let sealed ← take (32 * mine.length)
    let ss ← orElse .Malformed (C.decaps (hashed "pingo/enrol-kem" s.lasting 64) ct)
    let x := keyed s.did j s.k.i (slice listed 64 j) (ct, ss)
    need ((← take 32) = hashed "pingo/key-tag" (x ++ sealed) 32) .Test
    let plain := xor sealed (hashed "pingo/key-pad" x sealed.length)
    pure (fun H => if H ∈ mine then slice plain 32 (mine.idxOf H) else y.1 H, y.2 ++ [(ct, ss)])) (s.k.seed, [])
  done
  let s := { s with listed, k := { s.k with seed, sid := hashed "pingo/key-view" (s.did ++ listed) 64 } }
  pure (s, s.draw 0 0 64 ++ (s.others.zip got).flatMap fun y => s.same s.k.i y.1 y.1 y.2)
/-- The image of a vector, in steps of 2^-10 on Gaussian pieces. -/
def imageOf (x : Plan) (rho : Bytes) (v : Pair) : Common.Vec 6 Fq :=
  (if x.line.stock then 1 else (1024 : Fq)⁻¹) • Common.image (Fips204.toMat (matrix rho)) v
/-- Round 3: (G3), (G4), the toss, (G5), the commitment to sd, and under its pad the masked fraction and image of the carried pieces. -/
def commit : P (Run × Bytes) := do
  let coins ← take (64 * s.N)
  let sames ← take (32 * s.others.length)
  done
  need ((∀ j < s.N, hashed "pingo/key-coin" (s.did ++ two j ++ slice coins 64 j) 64 = slice s.listed 64 j) ∧
    sames = (s.others.zip s.sent).flatMap fun y => s.same y.1 s.k.i y.1 y.2) .Test
  let toss := hashed "pingo/key-toss" (s.k.sid ++ coins) 96
  let s := { s with rho := toss.take 32, k := { s.k with salt := toss.drop 32 } }
  ends (if s.k.Ends then some () else none)
  need (s.k.Good ∧ ∀ A ∈ s.k.x.rests s.k.i, (s.k.kappa A).isOk) .Own
  let stream' (l : String) (j : ℕ) := cshake l (s.k.salt ++ le 8 (s.pair j) ++ s.k.root (s.pair j))
  let sign (j : ℕ) : ℤ := if s.k.i < j then 1 else -1
  let masks ← s.others.mapM fun j => ends (below (stream' "pingo/key-mask" j))
  let fraction := ((coeffs s.k.carried).take s.k.x.steps).mapIdx fun c v =>
    ((v + (s.others.map fun j => sign j * number (read (stream' "pingo/key-fraction" j) (2 * c) 2)).sum) % 1024).toNat
  let image := ofFn fun c =>
    (imageOf s.k.x s.rho s.k.carried c + ((s.others.zip masks).map fun y => (sign y.1 : Fq) * (y.2[c.val]! : ℕ)).sum).val
  let sd := s.drawOn 3 (s.k.root (2 ^ s.k.i)) 64
  let own := read (s.sealing s.k.i sd) 0 64
  let part := xor (putBits (.replicate s.k.x.steps 10) fraction ++ putBits (.replicate 1536 23) image) (read (s.sealing s.k.i sd) 64 s.k.x.part)
  pure ({ s with part, sd, own }, own ++ part)
/-- Round 4: (G6). -/
def «open» : P (Run × Bytes) := do
  let listed ← take ((64 + s.k.x.part) * s.N)
  done
  need (slice listed (64 + s.k.x.part) s.k.i = s.own ++ s.part) .Refused
  pure ({ s with listed }, s.sd)
/-- Round 5: (G7), the record, the string for the disk and the signature. -/
def certify : P (Bytes × Bytes × Bytes) := do
  let x := s.k.x
  let y ← (range s.N).mapM fun j => do
    let sd ← take 64
    let entry := slice s.listed (64 + x.part) j
    need (read (s.sealing j sd) 0 64 = entry.take 64) .Test
    within (xor (entry.drop 64) (read (s.sealing j sd) 64 x.part)) do
      pure (← orElse .Malformed (getBits (.replicate x.steps 10) (← take (x.steps * 10 / 8))), ← image')
  done
  let steps := (range x.steps).map fun c => (y.map (·.1[c]!)).sum % 1024
  let less := imageOf x s.rho (fun c => (steps[c.val]! : ℕ), fun c => (steps[1280 + c.val]! : ℕ))
  let z : Record := ⟨s.did, s.k.sid, hashed "pingo/key-list" (s.k.sid ++ s.listed) 64, s.k.salt, s.rho, steps,
    ofFn fun c => (((y.map (·.2[c.val]!)).sum : ℕ) - less c).val⟩
  let kid := hashed "pingo/key-id" (recordText z) 64
  let sig ← orElse .Own (C.sign (hashed "pingo/enrol-identity" s.lasting 32) context (kid ++ two s.k.i) (s.drawOn 4 kid 32))
  let seeds := s.k.held.flatMap s.k.seed
  pure (recordText z, two s.k.i ++ recordText z ++ seeds ++ tagOf kid s.k.i seeds, sig)
def reply : P (Run × Bytes ⊕ Bytes × Bytes × Bytes) :=
  if s.round < 4 then (fun y => .inl ({ y.1 with round := s.round + 1 }, y.2)) <$>
    (if s.round = 1 then s.compare C else if s.round = 2 then s.commit else s.open)
  else .inr <$> s.certify C
end Run
/-- Round 1, on the digest that the caller keeps beside the seed. -/
def begin (seed served : Bytes) (i : ℕ) (desc fresh : Bytes) : P (Run × Bytes) := do
  let (x, keys) ← setup C desc
  need (didOf desc = served) .Refused
  need (i < x.row.N ∧ slice keys 4160 i = enrolled C seed) .Refused
  let s : Run := ⟨didOf desc, keys, seed, hashed "pingo/key-run" (seed ++ didOf desc ++ two i ++ fresh) 64, 1, ⟨x, [], [], [], i, fun _ => []⟩,
    [], [], [], [], [], []⟩
  let own := hashed "pingo/key-coin" (s.did ++ two i ++ s.draw 0 0 64) 64
  let mine (H : ℕ) := if x.dealer H = i then s.draw 1 (s.k.held.idxOf H) 32 else .replicate 32 0
  let y ← s.others.mapM fun j => do
    let l ← orElse .Refused (C.encaps (kemOf keys j) (s.draw 2 j 32))
    let z := keyed s.did i j own l
    let plain := (s.k.held.filter fun H => x.dealer H = i ∧ H.testBit j).flatMap mine
    let sealed := xor plain (hashed "pingo/key-pad" z plain.length)
    pure (l, l.1 ++ sealed ++ hashed "pingo/key-tag" (z ++ sealed) 32)
  pure ({ s with own, sent := y.map (·.1), k := { s.k with seed := mine } }, own ++ y.flatMap (·.2))

/-- A round of the relay, counted from 0: each party gets the values for all, then those for it alone. -/
def forwarded (x : Plan) (round : ℕ) (m : List Bytes) : P (List Bytes) := do
  need (m.length = x.row.N ∧ round < 5) .Refused
  let single (i j : ℕ) := if round = 0 then 1600 + 32 * (x.seeded.filter fun H => x.dealer H = i ∧ H.testBit j).length else 32
  let y ← (range x.row.N).mapM fun i => within m[i]! do
    pure (← take [64, 64, 64 + x.part, 64, 4627][round]!,
      ← (range x.row.N).mapM fun j => if j ≠ i ∧ round < 2 then take (single i j) else pure [])
  pure ((range x.row.N).map fun j => y.flatMap (·.1) ++ y.flatMap (·.2[j]!))

end Refine.PingoHelped
