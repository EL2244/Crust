import Refine.Pingo.Statement.Store
/-! # Key generation on bytes

The five rounds of section 4 of the specification, as a text of the tie. All fresh values are hashed from a lasting seed and 64 bytes
(sd also from the own root, the hedge from kid), where proofs/pingo-keys.md draws them apart (Table 10 of specs/pingo.md lists this
departure). The model deals its keys and has no such steps, so pieces, noises,
rests and the key check are the model's, and the messages are this text's. ML-KEM-1024 and ML-DSA-87 are any functions that end,
with short keys and ciphertexts. The allocator never refuses, and the coordinator's part and describe are outside. A commitment hashes sd
and binds no byte of a contribution (Statement.Rounds says what holds them), and no clause shows which rule made a record. No claim says that a run
passes round 3, that holders get equal seeds or that the inputs of the hashes lie apart, and none bounds an adversary. The claims also hold
on copied runs, on repeated fresh bytes and for a caller that reads kid or party from the string that it loads or forms the digest anew
after the first run on a seed, which the specification forbids, and any seeds of 32 bytes load under their own tag. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Coin (Row)
open Common (Pair)
open Glaze (Runs firstKept draws)
open List (ofFn range)

structure Crypto where
  (kemKey identity : Bytes → Bytes) (valid : Bytes → Bool) (encaps : Bytes → Bytes → Option (Bytes × Bytes))
  (decaps : Bytes → Bytes → Option Bytes) (sign : Bytes → Bytes → Bytes → Bytes → Option Bytes) (verify : Bytes → Bytes → Bytes → Bytes → Bool)
/-- Each call into the two schemes ends with the value of C, and keys and ciphertexts are short. -/
structure Obeys [Keys] (C : Crypto) : Prop where
  kemKey : ∀ s, ext.kem_public s ⦃ r => bytes r.val = C.kemKey (bytes s.val) ∧ r.length < 2 ^ 16 ⦄
  identity : ∀ s, ext.identity s ⦃ r => bytes r.val = C.identity (bytes s.val) ∧ r.length < 2 ^ 16 ⦄
  valid : ∀ k, ext.kem_valid k = .ok (C.valid (bytes k.val))
  encaps : ∀ k c, ext.encaps k c ⦃ r => r.map (fun y => (bytes y.1.val, bytes y.2.val.val)) = C.encaps (bytes k.val) (bytes c.val) ∧
    ∀ y ∈ r, y.1.length < 2 ^ 16 ⦄
  decaps : ∀ s c, ext.decaps s c ⦃ r => r.map (bytes ·.val.val) = C.decaps (bytes s.val) (bytes c.val) ⦄
  sign : ∀ s x m r, ext.sign s x m r ⦃ y => y.map (bytes ·.val) = C.sign (bytes s.val) (bytes x.val) (bytes m.val) (bytes r.val) ⦄
  verify : ∀ k x m s, ext.verify k x m s = .ok (C.verify (bytes k.val) (bytes x.val) (bytes m.val) (bytes s.val))

variable (C : Crypto)
def slice (b : Bytes) (n j : ℕ) : Bytes := (b.drop (n * j)).take n
def xor (a b : Bytes) : Bytes := List.zipWith (· ^^^ ·) a b
def enrolled (seed : Bytes) : Bytes :=
  C.identity (hashed "pingo/enrol-identity" seed 32) ++ C.kemKey (hashed "pingo/enrol-kem" seed 64)
/-- The version, the row and the numbers of its ramp. -/
def head (ρ : Row) : Bytes := let K := rampOf ρ
  1 :: ([ρ.T, ρ.N, ρ.f, ρ.active, ρ.dev1, ρ.dev2, ρ.B4, ρ.level2, ρ.nE, ρ.N, ρ.active, K.s, K.piece.1, K.piece.2, K.noise.1, K.noise.2] ++
    (range 4).map (K.beta.getD · 0)).flatMap (le 8)
def identityOf (desc : Bytes) (j : ℕ) : Bytes := (slice (desc.drop 161) 4160 j).take 2592
def kemOf (desc : Bytes) (j : ℕ) : Bytes := (slice (desc.drop 161) 4160 j).drop 2592
def didOf (desc : Bytes) : Bytes := hashed "pingo/key-description" desc 64
/-- (G0): the row of a description whose keys are valid and distinct. -/
def setup (desc : Bytes) : P Row := do
  let ρ ← orElse .Malformed ((Coin.rows.take 10).find? fun ρ => desc.length = 161 + 4160 * ρ.N ∧ desc.take 161 = head ρ)
  need (∀ j < ρ.N, C.valid (kemOf desc j) ∧ ∀ l < j, kemOf desc j ≠ kemOf desc l ∧ identityOf desc j ≠ identityOf desc l) .Refused
  pure ρ
def context : Bytes := label "pingo/certify"
/-- (G0), (G8) and the record. -/
def verified (desc record cert : Bytes) : P (Row × Record) := do
  let ρ ← setup C desc
  need (record.length = 8224 ∧ cert.length = 4627 * ρ.N) .Malformed
  need (∀ j < ρ.N, C.verify (identityOf desc j) context (hashed "pingo/key-id" record 64 ++ two j) (slice cert 4627 j)) .Test
  let x ← within record record'
  need (x.did = didOf desc) .Refused
  pure (ρ, x)
/-- p, if the record hashes to the kid that the caller names. -/
def underKid {β : Type} (kid record : Bytes) (p : P β) : P β := do
  need (hashed "pingo/key-id" record 64 = kid) .Refused
  p
def tagOf (kid : Bytes) (i : ℕ) (seeds : Bytes) : Bytes := hashed "pingo/key-store" (kid ++ two i ++ seeds) 32
/-- The string on disk (party, record, seeds and tag), under the kid and the party that the caller names. -/
def loaded (desc kid : Bytes) (filed : ℕ) (cert : Bytes) : P (Σ ρ : Row, Record × Keyed ρ) := do
  let all ← get
  let i ← num
  let record ← take 8224
  let seeds ← take (all.length - 8258)
  need (i = filed) .Refused
  let (ρ, x) ← underKid kid record (verified C desc record cert)
  need ((← take 32) = tagOf kid i seeds) .Test
  if h : i < ρ.N then
    let k : Keyed ρ := ⟨x.sid, x.salt, kid, ⟨i, h⟩, fun _ => []⟩
    need (seeds.length = 32 * k.held.length) .Malformed
    pure ⟨ρ, x, { k with seed := fun H => slice seeds 32 (k.held.idxOf H) }⟩
  else throw .Refused

/-- The head of that string: party, kid and record, with no test. -/
def headed : P (ℕ × Bytes × Bytes) := do
  let i ← num
  let record ← take 8224
  pure (i, hashed "pingo/key-id" record 64, record)

/-- The dealer of the seed of the holders H. -/
def dealer (ρ : Row) (H : ℕ) : ℕ := ((range ρ.N).filter H.testBit)[(holderSets ρ).idxOf H % Ramp.holders ρ]!
/-- A run. k holds the party, its seeds so far, and sid and the salt once they are known. own is the last digest sent, part the padded
contribution, and listed the list of round 1 (64 bytes for each party) or of round 3 (8,000 bytes). -/
structure Run (ρ : Row) where
  (desc lasting run : Bytes) (round : ℕ) (k : Keyed ρ) (sent : List (Bytes × Bytes)) (own listed rho part sd : Bytes)
namespace Run
variable {ρ : Row} (s : Run ρ)
def draw (what : Fin 256) (x n : ℕ) : Bytes := hashed "pingo/key-draw" (s.run ++ [what] ++ le 4 x) n
def drawOn (what : Fin 256) (x : Bytes) (n : ℕ) : Bytes := hashed "pingo/key-draw" (s.run ++ [what] ++ x) n
/-- The stream that gives the commitment of party j and then its pad. -/
def sealing (j : ℕ) (sd : Bytes) : Flow := cshake "pingo/key-commit" (s.k.sid ++ two j ++ sd)
def others : List ℕ := (range ρ.N).filter (· ≠ s.k.i)
def keyed (nm : Bytes) (a b : ℕ) (more : Bytes) (y : Bytes × Bytes) : Bytes := nm ++ two a ++ two b ++ more ++ y.1 ++ y.2
def pairRoot (j : ℕ) : Bytes := s.k.root (2 ^ s.k.i.val + 2 ^ j)
def same (a b j : ℕ) (y : Bytes × Bytes) : Bytes := hashed "pingo/key-same" (keyed s.k.sid a b [] y ++ s.pairRoot j) 32
def list : P Bytes := do
  let l ← take (64 * ρ.N)
  need (slice l 64 s.k.i = s.own) .Refused
  pure l
/-- Round 2. -/
def compare : P (Run ρ × Bytes) := do
  let listed ← s.list
  let (seed, got) ← s.others.foldlM (fun (y : (ℕ → Bytes) × List (Bytes × Bytes)) j => do
    let mine := s.k.held.filter (dealer ρ · = j)
    let ct ← take 1568
    let sealed ← take (32 * mine.length)
    let ss ← orElse .Malformed (C.decaps (hashed "pingo/enrol-kem" s.lasting 64) ct)
    let x := keyed (didOf s.desc) j s.k.i (slice listed 64 j) (ct, ss)
    need ((← take 32) = hashed "pingo/key-tag" (x ++ sealed) 32) .Test
    let plain := xor sealed (hashed "pingo/key-pad" x sealed.length)
    pure (fun H => if H ∈ mine then slice plain 32 (mine.idxOf H) else y.1 H, y.2 ++ [(ct, ss)])) (s.k.seed, [])
  done
  let s := { s with listed, k := { s.k with seed, sid := hashed "pingo/key-view" (didOf s.desc ++ listed) 64 } }
  pure (s, s.draw 0 0 64 ++ (s.others.zip got).flatMap fun y => s.same s.k.i y.1 y.1 y.2)
def imageOf (rho : Bytes) (x : Pair) : Common.Vec 6 Fq := (1024 : Fq)⁻¹ • Common.image (Fips204.toMat (matrix rho)) x
def below (f : Flow) : Option (List ℕ) :=
  (draws (firstKept 3 (fun b => if number b % 2 ^ 23 < Common.q then some (number b % 2 ^ 23) else none) f) 1536 0).map (·.1)
def coeffs (x : Pair) : List ℤ := ofFn x.1 ++ ofFn x.2
/-- Round 3: (G3), (G4), the toss, (G5), the commitment to sd, and under its pad the masked fraction and image of the pieces that the party dealt. -/
def commit : P (Run ρ × Bytes) := do
  let coins ← take (64 * ρ.N)
  let sames ← take (32 * s.others.length)
  done
  need ((∀ j < ρ.N, hashed "pingo/key-coin" (didOf s.desc ++ two j ++ slice coins 64 j) 64 = slice s.listed 64 j) ∧
    sames = (s.others.zip s.sent).flatMap fun y => s.same y.1 s.k.i y.1 y.2) .Test
  let toss := hashed "pingo/key-toss" (s.k.sid ++ coins) 96
  let s := { s with rho := toss.take 32, k := { s.k with salt := toss.drop 32 } }
  need (s.k.Good ∧ ∀ A, A.card = ρ.active → s.k.i ∈ A → s.k.Passes A) .Own
  let carried := ∑ V with dealer ρ (word V.1ᶜ) = s.k.i, s.k.draw.piece V
  let stream' (l : String) (j : ℕ) := cshake l (s.k.salt ++ le 8 (2 ^ s.k.i.val + 2 ^ j) ++ s.pairRoot j)
  let sign (j : ℕ) : ℤ := if s.k.i < j then 1 else -1
  let masks ← s.others.mapM fun j => ends (below (stream' "pingo/key-mask" j))
  let fraction := (coeffs carried).mapIdx fun c v =>
    ((v + (s.others.map fun j => sign j * number (read (stream' "pingo/key-fraction" j) (2 * c) 2)).sum) % 1024).toNat
  let image := ofFn fun c => (imageOf s.rho carried c + ((s.others.zip masks).map fun y => (sign y.1 : Fq) * (y.2[c.val]! : ℕ)).sum).val
  let sd := s.drawOn 3 (s.k.root (2 ^ s.k.i.val)) 64
  let own := read (s.sealing s.k.i sd) 0 64
  let part := xor (putBits (.replicate 2816 10) fraction ++ putBits (.replicate 1536 23) image) (read (s.sealing s.k.i sd) 64 7936)
  pure ({ s with part, sd, own }, own ++ part)
/-- Round 4: (G6). -/
def «open» : P (Run ρ × Bytes) := do
  let listed ← take (8000 * ρ.N)
  done
  need (slice listed 8000 s.k.i = s.own ++ s.part) .Refused
  pure ({ s with listed }, s.sd)
/-- Round 5: (G7), the record, the string for the disk and the signature. -/
def certify : P (Bytes × Bytes × Bytes) := do
  let y ← (range ρ.N).mapM fun j => do
    let sd ← take 64
    need (read (s.sealing j sd) 0 64 = (slice s.listed 8000 j).take 64) .Test
    within (xor ((slice s.listed 8000 j).drop 64) (read (s.sealing j sd) 64 7936)) do
      pure (← orElse .Malformed (getBits (.replicate 2816 10) (← take 3520)), ← image')
  done
  let steps := (range 2816).map fun c => (y.map (·.1[c]!)).sum % 1024
  let less := imageOf s.rho (fun c => (steps[c.val]! : ℕ), fun c => (steps[1280 + c.val]! : ℕ))
  let x : Record := ⟨didOf s.desc, s.k.sid, hashed "pingo/key-list" (s.k.sid ++ s.listed) 64, s.k.salt, s.rho, steps,
    ofFn fun c => (((y.map (·.2[c.val]!)).sum : ℕ) - less c).val⟩
  let kid := hashed "pingo/key-id" x.bytes 64
  let sig ← orElse .Own (C.sign (hashed "pingo/enrol-identity" s.lasting 32) context (kid ++ two s.k.i) (s.drawOn 4 kid 32))
  let seeds := s.k.held.flatMap s.k.seed
  pure (x.bytes, two s.k.i ++ x.bytes ++ seeds ++ tagOf kid s.k.i seeds, sig)
def reply : P (Run ρ × Bytes ⊕ Bytes × Bytes × Bytes) :=
  if s.round < 4 then (fun y => .inl ({ y.1 with round := s.round + 1 }, y.2)) <$>
    (if s.round = 1 then s.compare C else if s.round = 2 then s.commit else s.open)
  else .inr <$> s.certify C
end Run
/-- Round 1, on the digest that the caller keeps beside the seed. -/
def begin (seed served : Bytes) (i : ℕ) (desc fresh : Bytes) : P (Σ ρ : Row, Run ρ × Bytes) := do
  let ρ ← setup C desc
  need (didOf desc = served) .Refused
  if h : i < ρ.N ∧ slice (desc.drop 161) 4160 i = enrolled C seed then
    let s : Run ρ := ⟨desc, seed, hashed "pingo/key-run" (seed ++ didOf desc ++ two i ++ fresh) 64, 1, ⟨[], [], [], ⟨i, h.1⟩, fun _ => []⟩, [], [], [], [], [], []⟩
    let own := hashed "pingo/key-coin" (didOf desc ++ two i ++ s.draw 0 0 64) 64
    let mine (H : ℕ) := if dealer ρ H = i then s.draw 1 (s.k.held.idxOf H) 32 else .replicate 32 0
    let y ← s.others.mapM fun j => do
      let l ← orElse .Refused (C.encaps (kemOf desc j) (s.draw 2 j 32))
      let x := Run.keyed (didOf desc) i j own l
      let plain := (s.k.held.filter fun H => dealer ρ H = i ∧ H.testBit j).flatMap mine
      let sealed := xor plain (hashed "pingo/key-pad" x plain.length)
      pure (l, l.1 ++ sealed ++ hashed "pingo/key-tag" (x ++ sealed) 32)
    pure ⟨ρ, { s with own, sent := y.map (·.1), k := { s.k with seed := mine } }, own ++ y.flatMap (·.2)⟩
  else throw .Refused

/-- named, on any bytes, gives the head of the string or refuses a short one. It tests neither tag nor certificate. -/
def Heads : Prop := ∀ [Keys] (x : Slice U8),
  Runs (keygen.named x) (headed (bytes x.val)).run (Res fun r y => (r.1.val, bytes r.2.1.val, bytes r.2.2.val) = y.1)
/-- enrol, digest, verify and load, on any bytes, give these values or refusals. A group that verify gives has the kid that it was given, and a store
that load gives meets the premise of Stores. -/
def Loads : Prop := ∀ [Keys] C, Obeys C → Words64 → Tabulates → ((∀ s, keygen.enrol s ⦃ r => bytes r.val = enrolled C (bytes s.val) ⦄) ∧
    ∀ desc : Slice U8, keygen.digest desc ⦃ r => bytes r.val = didOf (bytes desc.val) ⦄) ∧
  ∀ desc x cert : Slice U8,
    (∀ kid, Runs (keygen.verify desc kid x cert) (underKid (bytes kid.val) (bytes x.val) (verified C (bytes desc.val) (bytes x.val) (bytes cert.val)) []).run
      (Res fun g y => IsRecord g y.1.1 y.1.2 ∧ g.kid = kid)) ∧
    ∀ kid (i : Usize), Runs (keygen.load desc (kid, i) x cert) (loaded C (bytes desc.val) (bytes kid.val) i.val (bytes cert.val) (bytes x.val)).run
      (Res fun s y => IsStore s y.1.1 y.1.2.1 y.1.2.2)

/-- start and reply, in the build with no feature and on any bytes, never panic and give the message or refusal of the text. They fail to end only where a
stream of masks holds too few values below q. Stands says which run a value of the code holds. -/
def Generates : Prop := ∀ [Keys] C, Obeys C → Words64 → Tabulates → ∃ Stands : (ρ : Row) → keygen.KeyGen → Run ρ → Prop,
  (∀ seed served i (desc : Slice U8) fresh, Runs (keygen.KeyGen.start seed served i desc fresh)
    (begin C (bytes seed.val) (bytes served.val) i.val (bytes desc.val) (bytes fresh.val) []).run (Res fun r y => Stands y.1.1 r.1 y.1.2.1 ∧ bytes r.2.val = y.1.2.2)) ∧
  ∀ ρ k s (x : Slice U8), Stands ρ k s → Runs (keygen.KeyGen.reply k x) (s.reply C (bytes x.val)).run (Res fun
    | .Send k' out, (.inl y, _) => Stands ρ k' y.1 ∧ bytes out.val = y.2
    | .Certify record stored sig, (.inr y, _) => (bytes record.val, bytes stored.val.val, bytes sig.val) = y
    | _, _ => False)

def Keying : Prop := Loads ∧ Generates ∧ Heads

end Refine.Pingo
