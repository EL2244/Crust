import Refine.Pingo.Statement.Keys
import Rust.PingoBound.Funs
/-! # Key generation in the bound forms

The changes that section 13 of specs/pingo.md makes to the rounds of Statement.Keys, as a text of the tie. The limits in the head of that file
stand, but here the run also hashes the digest of the build, sd names the contribution, and the specification bears copied runs. No claim says what such
runs show, that a test has no early exit or that round 3 hides a failed draw, or that the string of round 5 loads. The coordinator's part is outside. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Coin (Row)
open Glaze (Runs)
open List (ofFn range)
namespace BoundKeys
variable (C : Crypto)

/-- (G0): the first byte names a bound form, and the rest is read as in the plain form. -/
def setup (desc : Bytes) : P Row := do
  need (desc.head? = some 2 ∨ desc.head? = some 3) .Malformed
  Pingo.setup C (1 :: desc.drop 1)
def verified (desc record cert : Bytes) : P (Row × Record) := do
  let ρ ← setup C desc
  need (record.length = 8224 ∧ cert.length = 4627 * ρ.N) .Malformed
  need (∀ j < ρ.N, C.verify (identityOf desc j) context (hashed "pingo/key-id" record 64 ++ two j) (slice cert 4627 j)) .Test
  let x ← within record record'
  need (x.did = didOf desc) .Refused
  pure (ρ, x)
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
/-- Round 1, on bytes that hash the digest bd of the build. -/
def begin (seed served : Bytes) (i : ℕ) (desc bd fresh : Bytes) : P (Σ ρ : Row, Run ρ × Bytes) := do
  let ρ ← setup C desc
  need (didOf desc = served) .Refused
  if h : i < ρ.N ∧ slice (desc.drop 161) 4160 i = enrolled C seed then
    let run := hashed "pingo/key-run" (seed ++ didOf desc ++ two i ++ hashed "pingo/key-build" (seed ++ bd ++ fresh) 64) 64
    let s : Run ρ := ⟨desc, seed, run, 1, ⟨[], [], [], ⟨i, h.1⟩, fun _ => []⟩, [], [], [], [], [], []⟩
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

variable {ρ : Row} (s : Run ρ)
def veil (which : Fin 256) (nm : Bytes) (i : ℕ) (more toward : Bytes) : Bytes := hashed "pingo/key-veil" ([which] ++ nm ++ two i ++ more ++ toward) 64
def xorAll (l : List Bytes) : Bytes := l.foldl xor (.replicate 32 0)
/-- Round 2: the coin leaves under the values same that the run expects. -/
def compare : P (Run ρ × Bytes) := do
  let all ← get
  let (s, out) ← s.compare C
  let parcels := hashed "pingo/key-parcels" (s.k.sid ++ two s.k.i ++ all.drop (64 * ρ.N)) 64
  pure (s, xor (out.take 64) (veil 0 s.k.sid s.k.i parcels ((s.others.zip s.sent).flatMap fun y => s.same y.1 s.k.i y.1 y.2)) ++ out.drop 64)
/-- Round 3, with no key check. A piece whose draw fails is zero, and sd names the contribution. -/
def commit : P (Run ρ × Bytes) := do
  let coins ← take (64 * ρ.N)
  let sames ← take (32 * s.others.length)
  done
  need ((∀ j < ρ.N, hashed "pingo/key-coin" (didOf s.desc ++ two j ++ slice coins 64 j) 64 = slice s.listed 64 j) ∧
    sames = (s.others.zip s.sent).flatMap fun y => s.same y.1 s.k.i y.1 y.2) .Test
  let toss := hashed "pingo/key-toss" (s.k.sid ++ coins) 96
  let s := { s with rho := toss.take 32, k := { s.k with salt := toss.drop 32 } }
  let carried := ∑ V with dealer ρ (word V.1ᶜ) = s.k.i, (s.k.piece V).getD 0
  let stream' (l : String) (j : ℕ) := cshake l (s.k.salt ++ le 8 (2 ^ s.k.i.val + 2 ^ j) ++ s.pairRoot j)
  let sign (j : ℕ) : ℤ := if s.k.i < j then 1 else -1
  let masks ← s.others.mapM fun j => ends (Run.below (stream' "pingo/key-mask" j))
  let fraction := (Run.coeffs carried).mapIdx fun c v =>
    ((v + (s.others.map fun j => sign j * number (read (stream' "pingo/key-fraction" j) (2 * c) 2)).sum) % 1024).toNat
  let image := ofFn fun c => (Run.imageOf s.rho carried c + ((s.others.zip masks).map fun y => (sign y.1 : Fq) * (y.2[c.val]! : ℕ)).sum).val
  let op := putBits (.replicate 2816 10) fraction ++ putBits (.replicate 1536 23) image
  let sd := s.drawOn 3 (hashed "pingo/key-state" (s.k.root (2 ^ s.k.i.val) ++ op) 64) 64
  let own := read (s.sealing s.k.i sd) 0 64
  let part := xor op (read (s.sealing s.k.i sd) 64 7936)
  pure ({ s with part, sd, own }, own ++ part)
def gate (a b j : ℕ) : Bytes :=
  hashed "pingo/key-gate" (hashed "pingo/key-list" (s.k.sid ++ s.listed) 64 ++ two a ++ two b ++ s.pairRoot j) 32
/-- Round 4: sd leaves under the gates that the run expects, and a gate for each other party follows. -/
def «open» : P (Run ρ × Bytes) := do
  let (s, sd) ← s.open
  pure (s, xor sd (veil 1 (hashed "pingo/key-list" (s.k.sid ++ s.listed) 64) s.k.i [] (s.others.flatMap fun j => gate s j s.k.i j)) ++
    s.others.flatMap fun j => gate s s.k.i j j)
/-- Round 5: (G10), (G7) and (G5). The code runs (G5) before it signs, and both failures give the same refusal. -/
def certify : P (Bytes × Bytes × Bytes) := do
  let sds ← take (64 * ρ.N)
  let gates ← take 32
  done
  need (gates = xorAll (s.others.map fun j => gate s j s.k.i j)) .Test
  let y ← within sds (s.certify C)
  need (s.k.Good ∧ ∀ A, A.card = ρ.active → s.k.i ∈ A → s.k.Passes A) .Own
  pure y
def reply : P (Run ρ × Bytes ⊕ Bytes × Bytes × Bytes) :=
  if s.round < 4 then (fun y => .inl ({ y.1 with round := s.round + 1 }, y.2)) <$>
    (if s.round = 1 then compare C s else if s.round = 2 then commit s else «open» s)
  else .inr <$> certify C s

/-- The byte that names a form. -/
def byte : key.bound.Form → Fin 256 | .Bound => 2 | .Late => 3

/-- verify and load, on any bytes, give these values or refusals, with the form that the description names. A group that verify gives has the
kid that it was given. The key of a store is the plain key of Stores, beside the form and the digest of the build. -/
def Loads : Prop := ∀ [Keys] C, Obeys C → Words64 → Tabulates → (∀ desc x cert : Slice U8,
    (∀ kid, Runs (keygen.bound.verify desc kid x cert)
      (underKid (bytes kid.val) (bytes x.val) (verified C (bytes desc.val) (bytes x.val) (bytes cert.val)) []).run
      (Res fun g y => IsRecord g.inner.val y.1.1 y.1.2 ∧ (bytes desc.val).head? = some (byte g.form) ∧ g.inner.val.kid = kid)) ∧
    ∀ kid (i : Usize) bd, Runs (keygen.bound.load desc (kid, i) x cert bd) (loaded C (bytes desc.val) (bytes kid.val) i.val (bytes cert.val) (bytes x.val)).run
      (Res fun s y => IsStore s.inner y.1.1 y.1.2.1 y.1.2.2 ∧ (bytes desc.val).head? = some (byte s.form) ∧ s.build = bd)) ∧
  ∀ s set r, key.Store.key s.inner set = .ok r → key.bound.Store.key s set ⦃ y => match y, r with
    | .Ok k, .Ok k' => k.inner.val = k' ∧ k.form = s.form ∧ k.build = s.build
    | .Err e, .Err e' => e = e'
    | _, _ => False ⦄
/-- start and reply, in the build with no feature and on any bytes, never panic and give the message or refusal of the text. They fail to end only
where a stream of masks holds too few values below q. -/
def Generates : Prop := ∀ [Keys] C, Obeys C → Words64 → Tabulates → ∃ Stands : (ρ : Row) → keygen.bound.KeyGen → Run ρ → Prop,
  (∀ seed served i (desc : Slice U8) bd fresh, Runs (keygen.bound.KeyGen.start seed served i desc bd fresh)
    (begin C (bytes seed.val) (bytes served.val) i.val (bytes desc.val) (bytes bd.val) (bytes fresh.val) []).run
      (Res fun r y => Stands y.1.1 r.1 y.1.2.1 ∧ bytes r.2.val = y.1.2.2)) ∧
  ∀ ρ k s (x : Slice U8), Stands ρ k s → Runs (keygen.bound.KeyGen.reply k x) (reply C s (bytes x.val)).run (Res fun
    | .Send k' out, (.inl y, _) => Stands ρ k' y.1 ∧ bytes out.val = y.2
    | .Certify record stored sig, (.inr y, _) => (bytes record.val, bytes stored.val.val, bytes sig.val) = y
    | _, _ => False)
def Keying : Prop := Loads ∧ Generates

end BoundKeys
end Refine.Pingo
