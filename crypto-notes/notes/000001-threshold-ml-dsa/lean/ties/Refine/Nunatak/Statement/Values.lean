import Rust.Nunatak.Funs.Online
import Rust.Nunatak.Funs.Pieces
import Rust.Nunatak.Funs.Adder
import Rust.Std.Bytes
import Refine.Mldsa.Abs
import Fips204.Statement.Model
import Nunatak.Statement
import Refine.Nunatak.Field
/-!
# Values of the crate nunatak, read as values of the model

A vector of the crate is flat, as a vector of the model: coefficient k of polynomial i stands at place 256 i + k. Rust.Below
m l x says that the words l are the residues x modulo m, in [0, m), and IntsAre that signed words are the integers x.
The hash H is SHAKE256, which the crate calls through mldsa.
-/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol

/-! ## Vectors, keys and tags -/

/-- The words l are the values x. -/
def Fins {ty : UScalarTy} {n m : ℕ} (l : List (UScalar ty)) (x : Fin n → Fin m) : Prop :=
  nats l = List.ofFn fun i => (x i).val
/-- Two vectors of words hold a pair modulo q. -/
def IsPair (a b : List U32) (v : ModPair) : Prop := Below q a v.1 ∧ Below q b v.2
abbrev RustTag := Std.Array U32 9#usize
def IsTag (t : RustTag) (x : Tag) : Prop := Below q t.val x
def IsTags (l : List RustTag) (U : Fin 256 → Tag) : Prop := l.length = 256 ∧ ∀ k : Fin 256, IsTag l[k.val]! (U k)
/-- The rows of χ one after the other, each with its 1280 columns for ψ and then its 1536 columns for ψ'. -/
def chiWords (χ : Chi) : List ℕ :=
  (List.ofFn fun r => List.ofFn (fun i => ((χ r).1 i).val) ++ List.ofFn fun k => ((χ r).2 k).val).flatten
def IsChi (c : nunatak.tags.Chi) (χ : Chi) : Prop := nats c.values.val = chiWords χ
/-- The element of the field that four words hold, low word first. -/
def gf (x : nunatak.field.Gf256) : GF := gfOf (Nat.ofDigits (2 ^ 64) (nats x.val))
/-- A piece of a nonce: ⌊X/8⌋ and X mod 8. -/
def IsNonce (p : nunatak.pieces.NoncePiece) (x : NoncePiece) : Prop :=
  nats p.y.val = List.ofFn (fun i => (x i).val / 8) ∧ Below 8 p.dither.val (dither x)
def IsAttempt (p : nunatak.pieces.AttemptPiece) (a : AttemptPiece) : Prop :=
  IntsAre p.mask.val (maskOf a) ∧ IntsAre p.mask2.val (mask'Of a) ∧ Fins p.dither2.val (dither'Of a)
/-- A challenge: entries of size at most one, and at most 49 of them not zero. -/
def Ball (c : Fin 256 → ℤ) : Prop := (∀ k, (c k).natAbs ≤ 1) ∧ ∑ k, (c k).natAbs ≤ 49
def IsChallenge (p : Mldsa.Poly) (c : Fin 256 → ℤ) : Prop := Below q p.val (fun k => (c k : Fq)) ∧ Ball c
/-- The matrix holds the transform of A. -/
def IsMat (m : mldsa.ring.Matrix) (A : Mat) : Prop :=
  ∃ T : Vector (Vector Fips204.Rq 5) 6, Mldsa.IsMatrix m T ∧ Fips204.toMat T = A
/-- The expanded public key of ρ, A and t. -/
def IsKey (k : mldsa.verify.PublicKey) (a : Rho × Mat) (t : Vec 6 Fq) : Prop :=
  k.set = .MlDsa65 ∧ Mldsa.IsPublic k (PK.of a t).encode ∧ IsMat k.a a.2

/-! ## The hash -/

/-- The first 256 bytes of SHAKE256. -/
abbrev H : Bytes → Out := Fips204.real.out
/-- μ of a formatted message: the model's digest under H. -/
def muOf (a : Rho × Mat) (t : Vec 6 Fq) (msg : Bytes) : Bytes := take 64 (H (take 64 (H (PK.of a t).encode) ++ msg))
/-- w₁, c~ and c: the model's challengeOf under H. -/
def challengeAt (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Challenge := (w1, ctOf H mu w1, cOf H mu w1)
/-- The stock verifier of the model accepts, under H. -/
def Accepts (a : Rho × Mat) (t : Vec 6 Fq) (msg : Bytes) (σ : Sig) : Prop :=
  LowerBounds.Exact.law (accepts (LowerBounds.Exact.fixedHash H) 55 (PK.of a t) msg σ) = PMF.pure True
/-- A flat vector as polynomials. -/
def polys {n : ℕ} {α : Type} (v : Vec n α) : Vector (Vector α 256) n :=
  Vector.ofFn fun r => Vector.ofFn fun k => v (finProdFinEquiv (r, k))
/-- sigEncode of FIPS 204. -/
def sigBytes (σ : Sig) : Bytes := Fips204.sigEncode Fips204.ml65 σ.ct (polys (centred σ.z)) (polys σ.h)

/-! ## Messages as bytes -/

/-- Value i of b bits from place a of the bytes, low end first. -/
def bitsAt (b : ℕ) (x : Bytes) (a i : ℕ) : ℕ := number (x.drop a) / 2 ^ (b * i) % 2 ^ b
def tagBytes (τ : Tag) : Bytes := bitPack 24 fun r => (τ r).val
def fieldBytes (y : GF) : Bytes := le 32 (gfCode y)
def fieldAt (x : Bytes) (a : ℕ) : GF := gfOf (number ((x.drop a).take 32))
/-- Values modulo q of b bits each, or none if one is q or more. -/
def residuesAt (b n : ℕ) (x : Bytes) (a : ℕ) : Option (Fin n → Fq) :=
  if ∀ i < n, bitsAt b x a i < q then some fun i => (bitsAt b x a i : Fq) else none
/-- The bodies of messages 1 to 4, without their MACs. -/
def body1 (m : Msg1 etaMac) : Bytes := bitPack 4 (fun k => (m.1 k).val) ++ fieldBytes m.2
def body2 (m : Msg2 etaMac) : Bytes :=
  bitPack 4 (fun k => (m.1 k).val) ++ fieldBytes m.2.1 ++ bitPack 16 fun k => (m.2.2 k).val
def body3 (m : Msg3) : Bytes := bitPack 23 (fun k => (m.1.2 k).val) ++ bitPack 23 (fun i => (m.1.1 i).val) ++ tagBytes m.2
def body4 : Option Msg4 → Bytes
  | none => [0]
  | some (lo, psi, τ, u, m) => 1 :: (bitPack 7 (fun k => (lo k).val) ++ bitPack 23 (fun i => (psi i).val) ++ tagBytes τ ++
      bitPack 3 (fun i => (u i).val) ++ bitPack 9 fun i => (m i + 171).toNat)
/-- Messages 1 and 2 as the crate reads them. All bytes of the right length name one. -/
def read1 (x : Bytes) : Msg1 etaMac := (fun k => (bitsAt 4 x 0 k : ZMod 16), fieldAt x 768)
def read2 (x : Bytes) : Msg2 etaMac :=
  (fun k => (bitsAt 4 x 0 k : ZMod 16), fieldAt x 768, fun k => Fin.ofNat _ (bitsAt 16 x 800 k))
/-- Message 3, or none if a value is q or more. -/
def read3 (x : Bytes) : Option Msg3 := do
  pure ((← residuesAt 23 _ x 4416, ← residuesAt 23 _ x 0), ← residuesAt 24 _ x 8096)
/-- A release after the top bits hi, or none if a value of ψ'_B, ψ_B or the tag is q or more, or a mask is out of range. -/
def read4 (hi : Vec 6 (Fin (2 ^ 16))) (x : Bytes) : Option Msg4 :=
  if (∀ k : Fin (6 * 256), 128 * (hi k).val + bitsAt 7 x 1 k < q) ∧ ∀ i < 5 * 256, bitsAt 9 x 5532 i < 342 then do
    pure (fun k => Fin.ofNat _ (bitsAt 7 x 1 k), ← residuesAt 23 _ x 1345, ← residuesAt 24 _ x 5025,
      fun i => (bitsAt 3 x 5052 i : ZMod 8), fun i => (bitsAt 9 x 5532 i : ℤ) - 171)
  else none

/-- Words have 64 bits. -/
def Words64 : Prop := System.Platform.numBits = 64

end Refine.Nunatak
