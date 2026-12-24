import Refine.MoulinMajorityFull.Proof.FipsEncode
import Refine.MoulinMajorityFull.Proof.FipsPure
import Refine.MoulinMajorityFull.Proof.FipsSpec
import Rust.MoulinMajorityFull.Funs.Fips
import Rust.Std.DefaultsSpec
/-! # The claims on fips.rs

H is the table of the first 256 bytes of SHAKE256. A program of the game that calls H has one value at the tables. The
claims that reach SampleInBall take as a premise that these 256 bytes serve it (Fips.Full). -/
open Common MoulinMajority
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Base
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Shared.Games.Rust moulin_majority_full Finset Refine.MoulinMajorityFull.Fips

/-- The transform, its inverse, the entries of the matrix, the products with the matrix and with a challenge,
Challenge::of and PublicKey::new give the game's values. Vectors have their lengths and hold reduced values. The calls
that read a field give it. -/
structure Products : Prop where
  ntt : ∀ n (w : Slice U32) (v : Vec n Fq), Below q w.val v → fips.ntt w ⦃ r => Below q r.val (nttVec v) ⦄
  inverse : ∀ n (w : Slice U32) (v : Vec n Fq), Below q w.val v → fips.inverse_ntt w ⦃ r => Below q r.val (inttVec v) ⦄
  entry : ∀ m rho A (c j : Usize) (c' : Fin (6 * 256)) (j' : Fin 5), MatrixIs m rho A → c.val = c' → j.val = j' →
    fips.Matrix.entry m c j ⦃ x => x.val = (Ntt.ntt (A c'.divNat j') c'.modNat).val ⦄
  apply : ∀ m rho A (v : Slice U32) x, MatrixIs m rho A → Below q v.val x →
    fips.Matrix.apply m v ⦃ r => Below q r.val (A.app x) ⦄ ∧ fips.Matrix.times m v ⦃ r => Below q r.val (A.app x) ⦄
  of : ∀ (a : Array I64 256#usize) c, IntsAre a.val c → fips.Challenge.of a ⦃ r => ChallengeIs r c ⦄
  times : ∀ n ch c (v : Slice U32) (x : Vec n Fq), ChallengeIs ch c → Below q v.val x →
    fips.Challenge.times ch v ⦃ r => Below q r.val (scale c x) ⦄
  new : ∀ m rho A (t : alloc.vec.Vec U32) T, MatrixIs m rho A → Below q t.val T → fips.PublicKey.new m t ⦃ k => PublicKeyIs k rho A T ⦄
  reads : ∀ k : fips.PublicKey, fips.PublicKey.impl.matrix k = ok k.matrix ∧ fips.PublicKey.impl.t k = ok k.t.deref ∧
    fips.PublicKey.impl.bytes k = ok k.bytes ∧ fips.Matrix.impl.rho k.matrix = ok k.matrix.rho

/-- ExpandA, SampleInBall, c~, tr, mu, Verify_internal and the forming of a signature give the game's values at the tables
of X. -/
structure Steps (X : MoulinMajority.Rust.Ext) : Prop where
  /-- expand gives the matrix that the tables hold for ρ. -/
  expand : ∀ rho, fips.Matrix.expand rho ⦃ r => MatrixIs r (_root_.Rust.fixed 32 rho.val) (X.ora (.a (_root_.Rust.fixed 32 rho.val))) ⦄
  ball : ∀ ct, Full (X.H (bytes ct.val)) → fips.ball ct ⦃ r => IntsAre r.val (sampleInBall (X.H (bytes ct.val))) ⦄ ∧
    fips.Challenge.sample ct ⦃ r => ChallengeIs r (sampleInBall (X.H (bytes ct.val))) ⦄
  ctilde : ∀ mu (w1 : Slice I64) (v : Vec 6 (ZMod 16)), (IntsAre w1.val fun i => (v i).val) →
    fips.ctilde mu w1 ⦃ r => bytes r.val = take 48 (X.H (bytes mu.val ++ w1Encode v)) ⦄
  tr : ∀ k rho A T, PublicKeyIs k rho A T → fips.PublicKey.tr k ⦃ r => bytes r.val = take 64 (X.H (⟨rho, A, high T⟩ : PK).encode) ⦄
  mu : ∀ k rho A T M, PublicKeyIs k rho A T →
    fips.PublicKey.mu k M ⦃ r => bytes r.val = Tables.ev X.ora (digest MoulinMajority.hash ⟨rho, A, high T⟩ (bytes M.val)) ⦄
  /-- verifies accepts exactly the bytes that decode to a signature that the game's verify accepts. Bytes of another
  length than 3,309 never reach SampleInBall, so they need no premise. -/
  verifies : ∀ k rho A T M sig, PublicKeyIs k rho A T → (sig.val.length = 3309 → Full (X.H ((bytes sig.val).take 48))) →
    fips.PublicKey.verifies k M sig ⦃ r =>
      (r = true ↔ ∃ s ∈ sigOf (bytes sig.val), Tables.ev X.ora (verify MoulinMajority.hash ⟨rho, A, high T⟩ (bytes M.val) s)) ⦄
  /-- The game's verify is Accepts on the game's mu. -/
  accepts : ∀ pk M s, Tables.ev X.ora (verify MoulinMajority.hash pk M s) = Accepts X.H pk (Tables.ev X.ora (digest MoulinMajority.hash pk M)) s
  /-- signature gives the bytes of the signature with the hints that w1 asks for, if it has at most 55 hints and passes
  Accepts, and else none. Each coefficient of z must be its centred residue mod q, and each value of w1 must lie below
  16. -/
  signature : ∀ k rho A T mu c (z w1 : Slice I64) (x : Vec 5 ℤ) (v : Vec 6 (ZMod 16)), PublicKeyIs k rho A T →
    Full (X.H (bytes c.val)) → IntsAre z.val x → (∀ i, |x i| ≤ 4190208) → (IntsAre w1.val fun i => (v i).val) →
    fips.PublicKey.signature k mu c z w1 ⦃ r => let s := hintedSig X.H ⟨rho, A, high T⟩ (bytes c.val) (modq x) v
      r.map (bytes ·.val) = if #{i | s.h i} ≤ 55 ∧ Accepts X.H ⟨rho, A, high T⟩ (bytes mu.val) s then some (sigEncode s) else none ⦄
/-- sigDecode reads the bytes of sigEncode back, for a c~ of 48 bytes, coefficients of z above -2^19 and at most 2^19, and
at most 55 hints. -/
def Decoded : Prop := ∀ s : Sig, s.ct.length = 48 → (∀ i, -524288 < centred s.z i ∧ centred s.z i ≤ 524288) → #{i | s.h i} ≤ 55 →
  sigOf (sigEncode s) = some s
end Refine.MoulinMajorityFull.Base
