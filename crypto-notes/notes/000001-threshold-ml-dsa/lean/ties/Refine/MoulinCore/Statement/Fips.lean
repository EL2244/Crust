import Refine.MoulinCore.Statement.Readings.Fips
open Common
/-! # Claims on the steps of ML-DSA-65

H is the first 256 bytes of SHAKE256. -/
noncomputable section
namespace Refine.MoulinCore
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games _root_.Rust Shared.Games.Rust moulin_core Refine.Moulin Refine.Moulin.Fips Finset

/-- The transforms mod q, and the products that are taken on them. -/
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
  /-- sigDecode reads the bytes of sigEncode back. -/
  decoded : ∀ s : Sig, s.ct.length = 48 → (∀ i, -524288 < centred s.z i ∧ centred s.z i ≤ 524288) → #{i | s.h i} ≤ 55 →
    sigOf (sigEncode s) = some s

/-- ExpandA, SampleInBall, the commitment hash, tr, mu, Verify_internal and sigEncode. -/
structure Steps (X : moulin_core.Ext) : Prop where
  expand : ∀ rho A, Expands X (_root_.Rust.fixed 32 rho.val) A → fips.Matrix.expand rho ⦃ r => MatrixIs r (_root_.Rust.fixed 32 rho.val) A ⦄
  ball : ∀ ct, fips.ball ct ⦃ r => IntsAre r.val (sampleInBall (X.H (bytes ct.val))) ⦄ ∧
    fips.Challenge.sample ct ⦃ r => ChallengeIs r (sampleInBall (X.H (bytes ct.val))) ⦄
  ctilde : ∀ mu (w1 : Slice I64) (v : Vec 6 (ZMod 16)), (IntsAre w1.val fun i => (v i).val) →
    fips.ctilde mu w1 ⦃ r => bytes r.val = take 48 (X.H (bytes mu.val ++ w1Encode v)) ⦄
  tr : ∀ k rho A T, PublicKeyIs k rho A T → fips.PublicKey.tr k ⦃ r => bytes r.val = take 64 (X.H (⟨rho, A, high T⟩ : PK).encode) ⦄
  mu : ∀ k rho A T M, PublicKeyIs k rho A T →
    fips.PublicKey.mu k M ⦃ r => bytes r.val = muOf X.H ⟨rho, A, high T⟩ (bytes M.val) ⦄
  verifies : ∀ k rho A T M sig, PublicKeyIs k rho A T → fips.PublicKey.verifies k M sig ⦃ r => (r = true ↔
    ∃ s ∈ sigOf (bytes sig.val), Accepts X.H ⟨rho, A, high T⟩ (muOf X.H ⟨rho, A, high T⟩ (bytes M.val)) s) ⦄
  /-- signature gives the bytes of the signature with the hints that w1 asks for, if it has at most 55 hints and is
  accepted, and else none. Each x i is the least of its class mod q. -/
  signature : ∀ k rho A T mu c (z w1 : Slice I64) (x : Vec 5 ℤ) (v : Vec 6 (ZMod 16)), PublicKeyIs k rho A T →
    IntsAre z.val x → (∀ i, |x i| ≤ 4190208) → (IntsAre w1.val fun i => (v i).val) →
    fips.PublicKey.signature k mu c z w1 ⦃ r => let s := hintedSig X.H ⟨rho, A, high T⟩ (bytes c.val) (modq x) v
      r.map (bytes ·.val) = if #{i | s.h i} ≤ 55 ∧ Accepts X.H ⟨rho, A, high T⟩ (bytes mu.val) s then some (sigEncode s) else none ⦄
end Refine.MoulinCore
