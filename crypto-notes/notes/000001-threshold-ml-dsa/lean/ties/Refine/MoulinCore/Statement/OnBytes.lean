import Fips204.Statement.Model
import Refine.MoulinCore.Statement.Readings.Fips
/-! # Two calls of the crate meet Verify_internal of FIPS 204 on bytes

The standard is the folder Fips204 at ML-DSA-65, with the hash functions X of the crate as its H and G. Its loops take a bound b.
The claims hold where ExpandA finds its values in 1,344 bytes of each stream (448 turns, above the least bound of the standard) and
SampleInBall ends within 256 bytes. The calls run on the hand-written models of the sponge, on a key as PublicKey::new makes it and on
values in range. The claims are on a formatted message, so the frame of a context and the outer Verify lie outside. No claim
composes them with a coordinator's output, and no bound of a tie rests on them. -/
noncomputable section
namespace Refine.MoulinCore
open Common Fips204 Refine.Moulin Refine.Moulin.Fips Aeneas Aeneas.Std Aeneas.Std.WP Shared.Games _root_.Rust Shared.Games.Rust moulin_core

/-- The two hash functions of the crate, as the standard's. -/
def xof (X : moulin_core.Ext) : Fips204.Xof := ⟨fun y i => X.shake256 y i, fun y i => X.shake128 y i⟩
structure OnBytes : Prop where
  /-- The reading sigOf is Algorithm 27 on strings of 3,309 bytes, and refuses all others. -/
  decodes : ∀ (y : Bytes) (s : Sig), sigOf y = some s ↔ y.length = 3309 ∧ ∃ ct z h, Fips204.sigDecode ml65 y = (ct, z, some h) ∧ s = toSig ct z h
  /-- A signature that the games' verifier accepts, with at most 55 hints, passes Verify_internal in the bytes of sigEncode. -/
  accepted : ∀ (X : Fips204.Xof) (b : Bound) (pk M : Bytes) A (s : Sig), b.ball ≤ 256 → pk.length = 1952 → A ∈ expandA ml65 X b (pkDecode ml65 pk).1 →
    (Fips204.sampleInBall ml65 X b s.ct).isSome → Accepts X.out (toPK pk A) (muOf X.out (toPK pk A) M) s → Common.weight s.h ≤ 55 →
    verifyInternal ml65 X b pk M (Refine.Moulin.sigEncode s) = some true
  /-- The same on a key of the games whose matrix is the expansion of its seed, which is the form of the coordinators' guards. -/
  onGameKey : ∀ (X : moulin_core.Ext) (pk : PK) (M : Bytes) (s : Sig) (b : Bound), Expands X pk.rho pk.A → 448 ≤ b.ntt → b.ball ≤ 256 →
    (Fips204.sampleInBall ml65 (xof X) b s.ct).isSome → Accepts X.H pk (muOf X.H pk M) s → Common.weight s.h ≤ 55 →
    verifyInternal ml65 (xof X) b pk.encode M (Refine.Moulin.sigEncode s) = some true
  /-- What the call signature returns on the mu of M passes Verify_internal on the key's own bytes. -/
  signature : ∀ (X : moulin_core.Ext) k rho A T mu c (z w1 : Slice I64) (x : Vec 5 ℤ) (v : Vec 6 (ZMod 16)) (M : Bytes) (b : Bound),
    PublicKeyIs k rho A T → IntsAre z.val x → (∀ i, |x i| ≤ 4190208) → (IntsAre w1.val fun i => (v i).val) →
    bytes mu.val = muOf X.H ⟨rho, A, high T⟩ M → Expands X rho A → 448 ≤ b.ntt → b.ball ≤ 256 →
    (Fips204.sampleInBall ml65 (xof X) b (bytes c.val)).isSome →
    fips.PublicKey.signature k mu c z w1 ⦃ r => ∀ o ∈ r, verifyInternal ml65 (xof X) b (bytes k.bytes.val) M (bytes o.val) = some true ⦄
  /-- The call verifies accepts exactly what Verify_internal accepts. -/
  verifies : ∀ (X : moulin_core.Ext) k rho A T (M sig : Slice U8) (b : Bound), PublicKeyIs k rho A T → Expands X rho A → 448 ≤ b.ntt → b.ball ≤ 256 →
    (Fips204.sampleInBall ml65 (xof X) b (Fips204.sigDecode ml65 (bytes sig.val)).1).isSome →
    fips.PublicKey.verifies k M sig ⦃ r => (r = true ↔ verifyInternal ml65 (xof X) b (bytes k.bytes.val) (bytes M.val) (bytes sig.val) = some true) ⦄
/-- All premises of signature and verifies hold at once, signature returns bytes, and Verify_internal gives true on them and not on
other bytes that decode. The claim asks one mu and one signature for all messages, so only a hash that ignores the message meets it.
In the proof the hash functions are constant and the key is 0. -/
def OnBytesMet : Prop := ∃ (X : moulin_core.Ext) (k rho A T mu c : _) (z w1 : Slice I64) (x : Vec 5 ℤ) (v : Vec 6 (ZMod 16)) (b : Bound)
  (sig : alloc.vec.Vec U8) (bad : Slice U8),
  PublicKeyIs k rho A T ∧ IntsAre z.val x ∧ (∀ i, |x i| ≤ 4190208) ∧ (IntsAre w1.val fun i => (v i).val) ∧
  (∀ M, bytes mu.val = muOf X.H ⟨rho, A, high T⟩ M) ∧ Expands X rho A ∧ 448 ≤ b.ntt ∧ b.ball ≤ 256 ∧
  (∀ y, (Fips204.sampleInBall ml65 (xof X) b y).isSome) ∧
  fips.PublicKey.signature k mu c z w1 = .ok (some sig) ∧ (sigOf (bytes bad.val)).isSome ∧
  ∀ M : Slice U8, verifyInternal ml65 (xof X) b (bytes k.bytes.val) (bytes M.val) (bytes sig.val) = some true ∧
    verifyInternal ml65 (xof X) b (bytes k.bytes.val) (bytes M.val) (bytes bad.val) ≠ some true
end Refine.MoulinCore
