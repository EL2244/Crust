import Refine.MoulinCore.Statement.Readings.Codes
import Refine.MoulinCore.Statement.Readings.Fips
import Refine.MoulinCore.Statement.Readings.Signing
import Refine.MoulinCore.Statement.Streams
open Common Moulin Moulin.Proof MoulinMajority
/-! # Inputs that meet the premises of some claims, and values that the calls give -/
noncomputable section
namespace Refine.MoulinCore
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Rust Shared.Games moulin_core Refine.Moulin Refine.Moulin.Fips Finset Refine.MoulinCore.Keccak

/-- SHAKE256 of no parts opens a formed stream, and join takes it to formed lanes. -/
def FormedMet : Prop := ∀ _ : moulin_core_hash.Ext, ∃ p s v f, p.val = [] ∧ moulin_core_hash.hash.shake 136#usize p = ok s ∧ Formed s ∧
  s.sponge.at.val = 136 ∧ v.val = [s] ∧ moulin_core_hash.hash.Four.join v = ok f ∧ FourFormed f
/-- The first 8 bytes of SHA3-512 and of the SHAKE functions on no bytes, of NIST's third sample of cSHAKE256, and of its
fourth sample of KMACXOF256. -/
def Answers : Prop := (List.ofFn (standard.hash [])).take 8 = [0xa6, 0x9f, 0x73, 0xcc, 0xa2, 0x3a, 0x9a, 0xc5] ∧
  (standard.shake128 []).first 8 = [0x7f, 0x9c, 0x2b, 0xa4, 0xe8, 0x8f, 0x82, 0x7d] ∧
  (standard.shake256 []).first 8 = [0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13] ∧
  (standard.g (text "Email Signature") [0, 1, 2, 3]).first 8 = [0xd0, 0x08, 0x82, 0x8e, 0x2b, 0x80, 0xac, 0x9d] ∧
  (standard.prf ((List.range 32).map fun i => .ofNat 256 (0x40 + i)) (text "My Tagged Application") [0, 1, 2, 3]).first 8 =
    [0x17, 0x55, 0x13, 0x3f, 0x15, 0x34, 0x75, 0x2a]
/-- SHAKE128 serves ExpandA at the seed 0. -/
def ExpandsMet : Prop := ∃ A, Expands standard 0 A
/-- Three bytes 255, the byte 5, and zeros. -/
def five : Xof := fun i => if i < 3 then 255 else if i = 3 then 5 else 0
/-- Both primes have candidates of 3 or 6 bytes. draw refuses the first candidate of five and gives the second, it gives the
modulus on bytes 255, and draws_into takes the value 5 away from 0. -/
def DrawsMet : Prop := Tries q ∧ Tries Moulin.P ∧ ∀ _ : moulin_core.Ext, ∃ s s' t t', Unread s five ∧
  hash.Stream.draw 3#usize s 8380417#u64 23#u32 = ok (5#u64, s') ∧ Unread t (fun _ => 255) ∧
  hash.Stream.draw 3#usize t 8380417#u64 23#u32 = ok (8380417#u64, t') ∧
  ∃ v into starts adds r, v.val = [s] ∧ into.val = [0#u32] ∧ starts.val = [0#usize] ∧ adds.val = [false] ∧
    hash.draws_into field.Fq.Insts.Moulin_coreFieldScalar v 1#usize into starts adds = ok r ∧ r.val = [8380412#u32]
/-- The decoders find a part of one byte and an empty part, and refuse other counts and lengths. spans_most refuses a length that is
written with a leading zero. -/
def SpansMet : Prop := ∃ b b' l l' : Slice _, bytes b.val = [1, 8, 7, 1, 0] ∧ bytes b'.val = [2, 0, 8, 7] ∧ nats l.val = [1, 0] ∧
  nats l'.val = [0, 1] ∧ (∀ r ∈ [hash.spans b 2#usize, hash.spans_most b 3#usize, hash.spans_as b l],
    ∃ v, r = ok (some v) ∧ Parts (bytes b.val) v.val [[7], []]) ∧
  ∀ r ∈ [hash.spans b 3#usize, hash.spans_most b 1#usize, hash.spans_as b l', hash.spans_most b' 3#usize], r = ok none
/-- At the points 1, 2 and 3 the values 7, 9 and 11 open to 5 at degree 1, and the values 7, 9 and 12 do not open. -/
def OpensMet : Prop := ∃ (p : Slice U8) (x y : Slice U32) (v : alloc.vec.Vec U32), nats p.val = [1, 2, 3] ∧ nats x.val = [7, 9, 11] ∧
  nats y.val = [7, 9, 12] ∧ nats v.val = [5] ∧
  (do let fit ← shamir.Fit.at_zero field.Fq.Insts.Moulin_coreFieldScalar p 1#usize
      shamir.Fit.open field.Fq.Insts.Moulin_coreFieldScalar fit x) = ok (some v) ∧
  (do let fit ← shamir.Fit.at_zero field.Fq.Insts.Moulin_coreFieldScalar p 1#usize
      shamir.Fit.open field.Fq.Insts.Moulin_coreFieldScalar fit y) = ok none
/-- The small set for keys of FIPS 204 meets the premises of the claims on offsets and on the statistic. -/
def RowMet : Prop := ∃ k, params.FIPS_SMALL = ok k ∧ Gate.RowIs k Class.c32.row ∧ k.margin.val = 122 ∧
  Class.c32.row.near = 122 ∧ 0 < Class.c32.row.sc1 ∧ Class.c32.row.sc1 ≤ 4096 ∧ Class.c32.row.sc2 ≤ 4096
/-- The values 1 and q - 1 are written in six bytes and read back. fits accepts these bytes, and refuses six bytes 255. -/
def PackingMet : Prop := ∃ (x : Slice U32) (w : alloc.vec.Vec U8) (r : alloc.vec.Vec U32) (l : Slice pack.Vector) (bad : Slice U8),
  nats x.val = [1, 8380416] ∧ pack.write_values field.Fq.Insts.Moulin_coreFieldScalar x = ok w ∧ bytes w.val = [1, 0, 0, 0, 240, 63] ∧
  pack.read_values field.Fq.Insts.Moulin_coreFieldScalar w.deref = ok r ∧ r.val = x.val ∧ l.val = [⟨2#usize, 23#u32, 8380417#u64⟩] ∧
  pack.fits l w.deref = ok true ∧ bytes bad.val = List.replicate 6 255 ∧ pack.fits l bad = ok false
/-- The wide mask meets the premises of sample, which gives 0 on bytes 255. -/
def GaussMet : Prop := ∀ _ : moulin_core.Ext, ∃ law s v, gauss.widths.WIDE_MASK = ok law ∧ law.draws.val ≤ 20 ∧
  (Draw.weightsOf law).sum * 155 < 2 ^ 62 ∧ (∀ j (h : j < s.val.length), Unread s.val[j] fun _ => 255) ∧
  gauss.sample s law 1#usize = ok v ∧ ints (show alloc.vec.Vec I64 from v).val = [0]
/-- At each of the functions, pick returns on the table of a matrix and the phases 0, and factors_on returns on the challenge 0. -/
def PicksMet : Prop := ∀ _ : moulin_core.Ext, ∃ t A mu x o k c d v, Steer.TableIs t A ∧ Steer.Phased x.val 0 ∧
  pick.pick t 122#i32 mu x = ok o ∧ params.FIPS_SMALL = ok k ∧ IntsAre c.val (0 : Fin 256 → ℤ) ∧
  Below Moulin.P d.val (0 : Fin 2816 → Fp) ∧ statistic.factors_on .Scaled k c c d = ok v ∧ v.val.length = 3201
/-- At some functions, pick gives an offset with a challenge of weight 49. -/
def PickedMet : Prop := ∃ (_ : moulin_core.Ext) (t A mu x p : _), Steer.TableIs t A ∧ Steer.Phased x.val 0 ∧
  pick.pick t 122#i32 mu x = ok (some p) ∧ (ints p.c.val).countP (· ≠ 0) = 49
/-- At some functions, a key from expand and new gives a signature with one hint, which verifies accepts. Under another
commitment hash signature gives none, and verifies refuses some bytes that decode. The functions are constant, so the
signature passes on every message, and the witness has A, t and z zero. -/
def SignsMet : Prop := ∃ (X : moulin_core.Ext) (rho m t k A T mu c c' : _) (z w1 : Slice I64) (x : Vec 5 ℤ) (v : Vec 6 (ZMod 16))
  (sig : alloc.vec.Vec U8) (bad : Slice U8), Expands X (_root_.Rust.fixed 32 rho.val) A ∧ fips.Matrix.expand rho = ok m ∧
  fips.PublicKey.new m t = ok k ∧ PublicKeyIs k (_root_.Rust.fixed 32 rho.val) A T ∧ IntsAre z.val x ∧ (∀ i, |x i| ≤ 4190208) ∧
  (IntsAre w1.val fun i => (v i).val) ∧ fips.PublicKey.signature k mu c z w1 = ok (some sig) ∧
  (∃ s ∈ sigOf (bytes sig.val), #{i | s.h i} = 1) ∧ fips.PublicKey.signature k mu c' z w1 = ok none ∧
  (sigOf (bytes bad.val)).isSome ∧ ∀ M, fips.PublicKey.verifies k M sig.deref = ok true ∧ fips.PublicKey.verifies k M bad = ok false

structure Met : Prop where
  formed : FormedMet
  values : Answers ∧ ExpandsMet
  draws : DrawsMet
  spans : SpansMet
  opens : OpensMet
  row : RowMet
  packing : PackingMet
  gauss : GaussMet
  picks : PicksMet ∧ PickedMet
  signs : SignsMet
end Refine.MoulinCore
