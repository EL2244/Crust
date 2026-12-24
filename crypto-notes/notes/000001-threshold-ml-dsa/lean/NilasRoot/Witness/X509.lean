import NilasRoot.Proof.X509Time
/-! # The X.509 string against the test vectors, and two controls

The two strings are the signed parts of the certificates in the vectors of the crate `nilas-root`, with the 1,952 bytes of
the key left free. -/
namespace NilasRoot.X509
open Common

/-- The `k` bytes of a number, high end first. -/
def be (k n : ℕ) : Bytes := (List.range k).map fun i => byte (n / 256 ^ (k - 1 - i))
def anchor : Anchor := ⟨18, be 20 0xf517dff665d957bd3f068f90d051d4c05d2c96c7 ++ be 20 0x772a6b42f330e42655075f58410025df09a82d25 ++
  be 16 0x7725e38777ca5bd92eadb2371dfe90b9⟩
def head₁ : Bytes := be 50 0x30820914a003020102021455d3e28bb540e7c6dd367294a6a91dab9597880e300b0609608648016503040312302b31293027 ++
    be 50 0x060355042e13203737323565333837373763613562643932656164623233373164666539306239301e170d32373031313530 ++
    be 50 0x38303030305a170d3237303131363038303030305a30818e31818b308188060355042e138180303730373037303730373037 ++
    be 50 0x3037303730373037303730373037303730373037303730373037303730373037303730373037303730373037303730373037 ++
    be 50 0x3037303730373037303730373037303730373037303730373037303730373037303730373037303730373037303730373037 ++
    be 38 0x30373037303730373037303730373037308207b2300b0609608648016503040312038207a100
def tail₁ : Bytes := be 50 0xa3563054300c0603551d130101ff04023000300e0603551d0f0101ff04040302078030130603551d25040c300a06082b0601 ++
    be 38 0x0505070324301f0603551d23041830168014f517dff665d957bd3f068f90d051d4c05d2c96c7
def head₂ : Bytes := be 50 0x30820938a00302010202145c079e9eb337312f7b6914e4145205fea6327b9e300b0609608648016503040312302b31293027 ++
    be 50 0x060355042e132037373235653338373737636135626439326561646232333731646665393062393020170d37303031303130 ++
    be 50 0x30303030305a180f32303530303130313030303030305a30818e31818b308188060355042e13818030373037303730373037 ++
    be 50 0x3037303730373037303730373037303730373037303730373037303730373037303730373037303730373037303730373037 ++
    be 50 0x3037303730373037303730373037303730373037303730373037303730373037303730373037303730373037303730373037 ++
    be 40 0x303730373037303730373037303730373037308207b2300b0609608648016503040312038207a100
def tail₂ : Bytes := be 50 0xa3783076300c0603551d130101ff04023000300e0603551d0f0101ff040403020780301d0603551d250416301406082b0601 ++
    be 50 0x050507030106082b06010505070302301f0603551d23041830168014f517dff665d957bd3f068f90d051d4c05d2c96c73016 ++
    be 22 0x0603551d11040f300d820b6578616d706c652e6f7267
/-- A key for one day in 2027 with no name, and one from 1970 to the first second of 2050 for example.org. -/
def Pins : Prop := ∀ pk : Bytes, pk.length = 1952 →
  string anchor (be 20 0x55d3e28bb540e7c6dd367294a6a91dab9597880e) (List.replicate 64 7) pk ⟨1800000000, 1800086400, []⟩ =
    some (head₁ ++ pk ++ tail₁) ∧
  string anchor (be 20 0x5c079e9eb337312f7b6914e4145205fea6327b9e) (List.replicate 64 7) pk
    ⟨0, 2524608000, be 11 0x6578616d706c652e6f7267⟩ = some (head₂ ++ pk ++ tail₂)
/-- Both ranges are needed. One second past the year 9999 the date is not read back, and neither is a value of 65,536
bytes. -/
def Controls : Prop := readTime (time lastSecond) = some (lastSecond, []) ∧ readTime (time (lastSecond + 1)) = none ∧
  ∀ v : Bytes, v.length = 65536 → value 0x82 (tlv 0x82 v) = some []

/-- The key enters the string whole, and the other bytes depend on its length alone. -/
theorem toBeSigned_key {pk : Bytes} (h : pk.length = 1952) (root serial dates subject more) :
    let z := toBeSigned root serial dates subject (algorithm 18 ++ bits (List.replicate 1952 0)) more
    let n := (tlv 0xa3 (tlv 0x30 more)).length
    toBeSigned root serial dates subject (algorithm 18 ++ bits pk) more =
      z.take (z.length - n - 1952) ++ pk ++ z.drop (z.length - n) := by
  have form : ∃ f : ℕ → Bytes, ∀ k : Bytes, k.length = 1952 →
      toBeSigned root serial dates subject (algorithm 18 ++ bits k) more = f 0 ++ k ++ tlv 0xa3 (tlv 0x30 more) := by
    have a (k : Bytes) (e : k.length = 1952) : tlv 0x30 (algorithm 18 ++ bits k) =
        ([0x30, 0x82, 0x07, 0xb2] ++ algorithm 18 ++ [0x03, 0x82, 0x07, 0xa1, 0]) ++ k := by
      simp [tlv, bits, algorithm, e, byte]
    refine ⟨fun _ => ?_, fun k e => ?_⟩
    swap
    · rw [toBeSigned, a k e, tlv]
      simp only [List.length_append, e]
      simp only [← List.append_assoc, ← List.cons_append]
      rfl
  obtain ⟨f, e⟩ := form
  intro z n
  have ez : z = f 0 ++ List.replicate 1952 0 ++ tlv 0xa3 (tlv 0x30 more) := e _ (List.length_replicate ..)
  have l : z.length = (f 0).length + 1952 + n := by rw [ez, List.length_append, List.length_append, List.length_replicate]
  rw [e pk h, l, show (f 0).length + 1952 + n - n - 1952 = (f 0).length by omega,
    show (f 0).length + 1952 + n - n = (f 0 ++ List.replicate 1952 0).length by rw [List.length_append, List.length_replicate]; omega,
    ez, List.drop_left, List.append_assoc (f 0) (List.replicate 1952 0), List.take_left]
theorem pins : Pins := fun pk h => by
  constructor <;> rw [string, if_pos ⟨by decide, by decide, by decide +kernel, by decide +kernel, h⟩, toBeSigned_key h] <;>
    refine congrArg some (congrArg₂ (· ++ pk ++ ·) ?_ ?_) <;> decide +kernel
theorem controls : Controls :=
  ⟨by decide +kernel, by decide +kernel, fun v h => by simp [value, element, tlv, length, byte, h]⟩
end NilasRoot.X509
