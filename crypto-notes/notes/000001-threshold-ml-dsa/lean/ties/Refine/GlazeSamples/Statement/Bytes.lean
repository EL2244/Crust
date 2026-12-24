import Refine.GlazeSamples.Statement.Wide
import Rust.GlazeSamplesTags.Funs
/-! # Samples, counters and hashes in bytes (section 3 of specs/glaze-lasting-samples.md) -/
noncomputable section
namespace Refine.GlazeSamples.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical
open Common (Bytes)
open Glaze (cshake digest)
open MoulinUnaided.Ring (big)

/-- Samples at n bits each, lowest bit first, with no gap. -/
def samples (n : ℕ) (v : List ℕ) : Bytes := le ((n * v.length + 7) / 8) (Nat.ofDigits (2 ^ n) v)
/-- count samples from bytes of just that length, if the unused bits are zero. -/
def readSamples (n count : ℕ) (b : Bytes) : Option (List ℕ) :=
  if b.length = (n * count + 7) / 8 ∧ number b < 2 ^ (n * count) then some ((List.range count).map fun i => number b / 2 ^ (n * i) % 2 ^ n) else none
/-- A counter t is t one bits and then a zero bit, lowest bit first. These are the bits of a list as a number, and their count. -/
def ones : List ℕ → ℕ | [] => 0 | t :: l => 2 ^ t - 1 + 2 ^ (t + 1) * ones l
def span (l : List ℕ) : ℕ := (l.map (· + 1)).sum
/-- Zero bits fill the last byte. -/
def counters (l : List ℕ) : Bytes := le ((span l + 7) / 8) (ones l)
/-- The bytes hold just n counters, each below 256, with no further byte or one bit. -/
def Counted (n : ℕ) (b : Bytes) (l : List ℕ) : Prop := l.length = n ∧ (∀ t ∈ l, t < 256) ∧ counters l = b
def readCounters (n : ℕ) (b : Bytes) : Option (List ℕ) := if h : ∃ l, Counted n b l then some h.choose else none
/-- The hash of a message. -/
def sums (context : Bytes) (prover verifier : ℕ) (message all : Bytes) : Bytes :=
  digest cshake "glaze-samples/sums" [context, le 1 prover ++ le 1 verifier, message, all]
/-- The words of the code hold these numbers. -/
def Hold (x : List moulin_mpc.ring.int192.I192) (v : List ℕ) : Prop := Bigs x (v.map Nat.cast)
/-- Commit at one place, on [os], the value and the noise: the sample and the rest. -/
def committed (k : Kind) (own : ℤ) (w : ZMod k.p) (noise : ℤ) : ℤ × ℤ :=
  let cm := (own + k.cell * w.val + noise) % Q2; let sample := cm / 2 ^ k.cut
  (sample, cm - (2 ^ k.cut * sample + 2 ^ (k.cut - 1)))

/-- **The calls on bytes**, on all bytes of the lengths named. -/
class Laws [Ext] : Prop where
  commit : ∀ {M} (I : wide.Modulus M) k Is [Modulus.Laws I k Is] (own noise : Slice _) (x : Slice M) o e w, Bigs own.val o → Bigs noise.val e →
    List.Forall₂ Is x.val w → o.length = w.length → e.length = w.length → (∀ y ∈ o ++ e, |y| < 2 ^ 188) → samples.commit I own x noise ⦃ r =>
      let c := (List.range w.length).map fun i => committed k o[i]! w[i]! e[i]!
      Bigs r.samples.val (c.map (·.1)) ∧ Bigs r.rests.val (c.map (·.2)) ⦄
  size : ∀ {M} (I : wide.Modulus M) k Is [Modulus.Laws I k Is] (count : Usize), count.val < 2 ^ 32 →
    samples.bytes I count ⦃ r => r.val = (k.bits * count.val + 7) / 8 ⦄
  pack : ∀ {M} (I : wide.Modulus M) k Is [Modulus.Laws I k Is] (x : Slice _) (out : alloc.vec.Vec U8) v, Hold x.val v → (∀ y ∈ v, y < 2 ^ k.bits) →
    x.length < 2 ^ 32 → out.length < 2 ^ 40 → samples.pack I x out ⦃ r => bytes r.val = bytes out.val ++ samples k.bits v ⦄
  unpack : ∀ {M} (I : wide.Modulus M) k Is [Modulus.Laws I k Is] (b : Slice U8) (count : Usize), count.val < 2 ^ 32 →
    samples.unpack I b count ⦃ r => Option.Rel (fun x v => Hold x.val v) r (readSamples k.bits count.val (bytes b.val)) ⦄
  write : ∀ (c : samples.Counters) (out : alloc.vec.Vec U8), c.length < 2 ^ 32 → out.length < 2 ^ 40 →
    samples.Counters.write c out ⦃ r => bytes r.val = bytes out.val ++ counters (nats c.val) ⦄
  read : ∀ (b : Slice U8) (count : Usize), b.length < 2 ^ 40 → count.val < 2 ^ 32 →
    samples.Counters.read b count ⦃ r => r.map (nats ·.val) = readCounters (20 * ((count.val + 27) / 28)) (bytes b.val) ⦄
  hash : ∀ (context message all : Slice U8) (p v : Usize), context.length < 2 ^ 32 → message.length < 2 ^ 32 → all.length < 2 ^ 32 →
    samples.hash context p v message all ⦃ h => bytes h.val = sums (bytes context.val) p.val v.val (bytes message.val) (bytes all.val) ⦄
  differ : ∀ (a : Std.Array U8 64#usize) (b : Slice U8), samples.differ a b ⦃ r => r.val = 0 ↔ bytes a.val = bytes b.val ⦄
/-- **Readers undo writers**, in the text, and take no other bytes for the same values. -/
def Undone : Prop := (∀ n v, (∀ y ∈ v, y < 2 ^ n) → readSamples n v.length (samples n v) = some v) ∧
  (∀ n count b v, readSamples n count b = some v → samples n v = b ∧ v.length = count ∧ ∀ y ∈ v, y < 2 ^ n) ∧
  (∀ l, (∀ t ∈ l, t < 256) → readCounters l.length (counters l) = some l) ∧ ∀ n b l, readCounters n b = some l → Counted n b l
/-- **A sample fits its bits, and its rest is at most half a step.** -/
def Fitting : Prop := ∀ k, k = onP ∨ k = onQ → ∀ own w noise, let c := committed k own w noise
  0 ≤ c.1 ∧ c.1 < 2 ^ k.bits ∧ -2 ^ (k.cut - 1) ≤ c.2 ∧ c.2 < 2 ^ (k.cut - 1)
def Claim : Prop := (∀ [Ext], Glaze.Words64 → ∀ [Wide.Laws], Laws) ∧ Undone ∧ Fitting

end Refine.GlazeSamples.Packed
