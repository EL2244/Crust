import Refine.GlazeSamples.Statement.Wide
import Refine.MoulinUnaided.Statement.EngineText
/-! # Streams of leaves, their scan and the public vectors (sections 2 and 5 of specs/glaze-lasting-samples.md)

The streams are TurboSHAKE256 after a prefix, as in Refine.GlazeLasting. No claim says that two labels give two streams. -/
noncomputable section
namespace Refine.GlazeSamples.Vector
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical
open Common (Bytes)
open Mldsa (read)
open Glaze (Flow Runs)
open GlazeJoined (zeros)
open GlazeLasting (IsPrefix AtBlock prefixOf turbo)
open MoulinUnaided.Ring (big)

/-- Word n of a stream, and the stream from byte i on. -/
def word (f : Flow) (n : ℕ) : ℕ := number (read f (8 * n) 8)
def after (f : Flow) (i : ℕ) : Flow := fun j => f (i + j)
/-- The number t of a stream, if it lies below Q2. A block of 136 bytes holds six numbers of 22 bytes, and four bytes that are not read. -/
def candidate (f : Flow) (t : ℕ) : Option ℕ :=
  let x := number (read f (136 * (t / 6) + 22 * (t % 6)) 22); if x < Q2 then some x else none
def kept (f : Flow) (T : ℕ) : List ℕ := (List.range T).filterMap (candidate f)
/-- The first 256 numbers that are kept, if the stream holds so many. -/
def entry (f : Flow) : Option (List ℕ) := if h : ∃ T, 256 ≤ (kept f T).length then some ((kept f (Nat.find h)).take 256) else none
/-- sid of the set-up, sid of the run, prover and use in one byte each, and the block in four bytes. -/
def fields (x : inner.Label) : List Bytes :=
  let (use, block) := match x.using with | .Setup => (0, 0) | .Upload => (1, 0) | .Block b => (2, b.val)
  [bytes x.setup.val, bytes x.run.val, le 1 x.prover.val ++ le 1 use, le 4 block]
/-- va under a number, entry by entry. -/
def vector (x : inner.Label) (n rank : ℕ) : Option (List ℕ) :=
  ((List.range rank).mapM fun u => entry (turbo (prefixOf "glaze-samples/vector" (fields x)) (n + 2 ^ 32 * u) (zeros 32))).map List.flatten

/-- The next word of lane l is word n of the stream f l. -/
def Reads (x : hash.Four) (f : ℕ → Flow) (n : ℕ) : Prop :=
  x.at.val ≤ 17 ∧ ∃ k, n = 17 * k + x.at.val ∧ ∀ l < 4, AtBlock x.sponges l (f l) k

/-- **Four streams, their scan and the vectors compute the text.** A scan that starts at word n gives 256 plus the draws of the wide table on 16 bytes
each, from byte 8 n on. The call on vectors runs without end just where a stream holds too few numbers below Q2. -/
class Laws : Prop where
  new : ∀ {p pre} (names : Array U64 4#usize) (nodes : Array (Array U64 4#usize) 4#usize), IsPrefix p pre → hash.Four.new p names nodes ⦃ r =>
    Reads r (fun l => turbo pre names.val[l]!.val ((List.range 4).flatMap fun w => le 8 (nodes.val[w]!.val[l]!).val)) 0 ⦄
  words : ∀ {x f n} (out : Slice U64), Reads x f n → x.words out ⦃ r => Reads r.1 f (n + out.length / 4) ∧ r.2.length = out.length ∧
    ∀ i < out.length, if i < 4 * (out.length / 4) then r.2.val[i]!.val = word (f (i % 4)) (n + i / 4) else r.2.val[i]! = out.val[i]! ⦄
  scan : ∃ At : gauss.scan.Scan → (ℕ → Flow) → ℕ → Prop,
    (∀ x f n, Reads x f n → gauss.scan.Scan.new x ⦃ s => At s (fun l => after (f l) (8 * n)) 0 ⦄) ∧
    ∀ s g t, At s g t → s.next ⦃ r => At r.2 g (t + 1) ∧ ∀ l < 4, (r.1.val[l]!.val : ℤ) = MoulinUnaided.Engine.gauss 13.2 155 (g l) t + 256 ⦄
  vector : ∀ (x : inner.Label) (n rank : Usize), n.val < 2 ^ 32 → rank.val ≤ 2 ^ 20 →
    Runs (x.vector n rank) (vector x n.val rank.val) fun r y => r.val.map big = y.map Nat.cast

def Claim : Prop := ∀ [GlazeLasting.Sponges.Laws] [Wide.Laws], Laws
/-- Each vector has 256 numbers below Q2 for each entry. -/
def Shaped : Prop := ∀ x n rank, ∀ y ∈ vector x n rank, y.length = 256 * rank ∧ ∀ v ∈ y, v < Q2

end Refine.GlazeSamples.Vector
