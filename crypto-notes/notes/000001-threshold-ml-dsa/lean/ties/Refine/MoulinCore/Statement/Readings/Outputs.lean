import Rust.MoulinCore.Models.Hash
/-! # The long digest and uniform draws

These readings of the outputs of hash functions need no game. The ties MoulinCore, MoulinMajority, MoulinSealed and MoulinLines import them from here, and
MoulinHelped takes longParts. MoulinHelped also keeps copies in its
Core/Statement/Readings/Streams, and MoulinUnaided has its own readings of draws. No claim equates these copies with this file. -/
noncomputable section
namespace Refine.Moulin
open Rust moulin_core
open Common (Bytes)
/-- The two parts that hash_long hashes. The first holds the first 64 bytes of SHAKE256 on each of four lanes of 136-byte
blocks, word by word. These four calls have no label, so the ties read them as calls of H, the hash of ML-DSA, and no game
makes or counts them. An input has a multiple of 136 bytes, and is empty for a string under 544 bytes. The second part
holds the bytes that fill no round of four blocks. -/
def _root_.moulin_core.Ext.longParts (X : _root_.moulin_core.Ext) (y : Bytes) : List Bytes := let rounds := y.length / 544
  [(List.range 32).flatMap fun j => le 8 (wordOfFour (fun l => X.shake256 (laneInput y rounds l)) j), y.drop (544 * rounds)]
/-- Candidate i: the low bits of w bytes, read with the low byte first. kept lists the candidates below m among the first n, with
their numbers, and vals lists their values. -/
def _root_.moulin_core.Xof.word (t : Xof) (bits w i : ℕ) : ℕ := Xof.lead (t.past (w * i)) w % 2 ^ bits
def _root_.moulin_core.Xof.kept (t : Xof) (m bits w n : ℕ) : List (ℕ × ℕ) := ((List.range n).map fun i => (t.word bits w i, i)).filter (·.1 < m)
def _root_.moulin_core.Xof.vals (t : Xof) (m bits w n : ℕ) : List ℕ := (t.kept m bits w n).map (·.1)
/-- The candidates that a draw of count values may read. For at most 2^21 values this is 2^22 + 1,024, the count of the games on bytes of
MoulinMajority and MoulinHelped. -/
def wordsFor (count : ℕ) : ℕ := max (2 * count) (2 ^ 22) + 1024
/-- Value k of a draw of count values below m: the k-th kept candidate among those that the draw may read. If they run out,
the value is 0 and the code does not abort. Callers take k below count, and a candidate has the least whole bytes that hold m.
Joined.uniform equates this with the draw of MoulinMajority's game on bytes for at most 2^21 values. No claim of MoulinCore joins a larger
draw. A value 0 hides nothing as a pad or a share. No claim
of MoulinCore bounds its chance, which MoulinMajority/Proof/ByteFacts puts under 2^-3000 at q and at P alone. -/
def _root_.moulin_core.Xof.drawn (t : Xof) (m count k : ℕ) : ℕ :=
  (t.vals m (m.log2 + 1) ((m.log2 + 8) / 8) (wordsFor count)).getD k 0
end Refine.Moulin
