import Rust.MoulinCore.Funs
import MoulinHelped.Proof.Game.Field.Small
import MoulinHelped.Proof.Game.Run.Table
open MoulinHelped
/-! # Streams, uniform draws and Gaussian draws -/
noncomputable section
namespace Refine.Helped
open Aeneas Aeneas.Std Rust moulin_core Finset
open Common (Bytes)
/-- The held bytes from place at on, and then the bytes of the sponge. -/
def ahead (held : List U8) («at» : ℕ) (sponge : Xof) : Xof :=
  fun i => if h : «at» + i < held.length then byte held[«at» + i] else sponge («at» + i - held.length)
/-- The stream s gives the bytes t from now on. -/
structure StreamIs (s : hash.Stream) (t : Xof) : Prop where
  le : s.at.val ≤ s.held.val.length
  room : 8 ≤ s.held.val.length
  eq : ahead s.held.val s.at.val s.sponge.out = t
/-- The stream s has given nothing, has blocks of 136 bytes and gives the bytes t. -/
def Unread (s : hash.Stream) (t : Xof) : Prop := s = hash.opened 136#usize t
/-- The digests of four lanes, word by word, and the bytes that fill no round of four blocks. -/
def _root_.moulin_core.Ext.longParts' (X : _root_.moulin_core.Ext) (y : Bytes) : List Bytes := let rounds := y.length / 544
  [(List.range 32).flatMap fun j => MoulinHelped.le 8 (wordOfFour (fun l => X.shake256 (laneInput y rounds l)) j), y.drop (544 * rounds)]
/-- Candidate i: the low bits of w bytes. kept lists the candidates below m among the first n, with their numbers. -/
def _root_.moulin_core.Xof.word' (t : Xof) (bits w i : ℕ) : ℕ := Xof.lead (t.past (w * i)) w % 2 ^ bits
def _root_.moulin_core.Xof.kept' (t : Xof) (m bits w n : ℕ) : List (ℕ × ℕ) := ((List.range n).map fun i => (t.word' bits w i, i)).filter (·.1 < m)
def _root_.moulin_core.Xof.vals' (t : Xof) (m bits w n : ℕ) : List ℕ := (t.kept' m bits w n).map (·.1)
/-- What n lanes add at place i, where lane l adds or takes away its c l values d l from place starts l on. -/
def addedAt {R : Type} [CommRing R] (n : ℕ) (c starts : ℕ → ℕ) (adds : ℕ → Bool) (d : ℕ → ℕ → R) (i : ℕ) : R :=
  ∑ l ∈ range n, if starts l ≤ i ∧ i < starts l + c l then (if adds l then 1 else -1) * d l (i - starts l) else 0
/-- The candidates that a draw of count values may read. -/
def wordsFor (count : ℕ) : ℕ := max (2 * count) (2 ^ 22) + 1024
/-- Value k of a draw of count values below m: the k-th kept candidate among those that the draw may read, or 0. -/
def _root_.moulin_core.Xof.drawn' (t : Xof) (m count k : ℕ) : ℕ :=
  (t.vals' m (m.log2 + 1) ((m.log2 + 8) / 8) (wordsFor count)).getD k 0
namespace Scan
/-- The size of a draw of the base Gaussian: the entries of its table that lie above x / 2. -/
def size (x : ℕ) : ℕ := ((Finset.Icc 1 155).filter fun k => x / 2 < Run.gaTab k).card
/-- The 16 bytes of draw n of stream j, as a number. -/
def drawAt (t : ℕ → Xof) (j n : ℕ) : ℕ := Xof.lead ((t j).past (16 * n)) 16
end Scan
namespace Draw
open moulin_core.gauss Shared.Games Refine.Helped.Scan
/-- The levels and the further weight of a Gaussian, and the weights of its draws. -/
def chainOf (law : widths.Gaussian) : ℕ × ℕ := (law.draws.val, law.extra.val)
def weightsOf (law : widths.Gaussian) : List ℕ := Moulin.Sampler.weights law.draws.val law.extra.val
/-- A draw of the base Gaussian with its sign, and value i of a Gaussian with the weights w, which stream i mod 4 gives. -/
def gaussOf (t : ℕ → Xof) (j n : ℕ) : ℤ := (if drawAt t j n % 2 = 1 then -1 else 1) * (Scan.size (drawAt t j n) : ℤ)
def gaOf (t : ℕ → Xof) (w : List ℕ) (i : ℕ) : ℤ := (w.zipIdx.map fun x => (x.1 : ℤ) * gaussOf t (i % 4) (i / 4 * w.length + x.2)).sum
end Draw
end Refine.Helped
