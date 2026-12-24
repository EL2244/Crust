import Refine.MoulinCore.Statement.Readings.Outputs
import Rust.MoulinCore.Funs
import MoulinMajority.Proof.RunTable
open MoulinMajority
/-! # Streams, uniform draws and Gaussian draws -/
noncomputable section
namespace Refine.Moulin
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
/-- What n lanes add at place i, where lane l adds or takes away its c l values d l from place starts l on. -/
def addedAt {R : Type} [CommRing R] (n : ℕ) (c starts : ℕ → ℕ) (adds : ℕ → Bool) (d : ℕ → ℕ → R) (i : ℕ) : R :=
  ∑ l ∈ range n, if starts l ≤ i ∧ i < starts l + c l then (if adds l then 1 else -1) * d l (i - starts l) else 0
namespace Scan
/-- The size of a draw of the base Gaussian, whose deviation is 13.2: the entries of its table that lie above x / 2. The table
has 155 entries of 127 bits, which the module of gaTab shows to be those of the model. -/
def size (x : ℕ) : ℕ := ((Finset.Icc 1 155).filter fun k => x / 2 < Run.gaTab k).card
/-- The 16 bytes of draw n of stream j, as a number. -/
def drawAt (t : ℕ → Xof) (j n : ℕ) : ℕ := Xof.lead ((t j).past (16 * n)) 16
end Scan
namespace Draw
open moulin_core.gauss Shared.Games Refine.Moulin.Scan
/-- The levels and the further weight of a Gaussian, and the weights of its draws. -/
def chainOf (law : widths.Gaussian) : ℕ × ℕ := (law.draws.val, law.extra.val)
def weightsOf (law : widths.Gaussian) : List ℕ := Moulin.Sampler.weights law.draws.val law.extra.val
/-- A draw of the base Gaussian with its sign, and value i of a Gaussian with the weights w, which stream i mod 4 gives. This is
the value of the model for at most 20 levels and i under 2^16. -/
def gaussOf (t : ℕ → Xof) (j n : ℕ) : ℤ := (if drawAt t j n % 2 = 1 then -1 else 1) * (Scan.size (drawAt t j n) : ℤ)
def gaOf (t : ℕ → Xof) (w : List ℕ) (i : ℕ) : ℤ := (w.zipIdx.map fun x => (x.1 : ℤ) * gaussOf t (i % 4) (i / 4 * w.length + x.2)).sum
end Draw
end Refine.Moulin
