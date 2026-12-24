import Refine.GlazeSamples.Statement.Inner
import Refine.GlazeSamples.Statement.Beside
import Refine.GlazeSamples.Statement.Load
import Refine.GlazeSamples.Statement.Honest
import Refine.GlazeLasting.Statement.Session
/-! # Tags, keys, hashes and commitments of a session (section 6 of specs/glaze-lasting-samples.md)

The steps that read them stand in Refine.GlazeLevers. -/
noncomputable section
namespace Refine.GlazeSamples
open Rust Classical Finset
open Common (Bytes)
open Glaze (cshake digest)
open GlazeLasting (ZQ packZ)
open GlazeLasting.Draws (chain)

/-- Tags or keys on the places of one ordered pair: by column until the early test, and joined. -/
structure Macs where
  columns : Option (ℕ → ZQ)
  joined : List ZQ
/-- A table on n places, with its joined values. -/
def Macs.of (n : ℕ) (f : ℕ → ZQ) : Macs := ⟨some f, (List.range n).map fun v => Tags.joinQ fun c => f (c * n + v)⟩
instance : Inhabited Macs := ⟨⟨none, []⟩⟩
instance : Inhabited Partner := ⟨⟨⟨[], []⟩, [], ⟨[], []⟩⟩⟩
/-- What a loaded store holds toward partner j, and the joined digit. -/
def Loaded.partner (l : Loaded) (j : ℕ) : Partner := l.store.partners[l.place j]!
def Partner.digit (p : Partner) : ZQ := Tags.joinQ fun c => (p.digits[c]! : ℤ)
def dot (a b : List ZQ) : ZQ := ∑ i ∈ range a.length, a[i]! * b[i]!
/-- The hash of a message on its sums. -/
def hashed (context : Bytes) (prover verifier : ℕ) (message : Bytes) (sums : List ZQ) : Bytes := Packed.sums context prover verifier message (packZ sums)
def blank (a b : ℕ) (v : List ZQ) : List ZQ := v.mapIdx fun i x => if a ≤ i ∧ i < b then 0 else x

namespace Session
variable [glaze_lasting_samples.Ext]
/-- The context cx1 of a tag at Upload. -/
def context (dg listed : Bytes) : Bytes := digest cshake "glaze-samples/upload" [dg, listed]
/-- Commit on count values w at the places from first on, under the noise with this number: samples and rests. -/
def committed (l : Loaded) (V : ℕ → List ℕ) (key : Bytes) (number first count : ℕ) (w : List ZQ) : List (ℤ × ℤ) :=
  (List.range count).map fun i => Packed.committed onQ (Inner.value V 39 (l.store.own[·]!) (first + i)) w[i]! (chain key "er" number 6 70400 count)[i]!
def packed (c : List (ℤ × ℤ)) : Bytes := Packed.samples 148 (c.map (·.1.toNat))
end Session

end Refine.GlazeSamples
