import Refine.RimeWider.Statement.Keys
/-! # A party loaded for measurements

The crate has a second Load, which runs the key check on a list of signer sets alone, for sizes at which the check over all sets
takes hours. The specification has no such step. A party so loaded refuses other sets at Reveal, at Flag and when it shows its
share, and else runs the steps of the specification. The inner step of Respond reads no list, and the call that a host makes tests it
(Statement/Named). -/
noncomputable section
namespace Refine.RimeWider
open Common
variable (φ : Fns) (Λ : List Parties)

/-- The listed sets Λ are signer sets that hold the party. -/
def Holding (ρ : Row) (i : ℕ) : Prop := ∀ S ∈ Λ, ρ.Quorum S ∧ i ∈ S
def loadChecking (ρ : Row) (seed : Bytes) (i : ℕ) (record : Bytes) (e : List Bytes) (parcel : Bytes) : Except Why Signer := do
  let g ← trusted φ ρ record e
  need (i ∈ ρ.parties ∧ Λ ≠ [] ∧ Holding Λ ρ i) .refused
  let a ← expanded φ g i (← unwrap φ g seed i parcel)
  need (∀ S ∈ Λ, KeyCheck g.ρ (a.rest φ S)) .check
  pure a
/-- On a ramp with all holder sets and one listed set, the party keeps that set's share and rest in place of its pieces. -/
def Cached (ρ : Row) : Prop := Λ.length = 1 ∧ ρ.family = 0 ∧ ρ.form = 1
namespace Signer
variable (a : Signer)
def revealIn (c : Committed) (b ctx msg : Bytes) : Except Why (Revealed × Bytes) := do
  need (a.Owns φ c.owner) .refused
  need (8 ≤ b.length) .malformed
  need (setOf (num b 0 8) ∈ Λ) .refused
  a.reveal φ c b ctx msg
def flagIn (r : Revealed) (seeds : Bytes) : Except Why (Flagged × Bytes) := do
  need (r.S ∈ Λ) .refused
  a.flag φ r seeds
end Signer
end Refine.RimeWider
