import Refine.GyreHelped.Statement.Values
import Refine.Mldsa.Statement.Samplers
import Rust.GyreHelpedHash.Funs
/-! # The oracles of the crate are cSHAKE256 under their labels -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Common
open List (ofFn)

/-- The outside calls as `hash.rs` defines them. -/
@[reducible] def real : gyre_helped.Ext where
  hash_digest := gyre_helped_hash.hash.digest
  hash_values := gyre_helped_hash.hash.values
  hash_short := gyre_helped_hash.hash.short
/-- The stream of cSHAKE256 under the label, on the parts, each with its length in front. -/
def stream (l : Bytes) (p : List Bytes) : ℕ → Fin 256 := Fips204.Keccak.cshake256 l (p.flatMap Fips204.Keccak.encodeString)

/-- **The oracles.** A digest and a short value are the first bytes of the stream. If the first `t` triples of bytes hold `n`
values below `q` in their low 23 bits, the third call returns the first `n` of them. -/
def Hashes : Prop := ∀ l p, Input l p →
  let x := stream (bytes l.val) (parts p.val)
  real.hash_digest l p ⦃ r => bytes r.val = ofFn fun i : Fin 64 => x i ⦄ ∧
  real.hash_short l p ⦃ r => bytes r.val = ofFn fun i : Fin 32 => x i ⦄ ∧
  ∀ (n : Usize) t, n.val < 2 ^ 32 → n.val ≤ (Mldsa.accepted x t).length →
    real.hash_values l p n ⦃ r => Holds r.val ((Mldsa.accepted x t).take n.val) ⦄
/-- The string that the sponge of cSHAKE256 absorbs for a label that is not empty. -/
def absorbed (l : Bytes) (p : List Bytes) : Bytes :=
  open Fips204.Keccak in bytepad (encodeString [] ++ encodeString l) 136 ++ p.flatMap encodeString
/-- **The framing.** The stream is the sponge on that string, and the string fixes the label and the parts. -/
def Frames : Prop := (∀ l p, l ≠ [] → stream l p = Fips204.Keccak.sponge 136 0x04 (absorbed l p)) ∧
  ∀ l l' p p', (∀ s ∈ l :: p, Small s) → (∀ s ∈ l' :: p', Small s) → absorbed l p = absorbed l' p' → l = l' ∧ p = p'
/-- **They play oracles**, if no stream runs out of values below `q`. -/
def RealPlays : Prop := (∀ l p n, ∃ t, n ≤ (Mldsa.accepted (stream l p) t).length) → ∃ O, Plays real O
/-- **Any oracles are played** by some outside calls. -/
def AnyPlays : Prop := ∀ O, ∃ X, Plays X O
end Refine.GyreHelped
