import Refine.RangeKeys.Statement.Game
import Rust.RangeKeysHash.Funs
/-!
# The crate range-keys refines its specification, and the specification plays the game

Values, Party and Coordinator give the specification on bytes. Holds reads Rust values, and Claims ties the calls to the
specification. Bridge and Game carry a forgery against the code to the game RangeKeys.Full.
-/
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Common Rust

/-- The code computes the specification, for all answers of the hashes, of ML-KEM and of the identity keys. -/
def Refines : Prop := ∀ O, Groups O ∧ ∀ g, Dealings O g ∧ Decisions O g ∧ Signing O g ∧ Cards O g ∧ Coordinates O g ∧ Fronts O g ∧ Combines O g
/-- A dealer's coins and draws have the model's laws, honest dealings pass, and decoding bears f false senders. Bridge.Blames
says whom the coordinator names. -/
def Parts : Prop := Bridge.Uniform ∧ Code.Draws ∧ Bridge.Passes ∧ Bridge.Decodes

/-- Three bytes of a stream after a head, cut to 23 bits. -/
def candidate (s : ℕ → Fin 256) (head j : ℕ) : ℕ :=
  s (head + 3 * j) + 256 * s (head + 3 * j + 1) + 65536 * (s (head + 3 * j + 2) % 128)
/-- The stream of values is cSHAKE256, read as Runs asks: a head of bytes, then the candidates below q in turn. The call
ends if the candidates below q do not run out. -/
def Hashes : Prop := ∀ [range_keys_hash.Ext] (l x : Slice U8) (head n : Usize), l.val ≠ [] → l.val.length < 2 ^ 61 →
  let s := Fips204.Keccak.cshake256 (bytes l.val) (bytes x.val)
  let fits j := candidate s head.val j < q
  {j | fits j}.Infinite → range_keys_hash.hash.g_values l x head n ⦃ b v =>
    bytes b.val = Refine.Nilas.first s head.val ∧ Red v.val ∧
      fq v.val = (List.range n.val).map fun k => (candidate s head.val (Nat.nth fits k) : Fq) ⦄

end Refine.RangeKeys
