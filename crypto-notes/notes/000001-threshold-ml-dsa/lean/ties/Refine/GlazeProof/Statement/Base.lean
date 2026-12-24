import Refine.Mldsa.Abs
import Rust.GlazeProof.Types
import Moulin.Statement.Field
/-! # Glaze's ties: streams, the field of scores, and calls that may not end

The ties of glaze-proof, of glaze and of many crates above them read Rust's values through these definitions. -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical
open Common (Bytes)
open Fips204.Keccak (cshake256 encodeString)

/-! ## Calls that may not end -/

/-- The call x computes the partial value s. It never panics. If s has a value y, it returns some r that stands for y, and if
s has none, it runs without end. -/
def Runs {α β : Type} (x : Result α) (s : Option β) (R : α → β → Prop) : Prop :=
  match s with
  | some y => x ⦃ r => R r y ⦄
  | none => x = .div

/-! ## Streams -/

/-- An unending string of bytes. -/
abbrev Flow := ℕ → Fin 256
/-- The bytes of an ASCII label. -/
def label (s : String) : Bytes := s.toList.map fun c => Fin.ofNat 256 c.toNat
/-- A family of streams, one for each label and input. -/
abbrev Hash := String → Bytes → Flow
/-- cSHAKE256 with an empty function name and the label as its customization string. -/
def cshake : Hash := fun l x => cshake256 (label l) x
/-- The input that lists these parts, each written by encode_string of SP 800-185. -/
def strings (parts : List Bytes) : Bytes := parts.flatMap encodeString

/-- Rejection: candidates of w bytes follow one another from place i on, and keep says which are kept, and as what. The
first kept value and the place after it, if there is one. -/
def firstKept {α : Type} (w : ℕ) (keep : Bytes → Option α) (f : Flow) (i : ℕ) : Option (α × ℕ) :=
  if h : ∃ t, (keep (Mldsa.read f (i + w * t) w)).isSome then
    some ((keep (Mldsa.read f (i + w * Nat.find h) w)).get (Nat.find_spec h), i + w * (Nat.find h + 1))
  else none
/-- n draws in turn, each from the place where the last one ended. -/
def draws {α : Type} (draw : ℕ → Option (α × ℕ)) : ℕ → ℕ → Option (List α × ℕ)
  | 0, i => some ([], i)
  | n + 1, i => do
    let (xs, j) ← draws draw n i
    let (x, k) ← draw j
    pure (xs ++ [x], k)

/-! ## The field of scores -/

/-- The integers modulo the prime P = 240 q 2^13 + 1. -/
abbrev F := ZMod Moulin.P
/-- The element that a word holds in Montgomery's form. -/
def fp (x : glaze_proof.field.Fp) : F := (x.val : F) / 2 ^ 64
/-- Each value of the type Fp that the crate makes is a word below P. -/
def Canon (x : glaze_proof.field.Fp) : Prop := x.val < Moulin.P
/-- The words l are below P and hold the elements x. -/
def Holds (l : List glaze_proof.field.Fp) (x : List F) : Prop := (∀ w ∈ l, Canon w) ∧ l.map fp = x

end Refine.Glaze
