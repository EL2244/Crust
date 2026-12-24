import AllLive.Statement
import Rust.Std.Bytes
/-! # The model's steps at fixed functions

The code reaches H, ExpandA and ExpandS of FIPS 204 and cSHAKE256 under its labels through hash.rs, and ML-KEM-1024
through ext.rs. It takes its fresh bytes as arguments. This file evaluates the model's programs at such functions, so that
each step of the model becomes a value that a call of the code can be compared with. -/
noncomputable section
namespace AllLive.Tie
open Classical Common AllLive
open Rime (B Key Strings)

/-- An output of cSHAKE256, as an endless string of bytes. -/
abbrev Stream := ℕ → Fin 256
/-- The n bytes of a stream from place a on. -/
def Stream.cut (o : Stream) (a n : ℕ) : B n := fun i => o (a + i.val)

/-- Any four functions on strings of the lengths of ML-KEM-1024. A decapsulation key is its seed of 64 bytes. No claim ties
them to FIPS 203, so the terms for IND-CPA and for failed decapsulations in the bounds are those of whatever ext.rs computes, and name no instance. -/
structure Fns where
  (ek : Dig → B 1568) (valid : B 1568 → Bool) (enc : B 1568 → Key → B 1568 × Key) (dec : Dig → B 1568 → Key)
/-- The KEM of the model at these functions. -/
abbrev Fns.kem (φ : Fns) : Kem := ⟨B 1568, Dig, B 1568, fun d => (φ.ek d, d), φ.valid, φ.enc, φ.dec⟩

/-- The functions that the model draws at random, each apart from the others: cSHAKE256 from a label and an input to a
stream, the first 256 bytes of H, ExpandA out of the transform, and ExpandS with 4 added to each coefficient. -/
structure Oracles where
  (h : String → Bytes → Stream) (fips : Bytes → Out) (mat : Rho → Mat) (key : Dig → Vec 5 (Fin 9) × Vec 6 (Fin 9))

/-- The value of a program whose calls g answers. No step of a party or of the dealer draws, and a draw would take a fixed
value of its distribution. -/
def value {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) : Prog Z V α → α
  | .ret a => a
  | .draw p k => value g (k p.support_nonempty.some)
  | .ask z k => value g (k (g z))
end AllLive.Tie
