import Rust.Std.Bytes
/-! # The hash functions as the translated code sees them

The translation stops at the hash functions. The class Ext holds them as five plain functions, so that each claim on the
code holds for every choice of them: for random oracles in a game, and for the standard functions. A sponge that has taken
its input is read as the bytes that it gives. -/
open Common (Bytes)

/-- The output of an extendable-output function, byte by byte. -/
abbrev moulin_core.Xof := ℕ → Fin 256

/-- Hash on its whole input, G on a label and an input, Prf on a key, a label and an input, and the two SHAKE functions. -/
class moulin_core.Ext where
  hash : Bytes → Fin 64 → Fin 256
  g : Bytes → Bytes → moulin_core.Xof
  prf : Bytes → Bytes → Bytes → moulin_core.Xof
  shake256 : Bytes → moulin_core.Xof
  shake128 : Bytes → moulin_core.Xof

/-- A sponge after its input: the bytes that it gives from its next permutation on, and its place, which is the rate
until the first block is read and 0 after. -/
structure moulin_core.hash.Sponge where
  out : moulin_core.Xof
  place : ℕ

/-- Four sponges side by side: the bytes that each lane gives from now on. -/
structure moulin_core.hash.Four where
  lanes : ℕ → moulin_core.Xof
