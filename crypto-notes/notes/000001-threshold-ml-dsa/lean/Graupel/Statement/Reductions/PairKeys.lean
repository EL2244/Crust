import Graupel.Statement.Reductions.Tasks
/-! # Graupel's reductions: a type of names for pair keys

The reduction across resharing numbers the keys of a run (`keyNumber`). It reads these types for that numbering alone,
at one fixed name. The claims on signing alone do not read this file. -/
noncomputable section
namespace Graupel.Proof.Whole
open Classical Finset Function Common Graupel.Proof.Up
open Graupel (Key)
open Common (Layer Game Nothing)
open Graupel.Proof.Sign (Engine)

/-- Two participants of a resharing, a digest and two byte strings. -/
abbrev Core := Party × Party × Dig × Bytes × Bytes
/-- The same, with two numbers. -/
abbrev Made := Core × ℕ × ℕ

end Graupel.Proof.Whole
