import NistP.Small.Check.Flat
import NistP.Small.Check.Last
import NistP.Small.Check.Init
/-! # Choices for the check of the crate (not trusted), and the machine of Curve::new (part of the statements) -/
namespace NistP.Small.Rust
open NistP.Edge NistP.Edge.Sym NistP.Small.Text

/-- The numbers of range, reduce, zero, the sum, below, load and shift. -/
def jobs (size : Nat) (ids : List Nat) : List Job :=
  (["modulus::in_range i9 i9 ret", "modulus::reduce o9 i9 i9", "curve::is_zero i9 ret", "modulus::add o9 i9 i9", "modulus::sub o10 i9 i9", s!"modulus::from_bytes o9 I{size} #{size}",
    "curve::shift_right o9 i9 #7"].zip ids).map fun j => ⟨parseJob j.2 (j.1.splitOn " "), []⟩

/-- Prep.shim for the two writers of Curve::new, which sets COLD anew for the second. -/
def twice (D : Dump) (symbol : String) (free : List Nat) (pace : Nat) : String :=
  let at' (p : Nat) := s!", piece{(D.pieces 0).length}, {((D.pieces 1).headD default).1.length}, {p}, "
  (Prep.shim (Init.both D) symbol 0 free pace).replace (at' pace) (at' (Prep.paceAt pace 0))

end NistP.Small.Rust
