/-!
What Rust's iterators yield, from the documentation of core::iter, core::ops and core::slice. An iterator is
described by the list of the items that it has left. Nothing here mentions Aeneas.
-/
namespace Rust
variable {α : Type}

/-- a..b -/
def upTo (a b : Int) : List Int := (List.range (b - a).toNat).map fun (i : Nat) => a + i
/-- a..=b, empty once it is exhausted. -/
def upToIncl (a b : Int) (exhausted : Bool) : List Int := if exhausted then [] else upTo a (b + 1)
/-- step_by(n) for n > 0: the first item, then every n-th. -/
def stepBy (n : Nat) : List α → List α
  | [] => []
  | x :: l => x :: stepBy n (l.drop (n - 1))
termination_by l => l.length
decreasing_by simp; omega
/-- enumerate, with the count at k. -/
def enumFrom (k : Nat) : List α → List (Nat × α)
  | [] => []
  | x :: l => (k, x) :: enumFrom (k + 1) l
/-- chunks_exact(n) for n > 0: the whole chunks, and the remainder. -/
def chunksExact (s : List α) (n : Nat) : List (List α) × List α :=
  ((List.range (s.length / n)).map fun i => (s.drop (i * n)).take n, s.drop (s.length / n * n))

end Rust
