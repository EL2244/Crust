import Sylvanite.Spec.Math.Sample.Coset
import Sylvanite.Spec.Lemmas.Math.Sample.Pool
/-! Integer side conditions for calls of `gauss` and `coset`, and the distance of a `gauss` call in units of 2^-116. -/
namespace Sylvanite.Sample

open scoped ENNReal
open Sylvanite.Privacy Sylvanite.Spec.Sample

/-- A call of `gauss` with this ladder and `n` outputs is covered by the theorems. -/
def gaussOk (l : Ladder) (n : ℕ) : Bool := l.ok && decide (n * (l.length + 1) ≤ 2 ^ 17)

/-- Likewise for `coset`: the ladder's width is at least 2^55.5 and at least 6 · 2^κ. -/
def cosetOk (l : Ladder) (κ n : ℕ) : Bool :=
  gaussOk l n && decide (1 ≤ κ) && decide (κ ≤ 60) && decide (2 ^ 111 ≤ 2143 * l.W) &&
    decide (36 * 4 ^ κ ≤ 2143 * l.W)

/-- Distance of one `gauss` call from the ideal law, in units of 2^-116. -/
def gaussUnits (l : Ladder) (n : ℕ) : ℕ := n * (l.length + 1) + 1

end Sylvanite.Sample
