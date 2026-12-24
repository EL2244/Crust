import Aggregate.Decoder.Statement.Routine
import Aggregate.Inner.Statement.Basics
open Aggregate.Iop.Fields

/-! # The list decoder of the one-proof aggregates

Each extractor reads the word under the prover's first commitment and list-decodes it: Koetter's interpolation at fixed
counts, then the roots of degree at most the bound, then the first table of the list that is a witness. `Written` gives
this as one routine with a proved count of products, beside fewer than 4,096 tests, which are not priced and must be
cheap. In each use the test is a bounded check of circuits and ring equations on one table. Each forger or tester that
extracts pays the price of `2^gates` gates once, whatever the adversary's size, so an adversary below that size gets a weaker
bound than on a plain list of signatures. At the listed counts, the interpolation of one column holds
2^37 to 2^52 bits and treats 2^25 to 2^37 conditions in sequence. -/

noncomputable section
namespace Aggregate.Decode
open Aggregate.Iop

/-- A level of the list decoder for a table of `2^kappa` columns of `2^logMsg` entries, used at `mu = kappa + logMsg`. Its
degree bound is `kappa` above that of the table's code, so its list may hold further tables. Any that passes the test is a
witness. -/
def level (g : Inner.Group) : Lv := ⟨g.kappa, g.rate, 0, 0, g.agree + 1, 0⟩
/-- A list of counts by agreement: the multiplicity, the degree in `Y` and the weighted degree. -/
abbrev Counts : Type := List (ℕ × ℕ × ℕ × ℕ)
/-- The counts for a level. -/
def Counts.at (cs : Counts) (l : Lv) : ℕ × ℕ × ℕ := (cs.lookup l.A).getD (0, 0, 0)
/-- The level and its counts meet the premises of `Written`, which put one decoding under `2^gates` gates. -/
def Serves (mu : ℕ) (l : Lv) (gates : ℕ) (cs : Counts) : Prop := Priced mu l (cs.at l) gates
/-- The decoder at the price `2^gates`: the first table of the list that meets a test, or zero. -/
def decode (mu : ℕ) (l : Lv) (gates : ℕ) (cs : Counts) := listDecode mu l (cs.at l) gates
/-- A table laid out column after column. -/
def columns (n : ℕ) (W : ℕ → K) (c k : ℕ) : K := if k < 2 ^ n then W (c * 2 ^ n + k) else 0

end Aggregate.Decode
