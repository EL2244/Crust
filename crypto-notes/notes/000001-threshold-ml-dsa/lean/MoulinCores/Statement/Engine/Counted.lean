import MoulinCores.Statement.Engine.Gates

/-! # Serac on the engine: circuits with counted gates

The premises of `Gates` bound no size. Here circuits that meet them are counted: gates, layers, products in a form and bits in a sum. A nonce
has the 91 forms of proofs/serac.md, 86 gates and five outputs. A chain builds each shared sum once, with one majority for each binary addition and
column. The adder of the top has the 18 and 13 gates of proofs/cores.md at 13 and 9 holders of dithers. -/
noncomputable section
namespace MoulinCores.Run
open Finset
variable {Pub V I : Type}

/-- The sum names at most `n` bits. -/
def Lin.Small (l : Lin Pub V) (n : ℕ) : Prop := l.terms.length ≤ n
/-- The form has at most `k` products, and each of its sums names at most `n` bits. -/
def Quad.Small (φ : Quad Pub V) (k n : ℕ) : Prop := φ.prods.length ≤ k ∧ (∀ t ∈ φ.prods, t.1.Small n ∧ t.2.Small n) ∧ φ.lin.Small n
/-- At most `gates` gates in at most `depth` layers, each with a small form. -/
def Circuit.Within (c : Circuit Pub I) (gates depth k n : ℕ) : Prop :=
  Fintype.card c.Gate ≤ gates ∧ c.depth ≤ depth ∧ ∀ g, (c.form g).Small k n

def NonceCircuit.Counted (c : NonceCircuit) : Prop := c.drawn = 65 ∧ c.gates.Within 86 64 1 32 ∧ ∀ i, (c.out i).Small 1 32
def KitCircuit.Counted (c : KitCircuit) : Prop :=
  c.drawn = 557 ∧ c.toss.Within 678 52 1 16 ∧ (∀ i, (c.coinBit i).Small 1) ∧ c.add.Within 137 45 1 4 ∧ ∀ i, (c.cell i).Small 81

/-- The additions of a chain, the inner ones first. -/
def additions (e : Engine) : List (List (ℕ × ℤ)) := e.inner ++ List.ofFn e.last
/-- The number of binary additions. -/
def adders (e : Engine) : ℕ := ((additions e).map (·.length - 1)).sum
/-- A bound on the number of bits that one bit of a word sums: two for a dealer's index, and for a sum those of its terms and one carry for each. -/
def spread (e : Engine) : ℕ :=
  ((additions e).foldl (fun w a => w ++ [(a.map fun t => w.getD t.1 0 + 1).sum]) (List.replicate e.dealers 2)).foldr max 0
/-- The largest group of middle digits. -/
def widest (e : Engine) : ℕ := e.cuts.foldr max 0
/-- The gates that add the top, the carry and `n` dithers: full adders in two columns, and one form for the carry into the last digit. -/
def topGates (n : ℕ) : ℕ := (n + 2) / 2 + (n + 1 + (n + 2) / 2) / 2 + 1
def CoreCircuit.Counted {e : Engine} (c : CoreCircuit e) : Prop :=
  c.kept = 4 + (e.cuts.map (2 ^ · - 1)).sum ∧ (∀ i, (c.upper i).Small 2 3) ∧
  c.make.Within (adders e * (e.b + 3) + e.lines * (e.cuts.map fun s => 2 ^ s - s - 1).sum) (e.b + 3 + widest e) 1 (spread e + 1) ∧
  (∀ l i, (c.keep l i).Small (spread e + 1)) ∧
  c.carry.Within (e.cuts.length - 1 + topGates c.holders) (e.cuts.length + 3) (c.holders + 1) (2 ^ widest e + 2 * c.holders + 4) ∧
  ∀ i, (c.top i).Small (2 ^ widest e + 2 * c.holders + 4)

/-- **Counted circuits meet the premises,** for each chain whose factors have size at most 2. -/
def CircuitsCounted : Prop := (∃ c : NonceCircuit, c.Ok ∧ c.Counted) ∧ (∀ k, Scale k → ∃ c : KitCircuit, c.Ok k ∧ c.Counted) ∧
  ∀ (e : Engine) (r r₂ n : ℕ), e.Ok r r₂ → (∀ a ∈ additions e, ∀ t ∈ a, |t.2| ≤ 2) →
    ∃ c : CoreCircuit e, c.holders = n ∧ c.Ok r r₂ ∧ c.Counted

end MoulinCores.Run
