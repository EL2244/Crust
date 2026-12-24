import ExactSeeds.Prep.Statement.Program
/-! # A straight-line program of the size of the design

The claims show that a small program exists. A node is a kept bit, and holds a sum of products. Nodes and products are counted
gate by gate. **The wiring and its public coefficients are not written here, and the work for them has no bound.** A program whose
wiring reads any predicate on the openings, at any cost, meets the same claims. `Statement.Written` writes a program of this size
out. Sums are free, and so are coefficients that read
openings, such as those that route kept lines to their places. Adders are plain ripples, and an adder that several rows of the code
share is counted once for each group of lines. A *size* is a pair of upper bounds, on the number of nodes and on the number of
products. `Q` is the part of a line above its low 23 or ten digits.

**How far this is from the design.** The numbers in brackets are those of Tables 1 and 3 and section 8 of proofs/yedoma.md,
among nine holders. The 141 rounds, the depths and the products come from the script of the design alone. The figures for one place
are computed from `size` and are not claimed. A line of 23 bits keeps 72 carries (71). With
dropped lines in the mean, a place of a nonce takes 114 nodes (113), a place of the rounding 112 (106), a digit 51 (47), and a slot
139 for its mask, trim and tables (127). The three sortings take 12,366, 5,911 and 4,274 nodes (12,242, 5,652 and 4,058),
in 28, 25 and 24 rounds (27, 24 and 23). The other written chains also keep one carry more than Table 1, except among thirteen
holders, where they share no adder and keep 146 (95). The schedule has 141 rounds before the check, as the script of the design
counts too. Table 4 adds eight levels and four rounds of the engine, and prints 153. The largest gap is in products. The sortings take 585,011, 187,277 and 110,024. The script counts 562,470, 169,781 and
100,139, and 83,622, 26,357 and 15,787 after joining them for the check. No product is joined here. One set of nodes serves all
requests that fit, so a small request pays for the largest one.

**Not counted.** The work of computing public coefficients, the number of terms of a sum, entered bits, places that open, powers of
digits, the sums of gates, and the places of link and check. -/
noncomputable section
namespace ExactSeeds.Prep
open Classical Finset Batch Lines
open Sorter (Layout lowLayout keptLayout freshLayout)
open scoped BigOperators

namespace Sizes
/-- The adders of a chain. -/
def adders {ι : Type} : Chain ι → Finset (Chain ι)
  | .col _ => ∅
  | .add a b => insert (.add a b) (adders a ∪ adders b)
  | .neg a | .two a => adders a
/-- The carries of all adders of a code on numbers of `w` bits. An adder keeps one carry less than its bound has digits. -/
def carries {κ ι : Type} [Fintype κ] (chain : κ → Chain ι) (w : ℕ) : ℕ :=
  ∑ c ∈ univ.biUnion fun i => adders (chain i), ((c.most w).size - 1)
/-- A convolution up to a cap. Entry `s` is one node with `s + 1` products. -/
def convSize (cap : ℕ) : ℕ × ℕ := ∑ s ∈ range (cap + 1), (1, s + 1)
/-- A vertex of the tree with `m` children and the cap `c` takes `m - 1` convolutions up to `cap c`. -/
def treeSize (cap : ℕ → ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => 0
  | (m, c) :: L => (m - 1) • convSize (cap c) + m • treeSize cap L
/-- The sorting of one part: counts of blocks, prefixes and offsets under each child of the root, prefixes of the root, and for
each slot its rank, the fetch of eight flags and eight payloads of eleven bits (96 nodes), the place in the block (25) and the
payload (11). -/
def sorting (T : Layout) : ℕ × ℕ :=
  T.size • (11, 11) +
    ∑ k ∈ range (T.starts.length + 1), (treeSize id T.inner + treeSize (fun _ => min (T.slots - 1) (T.late k)) T.inner) +
    ∑ k ∈ range T.starts.length, convSize (T.late (k + 1)) +
    ∑ j ∈ range T.slots, ((min T.block (j + 1) - 1 + 96) • (1, T.size) + (25, 57) + (11, 88))
/-- The rounds from the flags of a part to the payloads of its slots. -/
def sortRounds (T : Layout) : ℕ := (T.inner.map (·.1 - 1)).sum + T.starts.length + T.inner.length + 13
/-- The rounds, for lines whose `Q` has `k` digits and sortings of `d` rounds. -/
def schedule (k d : ℕ) : Times where
  enter F := if F = .round then 49 else 1
  top := 45
  diff := 48
  high := 21
  theta := 88 + k + d
  sum := 1
  tied := 49
  depth := 110 + k + d
/-- **The formulas at the design's sortings** take these values. They bound a program through `Design.Sized`. -/
def Figures : Prop := (sorting lowLayout = (12366, 585011) ∧ sortRounds lowLayout = 28) ∧
  (sorting keptLayout = (5911, 187277) ∧ sortRounds keptLayout = 25) ∧ sorting freshLayout = (4274, 110024) ∧ sortRounds freshLayout = 24
end Sizes

namespace Design
variable {N : ℕ} (D : Design N) (b : Stock → ℕ)
open Sizes
/-- The bounds on `Q`, as in the premises on a design. -/
def Narrow : Prop := 2 ≤ D.k ∧ D.k ≤ 6 ∧ ∀ i, (D.chain i).most 23 / 2 ^ 23 < 2 ^ D.k ∧ ((D.chain i).most 10 + 1024) / 2 ^ 10 ≤ 19
/-- Each request that fits the bound on indices has at most `b s` lines in stock `s`. -/
def Within : Prop := ∀ r, (∀ s, D.count r s ≤ D.n) → ∀ s, D.count r s ≤ b s
/-- The number of parts that are sorted: those with mask lines, as far as lines can reach their places. -/
def parts (P : Part) : ℕ :=
  min (b (.mask P) / (D.lay P).slots) (b (if P = .low then .round else .nonce) / (P.width * P.height) + 1)
/-- The size of the program: the adders of the code for each group of lines, the fold of each nonce line (20 nodes) and digit line
(15), the rounding (40) or the flag (9) of each place, the sorting of each part, and for each slot the sum with its payload, the fold,
the trim and the tables (106). -/
def size : ℕ × ℕ :=
  ∑ s : Stock, ((b s + D.M - 1) / D.M) • (carries D.chain s.width, carries D.chain s.width) +
    b .nonce • (20, 20) + ∑ u, b (.digit u) • (15, 15) +
    ∑ P, D.parts b P • ((P.width * P.height) • (if P = .low then (40, 42) else (9, 9)) + sorting (D.lay P) +
      (D.lay P).slots • (106, 106))
/-- The longest sorting. -/
def sortRounds : ℕ := univ.sup fun P => Sizes.sortRounds (D.lay P)
/-- Some straight-line program computes the forms on this schedule, with at most `c.1` nodes and `c.2` products. -/
def Built (T : Times) (c : ℕ × ℕ) : Prop := ∃ (Node : Type) (_ : Fintype Node) (round : Node → ℕ), ∃ prods lin opens gives,
  T.Ok ∧ T.tied + 4 ≤ T.depth ∧ (∀ x, 1 ≤ round x ∧ round x ≤ T.depth) ∧
  Computes { D with
    times := T, Node := Node, nodes := inferInstance, round := round, prods := prods, lin := lin, opens := opens, gives := gives } ∧
  Fintype.card Node ≤ c.1 ∧ ∀ r, ∑ x, (prods r x).length ≤ c.2

/-- **A program of the stated size computes the forms,** for each setting, code within the bounds on `Q`, sorting and count of lines.
Let `b` bound the lines of each request that fits the bound on indices. Then the program serves these requests in `110 + k + d`
rounds, where `d` is the largest value of `sortRounds`, and within the size for `b`. -/
def Sized : Prop := ∀ (N : ℕ) (D : Design N) (b : Stock → ℕ), D.Narrow → D.Within b →
  D.Built (schedule D.k D.sortRounds) (D.size b)
/-- **Chains of bounded length.** If each row of a code within the bounds on `Q` takes at most `a` adders, the code keeps at most `28 a` carries for each line of 23
bits and `14 a` for each line of ten bits. -/
def Short : Prop := ∀ (N : ℕ) (D : Design N) (a : ℕ), D.Narrow → (∀ i, #(adders (D.chain i)) ≤ a) →
  carries D.chain 23 ≤ D.M * (28 * a) ∧ carries D.chain 10 ≤ D.M * (14 * a)
/-- **The size is linear in the bound on indices.** Take the design's sortings, and a code within the bounds on `Q` that keeps at most
`c` carries for each line of 23 bits and `c'` for each line of ten bits. Then some program takes `138 + k` rounds and the stated size.
Each stock is charged `n` lines, so this is far above `size` for the requests of the design. -/
def Linear : Prop := ∀ (N : ℕ) (D : Design N) (c c' : ℕ), D.Narrow →
  D.lay .low = lowLayout ∧ D.lay .kept = keptLayout ∧ D.lay .fresh = freshLayout →
  carries D.chain 23 ≤ D.M * c → carries D.chain 10 ≤ D.M * c' →
  let lines := (2 * c + 9 * c') * (D.n + D.M)
  (schedule D.k 28).depth = 138 + D.k ∧
    D.Built (schedule D.k 28) (lines + 200 * D.n + 101659, lines + 1017 * D.n + 964492)
end Design
end ExactSeeds.Prep
