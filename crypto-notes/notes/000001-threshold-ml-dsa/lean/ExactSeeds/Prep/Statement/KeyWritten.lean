import ExactSeeds.Prep.Statement.KeySized
import ExactSeeds.Prep.Statement.Wiring
/-! # The straight-line program of key generation, written out

The program reads the code, the counts and the rounds, and it compiles to code. It reads ExpandA and the sets of holders only
through this plan, which a design may choose after them, and which a witness fixes first. Its wiring reads one public value only, whether the top of a line modulo `p` is zero. The size is that of `Statement.KeySized`. The bound on
terms is for sums of bits. Differences, `t`, outputs and ties are sums of residues, and have no bound here. -/
namespace ExactSeeds.Prep.Key
open Finset KeyBatch Lines Wiring
open scoped BigOperators

/-- What the program reads of a design. -/
structure Plan where
  (c g M n : ℕ)
  ι : Type
  [same : DecidableEq ι]
  chain : ℕ → Chain ι
attribute [local instance] Plan.same

namespace Plan
variable (p : Plan)
abbrev Sum := Wire (Early p.c p.g) (In p.n p.ι)
/-- The entered bits of column `d` in group `a` of a family. -/
def column (F : Family) (a : ℕ) (d : p.ι) : Row (Early p.c p.g) (In p.n p.ι) := fun i =>
  if h : a < p.n ∧ i < 23 then .input (schedule.enter F) ((F, ⟨a, h.1⟩, d), ⟨i, h.2⟩) else 0
/-- The digits of the rows of the code, for the groups that hold `m` lines. -/
def lined (F : Family) (m : ℕ) : Build (Early p.c p.g) (In p.n p.ι) (ℕ → Row (Early p.c p.g) (In p.n p.ι)) := do
  let a ← upTo ((m + p.M - 1) / p.M) fun a => chains ((List.range p.M).map p.chain) (width F) (p.column F a)
  pure fun l => a (l / p.M) (p.chain l)
/-- **The program of key generation.** Each line modulo `p` takes four digits of a fold modulo `q` as a further summand. -/
def folds : Build (Early p.c p.g) (In p.n p.ι) (Opening p.g → p.Sum) := do
  let wide ← p.lined .wide p.g
  let small ← p.lined .small (p.g * 5)
  let fold ← upTo p.g fun j => foldLarge (wide j)
  let ten ← upTo (p.g * 5) fun i => do
    foldSmall (← adder 14 (small i) (below 4 fun e => (fold (i / 5)).1 (4 * (i % 5) + e)) 0)
  pure fun
    | (i, .inl e) => ten i (6 + e)
    | (i, .inr e) => (ten i e).when schedule.high fun v => v.top i ≠ none
/-- Its sums and its gates. -/
@[irreducible] def run := p.folds 0
abbrev Nodes := Node p.run.2 schedule.depth
def lin (w : p.Sum) : Lin p.c p.g (In p.n p.ι ⊕ p.Nodes) := ⟨w.coef, w.const⟩
end Plan

noncomputable section
namespace Design
open Classical
variable (D : Design)
@[reducible] def plan : Plan := ⟨D.c, D.g, D.M, D.n, D.ι, fun l => D.chain l⟩
/-- The design with the written program. -/
@[reducible] def written : Design :=
  { D with
    times := schedule, Node := D.plan.Nodes, nodes := inferInstance, round := fun x => D.plan.run.2[x.1].round
    prods := fun x => D.plan.run.2[x.1].prods.map fun t => (D.plan.lin t.1, D.plan.lin t.2)
    lin := fun x => D.plan.lin D.plan.run.2[x.1].lin, opens := fun y => D.plan.lin (D.plan.run.1 y) }
/-- The number of coefficients that are not 0. -/
def reads {c g : ℕ} {α : Type} [Fintype α] (x : Lin c g α) (o : Early c g) : ℕ := #{y | x.coef o y ≠ 0}
/-- On all public values, each factor and each linear part of a node has at most `B` terms, and each sum of bits that opens `B'`. -/
def Sparse (B B' : ℕ) : Prop := ∀ o,
  (∀ x, reads (D.lin x) o ≤ B ∧ ∀ t ∈ D.prods x, reads t.1 o ≤ B ∧ reads t.2 o ≤ B) ∧ ∀ y, reads (D.opens y) o ≤ B'

/-- **The written program computes the folds** in 70 rounds and within the size of `Sized`, for each setting, count, bound and code whose
lines of ten bits are within the bound on `Q`. If a digit of a line has at most `L` terms, each factor has at most `6 L + 6` terms and
each sum of bits that opens `9 L + 8`. The size holds for the whole list of gates too. -/
def Written : Prop := ∀ (D : Design) (L : ℕ), (∀ i, ((D.chain i).most 10 + 15) / 2 ^ 10 ≤ 19) → (∀ i, terms (D.chain i) ≤ L) →
  let W := D.written
  (W.times.Ok ∧ W.times.tied + 4 ≤ W.times.depth ∧ ∀ x, 1 ≤ W.round x ∧ W.round x ≤ W.times.depth) ∧ W.Computes ∧
    (Fintype.card W.Node ≤ D.size ∧ ∑ x, (W.prods x).length ≤ D.size) ∧ W.Sparse (6 * L + 6) (9 * L + 8) ∧
    D.plan.run.2.length ≤ D.size ∧ (D.plan.run.2.map (·.prods.length)).sum ≤ D.size
end Design
end
end ExactSeeds.Prep.Key
