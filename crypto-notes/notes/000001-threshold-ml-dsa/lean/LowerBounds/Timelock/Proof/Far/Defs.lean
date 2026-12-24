import LowerBounds.Timelock.Statement.FarKeys
/-! The forms of the bound that the proof passes through, and the trees of its main lemma. -/
open scoped ENNReal BigOperators
namespace LowerBounds.Timelock.Far

variable {K : Type*}

noncomputable def offset : ℝ := Real.logb 2 (Real.log 2) - 1 + 1 / Real.log 2

def Bound (K : Type*) : Prop := ∀ (S : Sched K) (ε : ℝ) (T H : ℕ), 0 < ε → (∀ y, S.ServesAt ε T y) →
  len ε H ≤ len ε T * Real.log 2 →
  ENNReal.ofReal ((Real.logb 2 (len ε T / len ε H) - 0.0861) / ε) ≤ Filter.liminf (S.avg H) Filter.atTop

def BoundAt (K : Type*) : Prop := ∀ (S : Sched K) (ε : ℝ) (T H r E : ℕ), 0 < ε → 1 ≤ E → (∀ y, S.ServesAt ε T y) →
  len ε (H + E - 1) ≤ len ε T * Real.log 2 →
  ENNReal.ofReal ((Real.logb 2 (len ε T / len ε (H + E - 1)) - 0.0861) / ε) ≤
    Filter.liminf (S.avgAt H r E) Filter.atTop

def BoundSharp (K : Type*) : Prop := ∀ (S : Sched K) (ε : ℝ) (T H r E : ℕ), 0 < ε → 1 ≤ E → S.Serves ε T →
  ENNReal.ofReal ((Real.logb 2 (len ε T / len ε (H + E - 1)) + offset) / ε) ≤ Filter.liminf (S.avgAt H r E) Filter.atTop

def BoundFin (K : Type*) : Prop := ∀ (S : Sched K) (ε : ℝ) (T H r E J : ℕ), 0 < ε → 1 ≤ E → S.Serves ε T →
  H + E - 1 ≤ T → T ≤ J * E →
  ENNReal.ofReal (((Real.logb 2 (len ε T / len ε (H + E - 1)) + offset) * ((J * E + H + 2 : ℝ) - T)
      - (len ε T - len ε (H + E - 1))) / (ε * E)) ≤ ∑ j ∈ Finset.range J, S.far H (r + j * E)

noncomputable def gk (k L0 G : ℝ) : ℝ := if L0 ≤ G then G * Real.logb 2 (G / (k * L0)) + L0 else 0
noncomputable abbrev g (L0 G : ℝ) : ℝ := gk 2 L0 G

inductive Tr | leaf | node (l r : Tr)
def Tr.size : Tr → ℕ | .leaf => 1 | .node l r => l.size + r.size
noncomputable def Tr.cost (L0 : ℝ) : Tr → ℝ
  | .leaf => 0
  | .node l r => max ((l.size + r.size : ℝ) - L0) 0 + l.cost L0 + r.cost L0

def TreeLemma (k : ℝ) : Prop := ∀ L0 : ℝ, 1 ≤ L0 → ∀ t : Tr, gk k L0 t.size ≤ t.cost L0

end LowerBounds.Timelock.Far
