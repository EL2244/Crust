import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
/-! Rule C2 for an aggregate that covers more statements than the block holds, and the counting
argument of Theorem 7, the lower bound on young entries held. -/
namespace AggregateRetention
inductive Call (K X : Type) | stm (x : X) | node (a b : K) | emp
/- H hashes statements, pairs of nodes and the empty input. C is a set of its calls. -/
variable {K X : Type} (H : Call K X → K) (C : Call K X → Prop) (valid : X → Prop)

/-- Roots for which the extracted derivation (any levels, any shape) exists. -/
inductive Proved : K → Prop
  | empty : C .emp → Proved (H .emp)
  | leaf (x) : C (.stm x) → valid x → Proved (H (.stm x))
  | node {a b} : C (.node a b) → Proved a → Proved b → Proved (H (.node a b))

/-- Pruned multiproof carried by a block. -/
inductive PT (K X : Type) | leaf (x : X) | pruned (k : K) | node (l r : PT K X)
def PT.root : PT K X → K
  | .leaf x => H (.stm x)
  | .pruned k => k
  | .node l r => H (.node l.root r.root)
def PT.cov : PT K X → List X
  | .leaf x => [x]
  | .pruned _ => []
  | .node l r => l.cov ++ r.cov
def PT.In : PT K X → Prop
  | .leaf x => C (.stm x)
  | .pruned _ => True
  | .node l r => C (.node (l.root H) (r.root H)) ∧ l.In ∧ r.In

theorem cover (inj : ∀ x y, C x → C y → H x = H y → x = y) :
    ∀ (t : PT K X) (D : K), Proved H C valid D → t.In H C → t.root H = D → ∀ x ∈ t.cov, valid x
  | .pruned _, _, _, _, _, x, hx => by simp [PT.cov] at hx
  | .leaf y, D, h, c, e, x, hx => by
    obtain rfl : x = y := by simpa [PT.cov] using hx
    cases h with
    | empty a => cases inj _ _ c a e
    | leaf z a v => cases inj _ _ c a e; exact v
    | node a _ _ => cases inj _ _ c a e
  | .node l r, D, h, c, e, x, hx => by
    cases h with
    | empty a => cases inj _ _ c.1 a e
    | leaf z a v => cases inj _ _ c.1 a e
    | node a ha hb =>
      obtain ⟨e1, e2⟩ := Call.node.inj (inj _ _ c.1 a e)
      rcases List.mem_append.mp hx with m | m
      · exact cover inj l _ ha c.2.1 e1 x m
      · exact cover inj r _ hb c.2.2 e2 x m

/-- A block may use part of an aggregate with no new proof: it keeps the statements satisfying p
and replaces the others by their hashes. The root is unchanged. -/
def PT.keep (p : X → Bool) : PT K X → PT K X
  | .leaf x => if p x then .leaf x else .pruned (H (.stm x))
  | .pruned k => .pruned k
  | .node l r => .node (l.keep p) (r.keep p)
theorem keep_spec (p : X → Bool) : ∀ t : PT K X,
    (t.keep H p).root H = t.root H ∧ (t.keep H p).cov = t.cov.filter p
  | .leaf x => by cases h : p x <;> simp [PT.keep, PT.root, PT.cov, h]
  | .pruned k => by simp [PT.keep, PT.cov]
  | .node l r => by simp [PT.keep, PT.root, PT.cov, keep_spec p l, keep_spec p r]

section RetentionCounting
open Finset
/-- At most S.card * y of the times x < n have residence < y. -/
theorem short_le {τ : Type} (S : Finset τ) (cl : τ → ℕ) (tab : ℕ → τ) (n y : ℕ)
    (h : ∀ x < n, tab x ∈ S ∧ x ≤ cl (tab x)) :
    ((range n).filter fun x => ¬ x + y ≤ cl (tab x)).card ≤ S.card * y := by
  have : ((range n).filter fun x => ¬ x + y ≤ cl (tab x)) ⊆ S.biUnion fun s => Ico (cl s + 1 - y) (cl s + 1) := by
    intro x hx
    obtain ⟨a, b⟩ := mem_filter.mp hx
    obtain ⟨c, e⟩ := h x (mem_range.mp a)
    exact mem_biUnion.mpr ⟨tab x, c, mem_Ico.mpr ⟨by omega, by omega⟩⟩
  refine (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ fun s _ => ?_)
  rw [Nat.card_Ico]; omega

theorem avg (p : ℕ → ℝ) (n y : ℕ) (hy : 0 < y) :
    ∃ t ∈ range (n + y), y * ∑ x ∈ range n, p x ≤
      (n + y : ℕ) * ∑ x ∈ range n, if x ≤ t ∧ t < x + y then p x else 0 := by
  apply exists_le_of_sum_le ⟨0, mem_range.mpr (by omega)⟩
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_comm, mul_sum (range n) p]
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have := mem_range.mp hx
  have e : (range (n + y)).filter (fun t => x ≤ t ∧ t < x + y) = Ico x (x + y) := by
    ext t; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [← sum_filter, e, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel_left]

/-- Ω: secrets with weights w; S ω: the <= K tables read; tab ω x: table of a spend at x;
py x: probability that a young entry filed at x resides >= y; E = e^eps; n = 2 K y.
At some time t the expected number (per unit of traffic) of young entries held is >= (1/2 - δ) n / ((2 K + 1) E). -/
theorem young_held_bound {τ Ω : Type} (O : Finset Ω) (w : Ω → ℝ) (w0 : ∀ ω ∈ O, 0 ≤ w ω) (w1 : ∑ ω ∈ O, w ω = 1)
    (K y : ℕ) (hy : 0 < y) (S : Ω → Finset τ) (hS : ∀ ω ∈ O, (S ω).card ≤ K)
    (cl : τ → ℕ) (tab : Ω → ℕ → τ) (h : ∀ ω ∈ O, ∀ x < 2 * K * y, tab ω x ∈ S ω ∧ x ≤ cl (tab ω x))
    (py : ℕ → ℝ) (p0 : ∀ x, 0 ≤ py x) (E δ : ℝ) (hE : 0 ≤ E)
    (dp : ∀ x < 2 * K * y, (∑ ω ∈ O, w ω * if x + y ≤ cl (tab ω x) then 1 else 0) ≤ E * py x + δ) :
    ∃ t, (1 / 2 - δ) * (2 * K * y : ℕ) ≤
      (2 * K + 1) * E * ∑ x ∈ range (2 * K * y), if x ≤ t ∧ t < x + y then py x else 0 := by
  obtain ⟨t, _, ht⟩ := avg py (2 * K * y) y hy
  refine ⟨t, ?_⟩
  have W0 : 0 ≤ ∑ x ∈ range (2 * K * y), if x ≤ t ∧ t < x + y then py x else 0 :=
    sum_nonneg fun x _ => by split_ifs; exacts [p0 x, le_rfl]
  have a1 : ∀ ω ∈ O, ((K * y : ℕ) : ℝ) ≤ ∑ x ∈ range (2 * K * y), if x + y ≤ cl (tab ω x) then (1:ℝ) else 0 := by
    intro ω ho
    rw [sum_boole]
    have c1 := short_le (S ω) cl (tab ω) _ y (h ω ho)
    have c2 := card_filter_add_card_filter_not (s := range (2 * K * y)) (fun x => x + y ≤ cl (tab ω x))
    have c3 := Nat.mul_le_mul_right y (hS ω ho)
    rw [card_range] at c2
    have c4 : 2 * K * y = K * y + K * y := by rw [Nat.mul_assoc, two_mul]
    exact Nat.cast_le.mpr (by omega)
  have a2 : ((K * y : ℕ) : ℝ) ≤ ∑ x ∈ range (2 * K * y), (E * py x + δ) := by
    refine le_trans ?_ (sum_le_sum fun x hx => dp x (mem_range.mp hx))
    rw [sum_comm]
    calc ((K * y : ℕ) : ℝ) = ∑ ω ∈ O, w ω * (K * y : ℕ) := by rw [← sum_mul, w1, one_mul]
      _ ≤ _ := sum_le_sum fun ω ho => by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (a1 ω ho) (w0 ω ho)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at a2
  generalize (∑ x ∈ range (2 * K * y), if x ≤ t ∧ t < x + y then py x else 0) = W at *
  generalize (∑ x ∈ range (2 * K * y), py x) = Y at *
  push_cast at *
  have y0 : (0:ℝ) < y := Nat.cast_pos.mpr hy
  have b1 : Y ≤ (2 * K + 1) * W := by
    apply le_of_mul_le_mul_left _ y0
    nlinarith
  have b2 := mul_le_mul_of_nonneg_left b1 hE
  nlinarith
end RetentionCounting

#print axioms cover
#print axioms keep_spec
#print axioms young_held_bound
end AggregateRetention
