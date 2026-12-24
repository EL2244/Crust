import Pingo.Robust.Statement.Disputes
/-! The own leaf opens against the own root, and another leaf opens only beside a clash. -/
noncomputable section
namespace Pingo.Robust.Proof.Disputes
open Pair
variable {Leaf Dg : Type} (h : Input Leaf Dg → Dg) (own : ℕ → Leaf)

theorem head_mem (d k : ℕ) (x : Input Leaf Dg) (l : List Dg) : x ∈ climb h d k x l := by
  cases l <;> simp [climb]

theorem last_cons (d k : ℕ) (x : Input Leaf Dg) (y : Dg) (l : List Dg) : (climb h d k x (y :: l)).getLast? =
    (climb h (d + 1) (k / 2) (if k % 2 = 0 then .node d (k / 2) (h x) y else .node d (k / 2) y (h x)) l).getLast? := by
  rw [climb, List.getLast?_cons, List.getLast?_eq_some_getLast (List.ne_nil_of_mem (head_mem h ..))]
  rfl

/-- The node above a node of the own tree and its sibling. -/
theorem step (d p : ℕ) : (if p % 2 = 0 then Input.node d (p / 2) (h (built h own d p)) (h (built h own d (p ^^^ 1)))
    else .node d (p / 2) (h (built h own d (p ^^^ 1))) (h (built h own d p))) = built h own (d + 1) (p / 2) := by
  rw [built]
  split_ifs with e
  · rw [Nat.xor_one_of_even (Nat.even_iff.2 e), show 2 * (p / 2) = p by omega]
  · rw [Nat.xor_one_of_odd (Nat.odd_iff.2 (by omega)), show 2 * (p / 2) + 1 = p by omega, show 2 * (p / 2) = p - 1 by omega]

theorem climb_own (n d p : ℕ) :
    (climb h d p (built h own d p) ((List.range n).map fun j => h (built h own (d + j) (p / 2 ^ j ^^^ 1)))).getLast? =
      some (built h own (d + n) (p / 2 ^ n)) := by
  induction n generalizing d p with
  | zero => simp [climb]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, last_cons, List.map_map, pow_zero, Nat.div_one, add_zero, step]
    have := ih (d + 1) (p / 2)
    simp only [Nat.div_div_eq_div_mul, add_assoc, add_comm 1, ← pow_succ'] at this
    exact this

/-- The own leaf and its path give the root of the own tree. -/
theorem opens_own {depth k : ℕ} (hk : k < 2 ^ depth) : Opens h depth (h (built h own depth 0)) k (own k, path h own depth k) := by
  refine ⟨hk, by simp [path], _, ?_, rfl⟩
  have := climb_own h own depth 0 k
  simp only [zero_add, Nat.div_eq_of_lt hk] at this
  exact this

theorem climb_clash (l : List Dg) (d p : ℕ) (x y : Input Leaf Dg) (hp : p < 2 ^ l.length) (hy : y ∈ (climb h d p x l).getLast?)
    (e : h y = h (built h own (d + l.length) 0)) : x = built h own d p ∨ ∃ x' ∈ climb h d p x l, ∃ d' ≤ d + l.length,
      ∃ p' < 2 ^ (d + l.length - d'), x' ≠ built h own d' p' ∧ h x' = h (built h own d' p') := by
  have here (e : h x = h (built h own d p)) := (em (x = built h own d p)).imp_right fun ne =>
    (⟨x, head_mem h .., d, Nat.le_add_right .., p, by simpa using hp, ne, e⟩ : ∃ x' ∈ climb h d p x l, ∃ d' ≤ d + l.length,
      ∃ p' < 2 ^ (d + l.length - d'), x' ≠ built h own d' p' ∧ h x' = h (built h own d' p'))
  induction l generalizing d p x with
  | nil =>
    obtain rfl : x = y := by simpa [climb] using hy
    obtain rfl : p = 0 := by simpa using hp
    exact here e
  | cons z l ih =>
    rw [last_cons] at hy
    have hp' : p / 2 < 2 ^ l.length := by rw [List.length_cons, pow_succ] at hp; omega
    have len : d + (z :: l).length = d + 1 + l.length := by rw [List.length_cons]; omega
    rw [len] at e
    rcases ih (d + 1) (p / 2) _ hp' hy e (fun e => (em _).imp_right fun ne =>
      ⟨_, head_mem h .., d + 1, Nat.le_add_right .., p / 2, by simpa using hp', ne, e⟩) with k | ⟨x', m, k⟩
    · refine here ?_
      rw [built] at k
      split_ifs at k with c
      · rw [(Input.node.inj k).2.2.1, show 2 * (p / 2) = p by omega]
      · rw [(Input.node.inj k).2.2.2, show 2 * (p / 2) + 1 = p by omega]
    · exact .inr ⟨x', List.mem_cons_of_mem _ m, len ▸ k⟩

/-- An opening against the root of the own tree shows the own leaf, or a clash. -/
theorem opens_clash {depth k : ℕ} {o : Leaf × List Dg} (ho : Opens h depth (h (built h own depth 0)) k o) :
    o.1 = own k ∨ Clash h own depth k o := by
  obtain ⟨hk, rfl, y, hy, e⟩ := ho
  have := climb_clash h own o.2 0 k _ y hk hy (by rwa [zero_add])
  simp only [zero_add] at this
  exact this.imp_left fun e => (Input.leaf.inj e).2

/-- A hash that is one to one has no clash. -/
theorem no_clash (inj : Function.Injective h) (depth k : ℕ) (o : Leaf × List Dg) : ¬ Clash h own depth k o :=
  fun ⟨_, _, _, _, _, _, ne, e⟩ => ne (inj e)

end Pingo.Robust.Proof.Disputes
