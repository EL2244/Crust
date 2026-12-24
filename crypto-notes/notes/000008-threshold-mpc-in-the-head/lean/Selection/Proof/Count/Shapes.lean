/-!
Sets of leaves of a heap with `L` leaves, weighted by a power of `z`. A set of `k` leaves below a node of depth `d`, with
`m` inner ancestors from this node on, has the exponent `a k + 1 - m - d`.
-/
namespace Selection.Count

abbrev Shape := List Nat × Nat

/-- The nonempty sets of leaves below `v`, with their exponents. -/
def shapes (L a d v : Nat) : List Shape :=
  if 0 < v ∧ v < L then
    shapes L a (d + 1) (2 * v) ++ shapes L a (d + 1) (2 * v + 1) ++
      (shapes L a (d + 1) (2 * v)).flatMap fun s => (shapes L a (d + 1) (2 * v + 1)).map fun t => (s.1 ++ t.1, s.2 + t.2 + d)
  else [([v], a + 1 - d)]
termination_by L - v

section
variable {α β γ : Type} [Lean.Grind.CommRing α]

def over (l : List β) (f : β → α) : α := l.foldr (fun b s => f b + s) 0

theorem over_cons (b) (l : List β) (f : β → α) : over (b :: l) f = f b + over l f := rfl

theorem over_append (l l' : List β) (f : β → α) : over (l ++ l') f = over l f + over l' f := by
  induction l with
  | nil => simp only [over, List.nil_append, List.foldr_nil]; grind
  | cons b l ih => simp only [List.cons_append, over_cons, ih]; grind

theorem over_pairs (l : List β) (l' : List γ) {δ : Type} (g : β → γ → δ) (f : δ → α) (p : β → α) (q : γ → α) (c : α)
    (h : ∀ s t, f (g s t) = c * (p s * q t)) :
    over (l.flatMap fun s => l'.map (g s)) f = c * (over l p * over l' q) := by
  have h1 (s) : over (l'.map (g s)) f = c * (p s * over l' q) := by
    induction l' with
    | nil => simp only [over, List.map_nil, List.foldr_nil]; grind
    | cons b l ih => simp only [List.map_cons, over_cons, ih, h]; grind
  induction l with
  | nil => simp only [over, List.flatMap_nil, List.foldr_nil]; grind
  | cons b l ih => simp only [List.flatMap_cons, over_append, over_cons, ih, h1]; grind

variable (x : Nat → Bool) (z : α)

def weight (s : Shape) : α := if s.1.all x then z ^ s.2 else 0

def merge (d : Nat) (l r : α) : α := l + r + z ^ d * (l * r)

theorem over_node {L a d v} (h : 0 < v ∧ v < L) : over (shapes L a d v) (weight x z) =
    merge z d (over (shapes L a (d + 1) (2 * v)) (weight x z)) (over (shapes L a (d + 1) (2 * v + 1)) (weight x z)) := by
  rw [shapes, ite_eq_left h, over_append, over_append, merge,
    over_pairs _ _ _ _ (weight x z) (weight x z) (z ^ d) fun s t => ?_]
  simp only [weight, List.all_append, Lean.Grind.Semiring.pow_add]
  cases s.1.all x <;> cases t.1.all x <;> grind

/-- A perfect subtree of height `h` whose first leaf is `s`. -/
def perfect (b D : Nat) : (h s : Nat) → α
  | 0, s => if x s then z ^ b else 0
  | h + 1, s => merge z (D - h) (perfect b D h s) (perfect b D h (s + 2 ^ h))

theorem perfect_shift (b D h s) (hh : h ≤ D + 1) : perfect x z (b + 1) D h s = z * perfect x z b (D + 1) h s := by
  induction h generalizing s with
  | zero => simp only [perfect]; grind
  | succ h ih =>
    simp only [perfect, merge, ih _ (show h ≤ D + 1 by omega), show D + 1 - h = D - h + 1 by omega]; grind

theorem over_perfect {L a} (h : Nat) {d v D : Nat} (h0 : 0 < v) (h1 : L ≤ v * 2 ^ h) (h2 : (v + 1) * 2 ^ h ≤ 2 * L)
    (hD : D + 1 = d + h) : over (shapes L a d v) (weight x z) = perfect x z (a - D) D h (v * 2 ^ h) := by
  induction h generalizing d v with
  | zero =>
    rw [shapes, ite_eq_right (by omega), show a + 1 - d = a - D by omega]
    simp only [over, weight, perfect, List.foldr, List.all_cons, List.all_nil, Bool.and_true, Nat.pow_zero, Nat.mul_one]
    grind
  | succ h ih =>
    have := Nat.two_pow_pos h
    rw [Nat.pow_succ] at h1 h2
    have : v + 1 ≤ (v + 1) * 2 ^ h := Nat.le_mul_of_pos_right _ this
    rw [over_node x z ⟨h0, by grind⟩, ih (by omega) (by grind) (by grind) (by omega),
      ih (by omega) (by grind) (by grind) (by omega), perfect, show D - h = d by omega, Nat.pow_succ]
    congr 2 <;> grind

/-- The tree, down to perfect subtrees with leaves of depth `D + 1` or `D`. -/
inductive Plan where
  | deep (h s : Nat)
  | flat (h s : Nat)
  | node (d : Nat) (l r : Plan)

def Plan.fits (L τ D : Nat) : Plan → (d v : Nat) → Bool
  | deep h s, d, v => 0 < v ∧ L ≤ v * 2 ^ h ∧ (v + 1) * 2 ^ h ≤ 2 * L ∧ d + h = D + 1 ∧ s = v * 2 ^ h % τ
  | flat h s, d, v => 0 < v ∧ L ≤ v * 2 ^ h ∧ (v + 1) * 2 ^ h ≤ 2 * L ∧ d + h = D ∧ s = v * 2 ^ h % τ
  | node d' l r, d, v => d' = d ∧ 0 < v ∧ v < L ∧ l.fits L τ D (d + 1) (2 * v) ∧ r.fits L τ D (d + 1) (2 * v + 1)

def Plan.value (T : Nat → Nat → α) : Plan → α
  | deep h s => T h s
  | flat h s => z * T h s
  | node d l r => merge z d (l.value T) (r.value T)

theorem perfect_congr {x x' : Nat → Bool} (b D h) {s s'} (e : ∀ j, x (s + j) = x' (s' + j)) :
    perfect x z b D h s = perfect x' z b D h s' := by
  induction h generalizing s s' with
  | zero => simp only [perfect, show x s = x' s' from e 0]
  | succ h ih =>
    rw [perfect, perfect, ih e, ih (s := s + 2 ^ h) (s' := s' + 2 ^ h) fun j => by rw [Nat.add_assoc, Nat.add_assoc, e]]

theorem over_plan {L τ a D} (hx : ∀ s, x (s % τ) = x s) (hD : 0 < D) (ha : D ≤ a) (t : Plan) {d v}
    (h : t.fits L τ D d v) : over (shapes L a d v) (weight x z) = t.value z (perfect x z (a - D) D) := by
  have per (b h s) : perfect x z b D h s = perfect x z b D h (s % τ) :=
    perfect_congr z _ _ _ fun j => by rw [← hx, ← hx (s % τ + j), Nat.mod_add_mod]
  induction t generalizing d v with
  | deep h' s =>
    obtain ⟨h0, h1, h2, h3, rfl⟩ := of_decide_eq_true h
    rw [over_perfect x z h' h0 h1 h2 h3.symm, per, Plan.value]
  | flat h' s =>
    obtain ⟨h0, h1, h2, h3, rfl⟩ := of_decide_eq_true h
    rw [over_perfect x z h' (D := D - 1) h0 h1 h2 (by omega), show a - (D - 1) = a - D + 1 by omega,
      perfect_shift _ _ _ _ _ _ (by omega), show D - 1 + 1 = D by omega, per, Plan.value]
  | node d' l r il ir =>
    obtain ⟨rfl, h0, h1, h2, h3⟩ := of_decide_eq_true h
    rw [over_node x z ⟨h0, h1⟩, il h2, ir h3, Plan.value]

end
end Selection.Count
