import Faest.Proof.ProbSim
import Faest.Proof.AvgReg
/-! Three bounds on the table of one random oracle: collisions, loads, and pairs under a bounded load. -/
namespace Faest.Binding
open Prog
variable {m : Nat} {α : Type} {t : Tag} {p : Prog (RO m) α} {q : Nat}

def table (t : Tag) (c : Cache m) : Cache m := c.filter (·.1.tag = t)

/-- `V n l` bounds the value of the table `l` after `n` more queries. -/
theorem budget {f : Cache m → Rat} (V : Nat → Cache m → Rat) (h0 : ∀ n l, f l ≤ V n l)
    (step : ∀ n l x, (avg fun a => V n ((x, a) :: l)) ≤ V (n + 1) l)
    (hp : p.AtMost (fun x : Query => x.tag = t) q) (c : Cache m) :
    wp p c (fun r => f (table t r.2)) ≤ V q (table t c) := by
  induction p generalizing c q with
  | pure a => rw [wp_pure]; exact h0 _ _
  | unif n k ih => rw [wp_unif]; exact avg_le fun i => ih i (hp i) c
  | query x k ih =>
    obtain ⟨h1, h2⟩ := atMost_query.1 hp
    have h3 (a) : (k a).AtMost (fun x : Query => x.tag = t) q := (h2 a).mono (by split <;> omega)
    change wp ((ask (S := RO m) x).bind k) c _ ≤ _
    rw [wp_bind]
    cases hx : c.lookup x with
    | some a => rw [wp_ask_hit hx]; exact ih a (h3 a) c
    | none =>
      rw [wp_ask_miss hx]
      by_cases e : x.tag = t
      · obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by have := h1 (by simpa using e); omega⟩
        refine Rat.le_trans (avg_mono fun a => ?_) (step n _ x)
        have := ih a (q := n) (by simpa [e] using h2 a) ((x, a) :: c)
        rwa [show table t ((x, a) :: c) = (x, a) :: table t c by simp [table, e]] at this
      · refine avg_le fun a => ?_
        have := ih a (h3 a) ((x, a) :: c)
        rwa [show table t ((x, a) :: c) = table t c by simp [table, e]] at this

def unit (n : Nat) : Rat := (2 ^ n)⁻¹
theorem unit_nn (n) : 0 ≤ unit n := Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide)))

theorem hit_le {n : Nat} (hn : n ≤ m) {P : BitVec m → Prop} {Q : Prop} (s : List (BitVec n))
    (h : ∀ a, P a → Q ∨ a.setWidth n ∈ s) : (avg fun a => ind (P a)) ≤ ind Q + s.length * unit n := by
  refine Rat.le_trans (avg_mono fun a => Rat.le_trans (ind_mono (h a)) (ind_or_le _ _)) ?_
  rw [avg_add, avg_const]
  exact Rat.add_le_add_left.2 (avg_ind_setWidth_mem hn s)

def Collides (n : Nat) (l : Cache m) : Prop := ∃ e ∈ l, ∃ e' ∈ l, e.1 ≠ e'.1 ∧ e.2.setWidth n = e'.2.setWidth n

theorem collides_le {n} (hn : n ≤ m) (hp : p.AtMost (fun x : Query => x.tag = t) q) :
    wp p [] (fun r => ind (Collides n (table t r.2))) ≤ q * q * unit n / 2 := by
  have u := unit_nn n
  have nn (a b : Nat) : 0 ≤ a * b * unit n := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) u
  refine Rat.le_trans (budget (f := fun l => ind (Collides n l))
    (fun k l => ind (Collides n l) + (k * l.length * unit n + k * k * unit n / 2))
    (fun k l => by have := nn k k; have := nn k l.length; clear nn; grind) (fun k l x => ?_) hp []) ?_
  · have := hit_le hn (P := fun a => Collides n ((x, a) :: l)) (Q := Collides n l) (l.map (·.2.setWidth n)) (by
      rintro a ⟨e, he, e', he', hne, h⟩
      rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
      · exact (hne rfl).elim
      · exact .inr (List.mem_map.2 ⟨e', he', h.symm⟩)
      · exact .inr (List.mem_map.2 ⟨e, he, h⟩)
      · exact .inl ⟨e, he, e', he', hne, h⟩)
    simp only [List.length_cons, List.length_map] at this ⊢
    rw [avg_add, avg_const]
    simp only [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
    clear nn; grind
  · rw [ind_false (by rintro ⟨_, h, _⟩; cases h)]; simp [table, Rat.zero_add]

/-- `1 / k!` -/
def invFact : Nat → Rat
  | 0 => 1
  | k + 1 => invFact k * ((k + 1 : Nat) : Rat)⁻¹

theorem invFact_nn : ∀ k, 0 ≤ invFact k
  | 0 => by decide
  | k + 1 => Rat.mul_nonneg (invFact_nn k) (Rat.le_of_lt (Rat.inv_pos.2 (Rat.natCast_pos.2 k.succ_pos)))

theorem bernoulli {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) : ∀ k : Nat, x ^ k * (x + (k + 1) * y) ≤ (x + y) ^ (k + 1)
  | 0 => by simp [Rat.zero_add]
  | k + 1 => by
    have h := Rat.mul_le_mul_of_nonneg_right (bernoulli hx hy k) (Rat.add_nonneg hx hy)
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (n := k) hx) (Rat.natCast_nonneg (a := k + 1))) (Rat.mul_nonneg hy hy)
    rw [Rat.pow_succ _ (k + 1), Rat.pow_succ x]
    simp only [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at this ⊢
    generalize x ^ k = a at *; generalize (x + y) ^ (k + 1) = b at *; generalize (k : Rat) = c at *
    grind

/-- If each answer is marked with probability at most `y`, then `k` are marked with probability at most `(q y)^k / k!`. -/
theorem load_le (P : Query × BitVec m → Bool) {y : Rat} (hy : 0 ≤ y) (h : ∀ x, (avg fun a => ind (P (x, a) = true)) ≤ y)
    (hp : p.AtMost (fun x : Query => x.tag = t) q) (k : Nat) :
    wp p [] (fun r => ind (k ≤ (table t r.2).countP P)) ≤ (q * y) ^ k * invFact k := by
  have ny (n : Nat) : 0 ≤ n * y := Rat.mul_nonneg Rat.natCast_nonneg hy
  have nn (n j : Nat) : 0 ≤ (n * y) ^ j * invFact j := Rat.mul_nonneg (Rat.pow_nonneg (ny n)) (invFact_nn j)
  refine budget (f := fun l => ind (k ≤ l.countP P)) (fun n l => (n * y) ^ (k - l.countP P) * invFact (k - l.countP P))
    (fun n l => ind_le_of (nn _ _) fun e => by simp [Nat.sub_eq_zero_of_le e, invFact]) (fun n l x => ?_) hp []
  simp only [List.countP_cons, Nat.sub_add_eq]
  cases k - l.countP P with
  | zero => exact avg_le fun a => by simp
  | succ j =>
    refine Rat.le_trans (avg_mono (g := fun a => (n * y) ^ (j + 1) * invFact (j + 1) + (n * y) ^ j * invFact j * ind (P (x, a) = true))
      fun a => ?_) ?_
    · by_cases e : P (x, a) = true
      · rw [ind_true e, ite_eq_left e, Rat.mul_one, Nat.add_sub_cancel]
        exact Rat.le_trans (by rw [Rat.zero_add]; exact Rat.le_refl) (Rat.add_le_add_right.2 (nn _ _))
      · rw [ind_false e, ite_eq_right e, Rat.mul_zero, Rat.add_zero]; exact Rat.le_refl
    rw [avg_add, avg_const, avg_mul_left]
    refine Rat.le_trans (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (h x) (nn n j))) ?_
    have e : invFact j = invFact (j + 1) * ((j + 1 : Nat) : Rat) := by
      rw [invFact, Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.2 j.succ_pos)), Rat.mul_one]
    rw [show ((n + 1 : Nat) : Rat) * y = n * y + y by simp [Rat.add_mul]]
    refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_right (bernoulli (ny n) hy j) (invFact_nn _))
    rw [e, Rat.pow_succ]; clear e nn ny h hp
    simp only [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
    generalize (n * y) ^ j = a; grind

/-- Two related queries have the same answer. -/
def Paired {n} (R : Query → Query → BitVec n → Bool) (l : Cache m) : Prop :=
  ∃ e ∈ l, ∃ e' ∈ l, R e'.1 e.1 (e.2.setWidth n) = true ∧ e.2.setWidth n = e'.2.setWidth n

def Light {n} (R : Query → Query → BitVec n → Bool) (k : Nat) (l : Cache m) : Prop :=
  ∀ x, l.countP (fun e => R x e.1 (e.2.setWidth n)) ≤ k

theorem paired_le {n} (hn : n ≤ m) (R : Query → Query → BitVec n → Bool) (irr : ∀ x v, R x x v ≠ true)
    (sym : ∀ x y v, R x y v = true → R y x v = true) (hp : p.AtMost (fun x : Query => x.tag = t) q) (k : Nat) :
    wp p [] (fun r => ind (Paired R (table t r.2) ∧ Light R k (table t r.2))) ≤ q * (k * unit n) := by
  have u : 0 ≤ k * unit n := Rat.mul_nonneg Rat.natCast_nonneg (unit_nn n)
  refine Rat.le_trans (budget (f := fun l => ind (Paired R l ∧ Light R k l))
    (fun j l => ind (Paired R l ∧ Light R k l) + j * (k * unit n))
    (fun j l => by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := j)) u; grind) (fun j l x => ?_) hp []) ?_
  · let s := (l.filter fun e => R x e.1 (e.2.setWidth n)).map (·.2.setWidth n)
    have := hit_le hn (P := fun a => Paired R ((x, a) :: l) ∧ Light R k ((x, a) :: l)) (Q := Paired R l ∧ Light R k l) (s.take k) (by
      rintro a ⟨⟨e, he, e', he', r, h⟩, hl⟩
      have hl' : Light R k l := fun y => Nat.le_trans (by rw [List.countP_cons]; omega) (hl y)
      rw [List.take_of_length_le (by simpa [s, List.countP_eq_length_filter] using hl' x)]
      rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
      · exact (irr _ _ r).elim
      · exact .inr (List.mem_map.2 ⟨e', List.mem_filter.2 ⟨he', h ▸ sym _ _ _ r⟩, h.symm⟩)
      · exact .inr (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, r⟩, h⟩)
      · exact .inl ⟨⟨e, he, e', he', r, h⟩, hl'⟩)
    replace := Rat.le_trans this (Rat.add_le_add_left.2
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (List.length_take_le k s)) (unit_nn n)))
    rw [avg_add, avg_const]
    refine Rat.le_trans (Rat.add_le_add_right.2 this) ?_
    simp only [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
    clear this irr sym; grind
  · rw [ind_false (by rintro ⟨⟨_, h, _⟩, _⟩; cases h), Rat.zero_add]; exact Rat.le_refl

end Faest.Binding
