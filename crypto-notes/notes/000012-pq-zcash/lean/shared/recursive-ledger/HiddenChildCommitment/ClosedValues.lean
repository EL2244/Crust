import HiddenChildCommitment.CommitValues
/-! Closed forms of the values in top. Coin lists l are top first. -/
open Finset Polynomial
namespace TowerProofs.AgreeCount
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
/-- the weight table A at the coins l -/
def val (l : List K) (A : ℕ → K) : K := fA 0 l A 0
theorem fA_lin (m) {κ} (I : Finset κ) (c : κ → K) : ∀ (l : List K) (A : κ → ℕ → K), fA m l (fun i => ∑ k ∈ I, c k * A k i) = fun i => ∑ k ∈ I, c k * fA m l (A k) i
  | [], _ => rfl
  | r :: l, A => Eq.trans (congrArg (fA m l) (funext fun i => by simp only [ta, mul_sum, ← sum_add_distrib, mul_add, mul_left_comm r])) (fA_lin m I c l fun k => ta _ r (A k))
theorem val_sum {κ} (I : Finset κ) (c : κ → K) (l) (A : κ → ℕ → K) : val l (fun i => ∑ k ∈ I, c k * A k i) = ∑ k ∈ I, c k * val l (A k) := congrFun (fA_lin 0 I c l A) 0
theorem val_add (l) (A B : ℕ → K) : val l (fun i => A i + B i) = val l A + val l B := by simpa using val_sum univ 1 l ![A, B]
theorem val_mul (l c) (A : ℕ → K) : val l (fun i => c * A i) = c * val l A := by simpa using val_sum {()} (fun _ => c) l fun _ => A
theorem val_app (l' : List K) : ∀ l A, val l' (fA l'.length l A) = val (l ++ l') A
  | [], _ => rfl
  | r :: l, A => (val_app l' l _).trans (by simp only [val, fA, steps, List.cons_append, List.length_append, zero_add, add_comm l.length])
/-- a product table: the bit b weighs w b -/
theorem val_prod (w : ℕ → K) : ∀ (l : List K) (A : ℕ → K) c, (∀ i < 2 ^ l.length, A i = c * ∏ b ∈ range l.length, if i.testBit b then w b else 1) → val l A = c * ∏ b ∈ range l.length, (w b + l.reverse.getD b 0)
  | [], A, c, h => h 0 one_pos
  | r :: l, A, c, h => by
    have p := pow_succ 2 l.length
    refine (val_prod w l _ (c * (w l.length + r)) fun i u => ?_).trans ?_
    · beta_reduce; rw [ta, zero_add, h _ (by rw [List.length_cons]; omega), h _ (by rw [List.length_cons]; omega), List.length_cons, prod_range_succ, prod_range_succ, Nat.testBit_lt_two_pow u, add_comm i, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow u,
        prod_congr (f := fun b => if (2 ^ l.length + i).testBit b then w b else 1) rfl fun b m => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 m)]]; simp; ring
    · rw [List.length_cons, prod_range_succ, List.reverse_cons, List.getD_append_right _ _ _ _ (by simp), prod_congr (f := fun b => w b + (l.reverse ++ [r]).getD b 0) rfl fun b m => by rw [List.getD_append _ _ _ _ (by simpa using m)]]; simp; ring
def σ (y : K) : K := y * y + y
theorem xw_eq : ∀ n c (z : K), c < 2 ^ n → xw z c = ∏ b ∈ range n, if c.testBit b then σ^[b] z else 1
  | 0, c, z, h => by rw [Nat.lt_one_iff.1 h, xw, XP]; simp
  | n + 1, c, z, h => by
    rw [xw, XP_eq, eval_mul, eval_comp, ← xw, xw_eq n _ _ (by omega), prod_range_succ', mul_comm]
    refine congrArg₂ _ (prod_congr rfl fun b _ => by simp [Nat.testBit_succ, σ, sq]) ?_
    rcases Nat.mod_two_eq_zero_or_one c with e | e <;> simp [e]
theorem val_xw (l) (x : K) : val l (xw x) = ∏ b ∈ range l.length, (σ^[b] x + l.reverse.getD b 0) := (val_prod _ l _ 1 fun i u => by rw [xw_eq _ _ _ u, one_mul]).trans (one_mul _)
theorem ten_mon : ∀ (u : List K) i, ten (mon u) i = ∏ b ∈ range u.length, if i.testBit b then u.getD b 0 else 1
  | [], _ => rfl
  | x :: u, i => by
    rw [show mon (x :: u) = (1, x) :: mon u from rfl, ten, ten_mon u, List.length_cons, prod_range_succ', mul_comm]
    refine congrArg₂ _ (prod_congr rfl fun b _ => by simp [Nat.testBit_succ]) ?_
    rcases Nat.mod_two_eq_zero_or_one i with e | e <;> simp [e]
/-- the 32 conjugates -/
theorem val_conj {l u : List K} (e : u.length = l.length) (x n) : val l (fun i => ∑ j ∈ range n, (x * ten (mon u) i) ^ 2 ^ j) = ∑ j ∈ range n, x ^ 2 ^ j * ∏ b ∈ range l.length, (u.getD b 0 ^ 2 ^ j + l.reverse.getD b 0) := by
  simp only [mul_pow, val_sum]
  exact sum_congr rfl fun j _ => congrArg _ ((val_prod _ l _ 1 fun i _ => by simp only [ten_mon, e, ← prod_pow, ite_pow, one_pow, one_mul]).trans (one_mul _))
/-- the weights after a query round -/
theorem val_qry {t} (l) (A Z : ℕ → K) (γ) (g x : Fin t → K) : val l (fun i => A i + γ * Z i + ∑ j, g j * xw (x j) i) = val l A + γ * val l Z + ∑ j, g j * ∏ b ∈ range l.length, (σ^[b] (x j) + l.reverse.getD b 0) := by
  simp only [val_add, val_mul, val_sum, val_xw]
theorem val_zero (l : List K) : val l 0 = 0 := by simpa [Pi.zero_def] using val_mul l 0 0
/-- the ring sum by Horner's rule -/
theorem horner (x : K) : ∀ n (y : ℕ → K), (List.range n).foldr (fun j c => c * c + y j * x) 0 = ∑ j ∈ range n, x ^ 2 ^ j * y j ^ 2 ^ j
  | 0, _ => rfl
  | n + 1, y => by
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, horner x n fun j => y (j + 1), sum_range_succ', ← sq, sum_pow_char]
    simp only [mul_pow, ← pow_mul, ← pow_succ, pow_zero, pow_one, mul_comm x]
/-- normalised points: u (x + 1) = x turns eq into a monomial table -/
theorem eq_mon : ∀ {u x : List K}, List.Forall₂ (fun u x => u * (x + 1) = x) u x → ∀ i < 2 ^ x.length, eqT x i = (x.map (· + 1)).prod * ten (mon u) i
  | _, _, .nil, i, h => by simp_all [eqT, mon, ten]
  | _, _, .cons (a := u) (b := x) e f, i, h => by
    rw [eqT, eq_mon f _ (by rw [List.length_cons, pow_succ] at h; omega), show mon (u :: _) = (1, u) :: mon _ from rfl, ten, List.map_cons, List.prod_cons, CharTwo.sub_eq_add]
    split; ring; nth_rw 1 [← e]; ring
/-- level 0: a word is two rows; b = bar -/
theorem fF_two (l : List K) (r) (d : ℕ → K) : fF (l ++ [r]) d 0 = ∑ i ∈ range (2 ^ l.length), ten (mon l.reverse) i * (d (2 * i) + r * d (2 * i + 1)) := by
  rw [fF_eq, List.length_append, List.length_singleton, sum_pow, List.reverse_append]
  exact sum_congr rfl fun i _ => by simp [mon, ten, show (2 * i + 1) / 2 = i by omega]; ring
theorem bar_sum {κ} (I : Finset κ) (b : K →+* K) (h : ∀ x, b (b x) = x) (c u : κ → K) (r β) : ∑ i ∈ I, c i * (u i + β * (u i + b (u i)) + r * (u i + b (u i))) = ∑ i ∈ I, c i * u i + (r + β) * (∑ i ∈ I, c i * u i + b (∑ i ∈ I, b (c i) * u i)) := by
  simp only [map_sum, map_mul, h, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
#print axioms val_conj
end TowerProofs.AgreeCount
