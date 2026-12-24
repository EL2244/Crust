import Ml87.Glaze.Centred.JointTest.Proof.Share.Plan
-- A copy of `Glaze.Centred.JointTest.Proof.Share.RestsLists` at the constants of ML-DSA-87.
/-! # The remainder in numbers: lists of summaries, and digits -/
namespace JointTest.Share.Rest
open Finset

/-- The number of roots with a skew, the two spreads and the number of odd skews, each cut at the value that decides. -/
abbrev St := ℕ × ℕ × ℕ × ℕ
def St.mul (s t : St) : St := (min (s.1 + t.1) 2, min (s.2.1 + t.2.1) 4, min (s.2.2.1 + t.2.2.1) 4, min (s.2.2.2 + t.2.2.2) 1)
def same (s t : St) : Bool := Nat.beq s.1 t.1 && Nat.beq s.2.1 t.2.1 && Nat.beq s.2.2.1 t.2.2.1 && Nat.beq s.2.2.2 t.2.2.2
abbrev Tab := List (St × ℕ)
/-- Computes the number first. -/
def seq {α : Type} (n : ℕ) (a : α) : α := cond (Nat.beq n 0) a a
def ins (s : St) (x : ℕ) : Tab → Tab
  | [] => [(s, x)]
  | p :: t => cond (same s p.1) (seq (x + p.2) ((p.1, x + p.2) :: t)) (p :: ins s x t)
def put (s : St) (x : ℕ) (l : Tab) : Tab := cond (Nat.beq x 0) l (ins s x l)
def loop (f : ℕ → Tab → Tab) : ℕ → Tab → Tab | 0, l => l | n + 1, l => seq (f n l).length (loop f n (f n l))
def each (f : St × ℕ → Tab → Tab) : Tab → Tab → Tab | [], l => l | p :: t, l => seq (f p l).length (each f t (f p l))
def join (l l' : Tab) : Tab := each (fun p => each (fun q => put (p.1.mul q.1) (p.2 * q.2)) l') l []
def tot (ψ : St → ℕ) : Tab → ℕ | [] => 0 | p :: t => ψ p.1 * p.2 + tot ψ t
def nsum (f : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | n + 1 => nsum f n + f n
def qsum (f : ℕ → ℚ) : ℕ → ℚ | 0 => 0 | n + 1 => qsum f n + f n

@[simp] theorem seq_eq {α : Type} (n : ℕ) (a : α) : seq n a = a := by unfold seq; cases Nat.beq n 0 <;> rfl
theorem nsum_eq (f : ℕ → ℕ) (n : ℕ) : nsum f n = ∑ i ∈ range n, f i := by
  induction n with | zero => rfl | succ n ih => rw [nsum, ih, sum_range_succ]
theorem qsum_eq (f : ℕ → ℚ) (n : ℕ) : qsum f n = ∑ i ∈ range n, f i := by
  induction n with | zero => rfl | succ n ih => rw [qsum, ih, sum_range_succ]
variable (ψ : St → ℕ)
theorem tot_ins (s x l) : tot ψ (ins s x l) = ψ s * x + tot ψ l := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    rw [ins]
    cases h : same s p.1
    · simp only [cond_false, tot, ih]; omega
    · obtain rfl : s = p.1 := by
        simp only [same, Bool.and_eq_true, Nat.beq_eq] at h
        exact Prod.ext h.1.1.1 (Prod.ext h.1.1.2 (Prod.ext h.1.2 h.2))
      simp only [cond_true, seq_eq, tot, mul_add, add_assoc]
theorem tot_put (s x l) : tot ψ (put s x l) = ψ s * x + tot ψ l := by
  rw [put]
  cases h : Nat.beq x 0
  · exact tot_ins ..
  · rw [Nat.eq_of_beq_eq_true h]; simp
theorem tot_loop {f : ℕ → Tab → Tab} {δ : ℕ → ℕ} (h : ∀ i l, tot ψ (f i l) = δ i + tot ψ l) (n l) :
    tot ψ (loop f n l) = ∑ i ∈ range n, δ i + tot ψ l := by
  induction n generalizing l with
  | zero => simp [loop]
  | succ n ih => rw [loop, seq_eq, ih, h, sum_range_succ, add_assoc]
theorem tot_each {f : St × ℕ → Tab → Tab} {δ : St → ℕ} {y : ℕ} (h : ∀ p l, tot ψ (f p l) = δ p.1 * p.2 * y + tot ψ l) (t l) :
    tot ψ (each f t l) = tot δ t * y + tot ψ l := by
  induction t generalizing l with
  | nil => simp [each, tot]
  | cons p t ih => rw [each, seq_eq, ih, h, tot]; ring
theorem tot_join (l l' : Tab) : tot ψ (join l l') = tot (fun s => tot (fun t => ψ (s.mul t)) l') l := by
  rw [join, tot_each ψ (y := 1) (δ := fun s => tot (fun t => ψ (s.mul t)) l') fun p l₀ => by
    rw [tot_each ψ (y := p.2) (δ := fun t => ψ (p.1.mul t)) fun q l₁ => by rw [tot_put]; ring, mul_one], mul_one]
  rfl

/-- If all weights together stay under the base, a digit is the sum of the weights at its place. -/
theorem digit {ι : Type} (s : Finset ι) (G key : ι → ℕ) {B : ℕ} (h : ∑ z ∈ s, G z < B) (j : ℕ) :
    (∑ z ∈ s, G z * B ^ key z) / B ^ j % B = ∑ z ∈ s with key z = j, G z := by
  have B0 : 0 < B := by omega
  have lo : ∑ z ∈ s with key z < j, G z * B ^ key z < B ^ j := by
    cases j with
    | zero => simp
    | succ j =>
      calc _ ≤ ∑ z ∈ s with key z < j + 1, G z * B ^ j :=
            sum_le_sum fun z hz => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right B0 (by have := (mem_filter.1 hz).2; omega))
        _ ≤ (∑ z ∈ s, G z) * B ^ j := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ (sum_le_sum_of_subset (filter_subset ..))
        _ < _ := by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right h (by positivity)
  have e : ∑ z ∈ s, G z * B ^ key z = ∑ z ∈ s with key z < j, G z * B ^ key z +
      B ^ j * (∑ z ∈ s with key z = j, G z + B * ∑ z ∈ s with j < key z, G z * B ^ (key z - j - 1)) := by
    simp only [sum_filter, mul_add, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rcases lt_trichotomy (key z) j with a | a | a
    · rw [if_pos a, if_neg a.ne, if_neg a.not_gt]; simp
    · rw [if_neg a.not_lt, if_pos a, if_neg a.not_gt, a]; simp [mul_comm]
    · rw [if_neg a.not_gt, if_neg a.ne', if_pos a, show key z = j + (1 + (key z - j - 1)) by omega]
      simp only [pow_add, Nat.add_sub_cancel_left]; ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lo, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ((sum_le_sum_of_subset (filter_subset ..)).trans_lt h)]

/-- Two sums over choices root by root are one. -/
theorem pi_sigma {A B M : Type} [AddCommMonoid M] (s : Fin 5 → Finset A) (t : A → Finset B) (f : (Fin 5 → A) → (Fin 5 → B) → M) :
    ∑ x ∈ Fintype.piFinset s, ∑ y ∈ Fintype.piFinset (fun i => t (x i)), f x y =
      ∑ z ∈ Fintype.piFinset (fun i => (s i).sigma fun a => t a), f (fun i => (z i).1) fun i => (z i).2 := by
  rw [sum_sigma']
  refine sum_nbij' (fun p i => ⟨p.1 i, p.2 i⟩) (fun z => ⟨fun i => (z i).1, fun i => (z i).2⟩) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl
  · simp only [mem_sigma, Fintype.mem_piFinset]; exact fun p h i => ⟨h.1 i, h.2 i⟩
  · simp only [mem_sigma, Fintype.mem_piFinset]; exact fun z h => ⟨fun i => (h i).1, fun i => (h i).2⟩
theorem pi_succ {A M : Type} [AddCommMonoid M] {n : ℕ} (s : Fin (n + 1) → Finset A) (f : (Fin (n + 1) → A) → M) :
    ∑ z ∈ Fintype.piFinset s, f z = ∑ a ∈ s 0, ∑ z ∈ Fintype.piFinset (fun i => s i.succ), f (Fin.cons a z) := by
  rw [sum_sigma']
  refine sum_nbij' (fun z => ⟨z 0, fun i => z i.succ⟩) (fun p => Fin.cons p.1 p.2) ?_ ?_ (fun z _ => Fin.cons_self_tail z) (fun _ _ => rfl)
    fun z _ => by rw [show (Fin.cons (z 0) fun i => z i.succ : Fin (n + 1) → A) = z from Fin.cons_self_tail z]
  · simp only [mem_sigma, Fintype.mem_piFinset]; exact fun z h => ⟨h 0, fun i => h _⟩
  · simp only [mem_sigma, Fintype.mem_piFinset]; exact fun p h i => Fin.cases h.1 h.2 i
/-- The product of five tables. -/
theorem tot_five {A : Type} (s : Fin 5 → Finset A) (κ : A → St) (g : Fin 5 → A → ℕ) (L : Fin 5 → Tab)
    (h : ∀ i ψ, tot ψ (L i) = ∑ c ∈ s i, ψ (κ c) * g i c) :
    tot ψ (join (join (join (join (L 0) (L 1)) (L 2)) (L 3)) (L 4)) = ∑ z ∈ Fintype.piFinset s,
      ψ (((((κ (z 0)).mul (κ (z 1))).mul (κ (z 2))).mul (κ (z 3))).mul (κ (z 4))) * ∏ i, g i (z i) := by
  simp only [tot_join, h, pi_succ, Fintype.piFinset_of_isEmpty, univ_unique, sum_singleton, sum_mul, Fin.prod_univ_five]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  simp only [mul_assoc]
  congr 1
  change _ = g 0 a * (g 1 b * (g 2 c * (g 3 d * g 4 e)))
  ring

end JointTest.Share.Rest
