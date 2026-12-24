import Refine.SeedEngine.Proof.Ring.Glue
import Refine.SeedEngine.Proof.Lam
import Refine.SeedEngine.Proof.K.Pack
/-! # The table of roots in the check ring modulo 2^32

Products of polynomials are computed as products of numbers, with 80 bits for each coefficient. -/
namespace Refine.SeedEngineFirm.Slots.Table
open Aeneas Aeneas.Std seed_engine Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Proof.Rings Refine.SeedEngine.Polys
open Nat (ofDigits)

def add : List ℕ → List ℕ → List ℕ
  | [], v => v
  | u, [] => u
  | a :: u, b :: v => (a + b) :: add u v
def mul (p q : List ℕ) : List ℕ := p.foldr (fun a r => add (q.map (a * ·)) (0 :: r)) []
/-- f x, with x evaluated first. -/
def first (x : ℕ) (f : ℕ → List ℕ) : List ℕ := Nat.rec (f 0) (fun n _ => f n.succ) x
theorem first_eq (x : ℕ) (f : ℕ → List ℕ) : first x f = f x := by cases x <;> rfl
/-- The first n digits of N. -/
def unpack (n : ℕ) : ℕ → List ℕ := Nat.rec (fun _ => []) (fun _ ih N => first N fun N => N % 2 ^ 80 :: ih (N / 2 ^ 80)) n
/-- x^256 is replaced by the lower terms. -/
def lower (l : List ℕ) : List ℕ := add (l.take 256) (mul [2 ^ 32 - 1, 0, 2 ^ 32 - 1, 0, 0, 2 ^ 32 - 1, 0, 0, 0, 0, 2 ^ 32 - 1] (l.drop 256))
def cut (l : List ℕ) : List ℕ := l.map (· % 2 ^ 32)
def times (p q : List ℕ) : List ℕ := unpack 256 (ofDigits (2 ^ 80) (cut (lower (lower (unpack 512 (ofDigits (2 ^ 80) p * ofDigits (2 ^ 80) q))))))
def Fine (l : List ℕ) : Prop := l.length ≤ 256 ∧ ∀ a ∈ l, a < 2 ^ 32

variable {R : Type} [CommRing R] {x : R}
theorem value_add {S : Type} [CommSemiring S] (x : S) : ∀ u v, ofDigits x (add u v) = ofDigits x u + ofDigits x v
  | [], v => by simp [add, ofDigits]
  | _ :: _, [] => by simp [add, ofDigits]
  | a :: u, b :: v => by simp only [add, Nat.ofDigits, value_add x u v]; push_cast; ring
theorem value_scale {S : Type} [CommSemiring S] (x : S) (a : ℕ) (q : List ℕ) : ofDigits x (q.map (a * ·)) = a * ofDigits x q := by
  induction q with
  | nil => simp [ofDigits]
  | cons b q ih => simp only [List.map_cons, Nat.ofDigits, ih]; push_cast; ring
theorem value_mul {S : Type} [CommSemiring S] (x : S) (p q : List ℕ) : ofDigits x (mul p q) = ofDigits x p * ofDigits x q := by
  induction p with
  | nil => simp [mul, ofDigits]
  | cons a p ih =>
    rw [mul, List.foldr_cons, value_add, value_scale, ← mul]
    simp only [Nat.ofDigits, ih]; push_cast; ring
theorem add_bound {U V : ℕ} : ∀ u v, (∀ a ∈ u, a ≤ U) → (∀ a ∈ v, a ≤ V) → ∀ a ∈ add u v, a ≤ U + V
  | [], v, _, h => fun a m => (h a m).trans (Nat.le_add_left ..)
  | _ :: _, [], h, _ => fun a m => (h a m).trans (Nat.le_add_right ..)
  | a :: u, b :: v, h, h' => by
    simp only [add, List.forall_mem_cons] at *
    exact ⟨Nat.add_le_add h.1 h'.1, add_bound u v h.2 h'.2⟩
theorem add_length : ∀ u v, (add u v).length = max u.length v.length
  | [], v => by simp [add]
  | _ :: _, [] => by simp [add]
  | a :: u, b :: v => by simp [add, add_length u v]
theorem mul_length (p q : List ℕ) : (mul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [mul]
  | cons a p ih => rw [mul, List.foldr_cons, ← mul, add_length, List.length_cons, List.length_cons, List.length_map]; omega
theorem mul_bound {A : ℕ} {p q : List ℕ} (hp : ∀ a ∈ p, a ≤ A) (hq : ∀ a ∈ q, a ≤ A) : ∀ a ∈ mul p q, a ≤ p.length * (A * A) := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    have h := ih fun b m => hp b (List.mem_cons_of_mem _ m)
    rw [mul, List.foldr_cons, ← mul, List.length_cons, Nat.succ_mul, add_comm _ (A * A)]
    refine add_bound _ _ (fun b m => ?_) (List.forall_mem_cons.2 ⟨Nat.zero_le _, h⟩)
    obtain ⟨c, m', rfl⟩ := List.mem_map.1 m
    exact Nat.mul_le_mul (hp a List.mem_cons_self) (hq c m')
/-- The digits of a number are those from which it was made, and then zeros. -/
theorem unpack_eq (n : ℕ) : ∀ l : List ℕ, l.length ≤ n → (∀ a ∈ l, a < 2 ^ 80) →
    unpack n (ofDigits (2 ^ 80) l) = l ++ List.replicate (n - l.length) 0 := by
  induction n with
  | zero => intro l h _; rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)]; rfl
  | succ n ih =>
    intro l h hl
    show (first _ fun N => N % 2 ^ 80 :: unpack n (N / 2 ^ 80)) = _
    rw [first_eq]
    cases l with
    | nil => have := ih [] (by simp) (by simp); simp only [ofDigits, Nat.zero_div] at this ⊢; rw [this]; simp [List.replicate_succ]
    | cons a l =>
      have ha := hl a List.mem_cons_self
      rw [Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt ha, zero_add,
        ih l (by simpa using h) fun b m => hl b (List.mem_cons_of_mem _ m)]
      simp
theorem value_append (u v : List ℕ) : ofDigits x (u ++ v) = ofDigits x u + x ^ u.length * ofDigits x v := by
  induction u with
  | nil => simp [ofDigits]
  | cons a u ih => simp only [List.cons_append, ofDigits, ih, List.length_cons]; ring
theorem value_zeros {l : List ℕ} (h : ∀ a ∈ l, a = 0) : ofDigits x l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.forall_mem_cons] at h; simp [ofDigits, h.1, ih h.2]
theorem value_unpack {n : ℕ} {l : List ℕ} (h : l.length ≤ n) (h' : ∀ a ∈ l, a < 2 ^ 80) : ofDigits x (unpack n (ofDigits (2 ^ 80) l)) = ofDigits x l := by
  rw [unpack_eq n l h h', value_append, value_zeros (l := List.replicate _ 0) (by simp), mul_zero, add_zero]
variable (root : modulusK x = 0) (two : (2 : R) ^ 32 = 0)
include two
theorem value_cut (l : List ℕ) : ofDigits x (cut l) = ofDigits x l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [cut, List.map_cons, ofDigits] at ih ⊢; rw [ih, cast_mod_pow two]
include root
theorem value_lower (l : List ℕ) : ofDigits x (lower l) = ofDigits x l := by
  have e : ((2 ^ 32 - 1 : ℕ) : R) = -1 := by rw [Nat.cast_sub (by norm_num), Nat.cast_pow, Nat.cast_two, two]; simp
  rw [lower, value_add, value_mul]
  conv_rhs => rw [← List.take_append_drop 256 l, value_append]
  by_cases c : 256 ≤ l.length
  · simp only [ofDigits, e, List.length_take, min_eq_left c, Nat.cast_zero]
    rw [modulusK] at root
    linear_combination (-ofDigits x (l.drop 256)) * root
  · rw [List.drop_of_length_le (by omega)]; simp [ofDigits]
omit root two in
theorem lower_length (l : List ℕ) : (lower l).length ≤ max 256 (11 + (l.length - 256)) := by
  have := mul_length [2 ^ 32 - 1, 0, 2 ^ 32 - 1, 0, 0, 2 ^ 32 - 1, 0, 0, 0, 0, 2 ^ 32 - 1] (l.drop 256)
  rw [lower, add_length, List.length_take]
  simp only [List.length_cons, List.length_nil, List.length_drop] at this
  omega
theorem times_spec {p q : List ℕ} {a b : R} (hp : Fine p ∧ ofDigits x p = a) (hq : Fine q ∧ ofDigits x q = b) :
    Fine (times p q) ∧ ofDigits x (times p q) = a * b := by
  obtain ⟨⟨p1, p2⟩, rfl⟩ := hp
  obtain ⟨⟨q1, q2⟩, rfl⟩ := hq
  have l := mul_length p q
  have b : ∀ a ∈ mul p q, a < 2 ^ 80 := fun a m =>
    (mul_bound (fun a m => (p2 a m).le) (fun a m => (q2 a m).le) a m).trans_lt ((Nat.mul_le_mul_right _ p1).trans_lt (by norm_num))
  rw [times, ← value_mul]
  generalize e : unpack 512 _ = u
  have lu : u.length = 512 := by rw [← e, unpack_eq _ _ (by omega) b]; simp; omega
  have l1 := lower_length u
  have l2 := lower_length (lower u)
  have l3 : (cut (lower (lower u))).length ≤ 256 := by rw [cut, List.length_map]; omega
  have b3 : ∀ a ∈ cut (lower (lower u)), a < 2 ^ 32 := fun a m => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 m
    exact Nat.mod_lt _ (by norm_num)
  have b4 : ∀ a ∈ cut (lower (lower u)), a < 2 ^ 80 := fun a m => (b3 a m).trans (by norm_num)
  refine ⟨?_, by rw [value_unpack l3 b4, value_cut two, value_lower root two, value_lower root two, ← e, value_unpack (by omega) b, value_mul]⟩
  rw [unpack_eq _ _ l3 b4]
  exact ⟨by simp at l3 ⊢; omega, fun a m => (List.mem_append.1 m).elim (b3 a) fun m => by rw [List.eq_of_mem_replicate m]; norm_num⟩
omit root two

/-- The modulus of E at y, with y^2 and y^4 formed once. -/
def atRoot (m : ℕ) (y : List ℕ) : List ℕ :=
  let two := times y y
  let four := times two two
  cut (add (if m = 2 then two else if m = 4 then four else add (times four four) (add four (times two y))) (add y [1]))
/-- Row i of the table. -/
def row (i : ℕ) : List ℕ := (lam.roots.ROOTS.val[i]!).val.map (·.val)
theorem table : ∀ i < 3, (∀ a ∈ atRoot (2 ^ (i + 1)) (row i), a = 0) ∧ ofDigits 2 ((row i).map (· % 2)) = zetaBits (2 ^ (i + 1)) := by
  decide +kernel

theorem value_sm {W : Type} (val : W → ℕ) (l : List W) : sm x l.length (rd (num R val) l) = ofDigits x (l.map val) := by
  induction l with
  | nil => simp [sm, ofDigits]
  | cons a l ih =>
    rw [List.length_cons, add_comm, sm_split, List.map_cons, ofDigits, ← ih]
    simp [sm, rd, num, add_comm 1]
theorem value_two (l : List ℕ) : ofDigits gen l = digits gen (ofDigits 2 (l.map (· % 2))) := by
  induction l with
  | nil => simp [ofDigits]
  | cons a l ih =>
    have e := digits_add gen (k := 1) (a := a % 2) (by omega) (ofDigits 2 (l.map (· % 2)))
    rw [pow_one, pow_one] at e
    rw [List.map_cons, Nat.ofDigits_cons, e, ofDigits, ih, ← cast_mod_pow (R := K) (n := 1) (by simpa using CharTwo.two_eq_zero) a, pow_one]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
theorem root_eq {i : ℕ} (h : i < 3) : inL 32 (·.val) (lam.roots.ROOTS.val[i]!) = zetaL (2 ^ (i + 1)) 32 := by
  have hm : Degree (2 ^ (i + 1)) := by unfold Degree; interval_cases i <;> simp
  have e (R : Type) [CommRing R] (x : R) : ev (num R (·.val)) x (lam.roots.ROOTS.val[i]!) = ofDigits x (row i) := by
    rw [row, ← value_sm, len_array]; rfl
  have y : Fine (row i) ∧ ofDigits (genL 32) (row i) = ofDigits (genL 32) (row i) := ⟨⟨by simp [row], fun a m => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 m
    exact c.hBounds⟩, rfl⟩
  have two : (2 : Lam 32) ^ 32 = 0 := two_pow_L le_rfl
  have y2 := times_spec (root_L 32) two y y
  have y4 := times_spec (root_L 32) two y2 y2
  refine eq_zetaL hm (by norm_num) ?_ ?_
  · have := value_zeros (x := genL 32) (table i h).1
    rw [inL, e, modulusE_eq hm, ← this, atRoot, value_cut two]
    interval_cases i <;> norm_num only [reduceIte, if_true, if_false, value_add, y2.2, y4.2, (times_spec (root_L 32) two y4 y4).2,
      (times_spec (root_L 32) two y2 y).2] <;> simp only [ofDigits] <;> ring
  · rw [red_inL, e, value_two, (table i h).2, zeta_root_eq hm]

end Refine.SeedEngineFirm.Slots.Table
