import Common.Tools.Mean
/-! # Forms of degree up to 4 with no repeated index: their second moment, and the square of a quadratic form in signs -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Forms
open Finset Function Common
variable {ι : Type} [DecidableEq ι]

/-! ## Symmetric arrays that vanish on repeated indices -/
def Sym2 (F : ι → ι → ℝ) : Prop := (∀ k l, F k l = F l k) ∧ ∀ k, F k k = 0
def Sym3 (F : ι → ι → ι → ℝ) : Prop := (∀ k, Sym2 (F k)) ∧ (∀ k l m, F k l m = F l k m) ∧ ∀ k m, F k k m = 0
def Sym4 (F : ι → ι → ι → ι → ℝ) : Prop := (∀ k, Sym3 (F k)) ∧ (∀ k l m n, F k l m n = F l k m n) ∧ ∀ k m n, F k k m n = 0
section
variable {S : Finset ι} {i : ι} (hi : i ∉ S)
include hi
theorem insert2 {F : ι → ι → ℝ} (h : Sym2 F) :
    ∑ k ∈ insert i S, ∑ l ∈ insert i S, F k l = ∑ k ∈ S, ∑ l ∈ S, F k l + 2 * ∑ l ∈ S, F i l := by
  simp only [sum_insert hi, sum_add_distrib, h.2, h.1 _ i]; ring
theorem insert3 {F : ι → ι → ι → ℝ} (h : Sym3 F) : ∑ k ∈ insert i S, ∑ l ∈ insert i S, ∑ m ∈ insert i S, F k l m =
    ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, F k l m + 3 * ∑ l ∈ S, ∑ m ∈ S, F i l m := by
  rw [sum_insert hi, insert2 hi (h.1 i), sum_congr rfl fun k _ => insert2 hi (h.1 k)]
  simp only [sum_add_distrib, h.2.2, h.2.1 _ i, ← mul_sum, sum_const_zero]; ring
theorem insert4 {F : ι → ι → ι → ι → ℝ} (h : Sym4 F) :
    ∑ k ∈ insert i S, ∑ l ∈ insert i S, ∑ m ∈ insert i S, ∑ n ∈ insert i S, F k l m n =
      ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, F k l m n + 4 * ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, F i l m n := by
  rw [sum_insert hi, insert3 hi (h.1 i), sum_congr rfl fun k _ => insert3 hi (h.1 k)]
  simp only [sum_add_distrib, h.2.2, h.2.1 _ i, ← mul_sum, sum_const_zero]; ring
end
theorem Sym2.times {F : ι → ι → ℝ} (h : Sym2 F) (x : ι → ℝ) : Sym2 fun k l => F k l * (x k * x l) :=
  ⟨fun k l => by beta_reduce; rw [h.1 k l]; ring, fun k => by beta_reduce; rw [h.2, zero_mul]⟩
theorem Sym2.scale {F : ι → ι → ℝ} (h : Sym2 F) (y : ℝ) : Sym2 fun k l => F k l * y :=
  ⟨fun k l => by beta_reduce; rw [h.1 k l], fun k => by beta_reduce; rw [h.2, zero_mul]⟩
theorem Sym3.times {F : ι → ι → ι → ℝ} (h : Sym3 F) (x : ι → ℝ) (y : ℝ := 1) : Sym3 fun k l m => F k l m * (y * (x k * (x l * x m))) :=
  ⟨fun k => ⟨fun l m => by beta_reduce; rw [(h.1 k).1 l m]; ring, fun l => by beta_reduce; rw [(h.1 k).2, zero_mul]⟩,
    fun k l m => by beta_reduce; rw [h.2.1 k l m]; ring, fun k m => by beta_reduce; rw [h.2.2, zero_mul]⟩
theorem Sym4.times {F : ι → ι → ι → ι → ℝ} (h : Sym4 F) (x : ι → ℝ) :
    Sym4 fun k l m n => F k l m n * (x k * (x l * (x m * x n))) :=
  ⟨fun k => (h.1 k).times x (x k), fun k l m n => by beta_reduce; rw [h.2.1 k l m n]; ring, fun k m n => by beta_reduce; rw [h.2.2, zero_mul]⟩
theorem Sym2.sq {F : ι → ι → ℝ} (h : Sym2 F) : Sym2 fun k l => F k l ^ 2 :=
  ⟨fun k l => by beta_reduce; rw [h.1 k l], fun k => by beta_reduce; rw [h.2]; ring⟩
theorem Sym3.sq {F : ι → ι → ι → ℝ} (h : Sym3 F) : Sym3 fun k l m => F k l m ^ 2 :=
  ⟨fun k => (h.1 k).sq, fun k l m => by beta_reduce; rw [h.2.1 k l m], fun k m => by beta_reduce; rw [h.2.2]; ring⟩
theorem Sym4.sq {F : ι → ι → ι → ι → ℝ} (h : Sym4 F) : Sym4 fun k l m n => F k l m n ^ 2 :=
  ⟨fun k => (h.1 k).sq, fun k l m n => by beta_reduce; rw [h.2.1 k l m n], fun k m n => by beta_reduce; rw [h.2.2]; ring⟩
theorem Sym2.add {F G : ι → ι → ℝ} (h : Sym2 F) (h' : Sym2 G) (y : ℝ) : Sym2 fun k l => F k l + y * G k l :=
  ⟨fun k l => by beta_reduce; rw [h.1 k l, h'.1 k l], fun k => by beta_reduce; rw [h.2, h'.2]; ring⟩
theorem Sym3.add {F G : ι → ι → ι → ℝ} (h : Sym3 F) (h' : Sym3 G) (y : ℝ) : Sym3 fun k l m => F k l m + y * G k l m :=
  ⟨fun k => (h.1 k).add (h'.1 k) y, fun k l m => by beta_reduce; rw [h.2.1 k l m, h'.2.1 k l m], fun k m => by beta_reduce; rw [h.2.2, h'.2.2]; ring⟩
theorem sym2_zero : Sym2 fun _ _ : ι => (0 : ℝ) := ⟨fun _ _ => rfl, fun _ => rfl⟩
theorem sym3_zero : Sym3 fun _ _ _ : ι => (0 : ℝ) := ⟨fun _ => sym2_zero, fun _ _ _ => rfl, fun _ _ => rfl⟩
theorem sym4_zero : Sym4 fun _ _ _ _ : ι => (0 : ℝ) := ⟨fun _ => sym3_zero, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## The second moment -/
def form (S : Finset ι) (c : ℝ) (a : ι → ℝ) (B : ι → ι → ℝ) (C : ι → ι → ι → ℝ) (D : ι → ι → ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  c + ∑ k ∈ S, a k * x k + ∑ k ∈ S, ∑ l ∈ S, B k l * (x k * x l) + ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, C k l m * (1 * (x k * (x l * x m))) +
    ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, D k l m n * (x k * (x l * (x m * x n)))
def moment (s : ℝ) (S : Finset ι) (c : ℝ) (a : ι → ℝ) (B : ι → ι → ℝ) (C : ι → ι → ι → ℝ) (D : ι → ι → ι → ι → ℝ) : ℝ :=
  c ^ 2 + s * ∑ k ∈ S, a k ^ 2 + 2 * s ^ 2 * ∑ k ∈ S, ∑ l ∈ S, B k l ^ 2 + 6 * s ^ 3 * ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, C k l m ^ 2 +
    24 * s ^ 4 * ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, D k l m n ^ 2
theorem form_congr {S : Finset ι} {c a B C D} {x y : ι → ℝ} (h : ∀ k ∈ S, x k = y k) : form S c a B C D x = form S c a B C D y := by
  unfold form
  congr 1; congr 1; congr 1; congr 1
  · exact sum_congr rfl fun k hk => by rw [h k hk]
  · exact sum_congr rfl fun k hk => sum_congr rfl fun l hl => by rw [h k hk, h l hl]
  · exact sum_congr rfl fun k hk => sum_congr rfl fun l hl => sum_congr rfl fun m hm => by rw [h k hk, h l hl, h m hm]
  · exact sum_congr rfl fun k hk => sum_congr rfl fun l hl => sum_congr rfl fun m hm => sum_congr rfl fun n hn => by
      rw [h k hk, h l hl, h m hm, h n hn]
section
variable {S : Finset ι} {i : ι} (hi : i ∉ S) {c : ℝ} {a : ι → ℝ} {B C D} (hB : Sym2 B) (hC : Sym3 C) (hD : Sym4 D)
include hi hB hC hD
theorem form_insert (x : ι → ℝ) : form (insert i S) c a B C D x = form S (c + x i * a i) (fun k => a k + 2 * x i * B i k)
    (fun k l => B k l + 3 * x i * C i k l) (fun k l m => C k l m + 4 * x i * D i k l m) D x := by
  unfold form
  rw [sum_insert hi, insert2 hi (hB.times x), insert3 hi (hC.times x), insert4 hi (hD.times x)]
  simp only [add_mul, sum_add_distrib, mul_sum]
  have e1 : ∑ l ∈ S, 2 * (B i l * (x i * x l)) = ∑ l ∈ S, 2 * x i * B i l * x l := sum_congr rfl fun _ _ => by ring
  have e2 : ∑ l ∈ S, ∑ m ∈ S, 3 * (C i l m * (1 * (x i * (x l * x m)))) = ∑ l ∈ S, ∑ m ∈ S, 3 * x i * C i l m * (x l * x m) :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have e3 : ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, 4 * (D i l m n * (x i * (x l * (x m * x n)))) =
      ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, 4 * x i * D i l m n * (1 * (x l * (x m * x n))) :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e1, e2, e3]; ring
theorem moment_insert (s : ℝ) : ∃ u v : ℝ, moment s (insert i S) c a B C D = moment s S c a B C D + v * s ∧ ∀ z,
    moment s S (c + z * a i) (fun k => a k + 2 * z * B i k) (fun k l => B k l + 3 * z * C i k l)
      (fun k l m => C k l m + 4 * z * D i k l m) D = moment s S c a B C D + u * z + v * z ^ 2 := by
  refine ⟨2 * c * a i + 4 * s * ∑ k ∈ S, a k * B i k + 12 * s ^ 2 * ∑ k ∈ S, ∑ l ∈ S, B k l * C i k l +
      48 * s ^ 3 * ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, C k l m * D i k l m,
    a i ^ 2 + 4 * s * ∑ k ∈ S, B i k ^ 2 + 18 * s ^ 2 * ∑ k ∈ S, ∑ l ∈ S, C i k l ^ 2 +
      96 * s ^ 3 * ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, D i k l m ^ 2, ?_, fun z => ?_⟩
  · unfold moment
    rw [sum_insert hi, insert2 hi hB.sq, insert3 hi hC.sq, insert4 hi hD.sq]; ring
  · unfold moment
    have e (t p q : ℝ) : (p + t * z * q) ^ 2 = p ^ 2 + 2 * t * z * (p * q) + t ^ 2 * z ^ 2 * q ^ 2 := by ring
    simp only [e, sum_add_distrib, ← mul_sum]; ring
end
theorem moment_nonneg {s : ℝ} (s0 : 0 ≤ s) (S : Finset ι) (c a B C D) : 0 ≤ moment s S c a B C D := by
  unfold moment; positivity
/-- For independent values with mean 0 and second moment s. -/
theorem mean_form {Ω : Type} {p : PMF Ω} {q : PMF ℤ} {X : Ω → ι → ℤ} {set : ι → ℤ → Ω → Ω} {φ : ℤ → ℝ} {s : ℝ} (s0 : 0 ≤ s)
    (put : ∀ i z ω, X (set i z ω) = update (X ω) i z) (redraw : ∀ i g, mean p g = mean q fun z => mean p fun ω => g (set i z ω))
    (one : ∀ t u v : ℝ, (∀ y, 0 ≤ t + u * y + v * y ^ 2) → mean q (fun z => .ofReal (t + u * φ z + v * φ z ^ 2)) = .ofReal (t + v * s))
    (S : Finset ι) (c : ℝ) (a : ι → ℝ) {B C D} (hB : Sym2 B) (hC : Sym3 C) (hD : Sym4 D) :
    mean p (fun ω => .ofReal (form S c a B C D (fun k => φ (X ω k)) ^ 2)) = .ofReal (moment s S c a B C D) := by
  induction S using Finset.induction_on generalizing c a B C with
  | empty => simp [form, moment]
  | insert i S hi ih =>
    obtain ⟨u, v, whole, each⟩ := moment_insert (c := c) (a := a) hi hB hC hD s
    have step (z : ℤ) (ω : Ω) : form (insert i S) c a B C D (fun k => φ (X (set i z ω) k)) =
        form S (c + φ z * a i) (fun k => a k + 2 * φ z * B i k) (fun k l => B k l + 3 * φ z * C i k l)
          (fun k l m => C k l m + 4 * φ z * D i k l m) D fun k => φ (X ω k) := by
      rw [form_insert hi hB hC hD, put, update_self]
      exact form_congr fun k hk => by rw [update_of_ne (ne_of_mem_of_not_mem hk hi)]
    rw [redraw i]
    simp only [step, fun z => ih (c + φ z * a i) (fun k => a k + 2 * φ z * B i k) (hB.add (hC.1 i) (3 * φ z)) (hC.add (hD.1 i) (4 * φ z)), each]
    rw [one _ _ _ fun y => (moment_nonneg s0 ..).trans_eq (each y), whole]

/-! ## A sum of squares of quadratic forms in signs -/
omit [DecidableEq ι] in
theorem four_cases {p q r s : Prop} [Decidable p] [Decidable q] [Decidable r] [Decidable s] (n1 : p → q → False) (n2 : p → r → False)
    (n3 : q → s → False) (n4 : r → s → False) (g : ℝ) : g = (if ¬ p ∧ ¬ q ∧ ¬ r ∧ ¬ s then g else 0) +
    ((if p then g else 0) + (if q then g else 0) + (if r then g else 0) + (if s then g else 0)) -
    ((if p then if s then g else 0 else 0) + if q then if r then g else 0 else 0) := by
  by_cases p <;> by_cases q <;> by_cases r <;> by_cases s <;> simp_all
variable [Fintype ι] {κ : Type} [Fintype κ] (O : κ → ι → ι → ℝ) (d : κ → ℝ)
def gram (a b c e : ι) : ℝ := ∑ k, O k a b * O k c e
def Apart (a b c e : ι) : Prop := a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e
instance (a b c e : ι) : Decidable (Apart a b c e) := by unfold Apart; infer_instance
def second (b c : ι) : ℝ := if b = c then 0 else 4 * ∑ a, gram O a b a c + 2 * ∑ k, d k * O k b c
def fourth (a b c e : ι) : ℝ := if Apart a b c e then (gram O a b c e + gram O a c b e + gram O a e b c) / 3 else 0
variable {O} (h : ∀ k, Sym2 (O k))
theorem gram_comm (a b c e : ι) : gram O a b c e = gram O c e a b := sum_congr rfl fun _ _ => mul_comm ..
include h
theorem gram_left (a b c e : ι) : gram O a b c e = gram O b a c e := sum_congr rfl fun k _ => by rw [(h k).1 a b]
theorem gram_right (a b c e : ι) : gram O a b c e = gram O a b e c := sum_congr rfl fun k _ => by rw [(h k).1 c e]
theorem gram_same (a c e : ι) : gram O a a c e = 0 := sum_eq_zero fun k _ => by rw [(h k).2, zero_mul]
theorem gram_same' (a b c : ι) : gram O a b c c = 0 := sum_eq_zero fun k _ => by rw [(h k).2, mul_zero]
theorem sym_second : Sym2 (second O d) := by
  refine ⟨fun b c => ?_, fun b => if_pos rfl⟩
  simp only [second, eq_comm (a := b), gram_comm _ b _ c, (h _).1 b c]
theorem sym_fourth : Sym4 (fourth O) := by
  refine ⟨fun a => ⟨fun b => ⟨fun c e => ?_, fun c => if_neg fun u => u.2.2.2.2.2 rfl⟩, fun b c e => ?_,
    fun b e => if_neg fun u => u.2.2.2.1 rfl⟩, fun a b c e => ?_, fun a c e => if_neg fun u => u.1 rfl⟩
  · refine if_congr (by unfold Apart; tauto) ?_ rfl
    rw [gram_right h a b c e]; ring
  · refine if_congr (by unfold Apart; tauto) ?_ rfl
    rw [gram_right h a e b c]; ring
  · refine if_congr (by unfold Apart; tauto) ?_ rfl
    rw [gram_left h a b, gram_comm b c a e, gram_comm b e a c]; ring
theorem gram_cases (a b c e : ι) (y : ℝ) : gram O a b c e * y = (if Apart a b c e then gram O a b c e * y else 0) +
    ((if c = a then gram O a b c e * y else 0) + (if c = b then gram O a b c e * y else 0) + (if e = a then gram O a b c e * y else 0) +
      (if e = b then gram O a b c e * y else 0)) -
    ((if c = a then if e = b then gram O a b c e * y else 0 else 0) + if c = b then if e = a then gram O a b c e * y else 0 else 0) := by
  by_cases ab : a = b
  · simp [ab, gram_same h]
  by_cases ce : c = e
  · simp [ce, gram_same' h]
  have i : Apart a b c e ↔ ¬ c = a ∧ ¬ c = b ∧ ¬ e = a ∧ ¬ e = b :=
    ⟨fun u => ⟨u.2.1.symm, u.2.2.2.1.symm, u.2.2.1.symm, u.2.2.2.2.1.symm⟩,
      fun u => ⟨ab, Ne.symm u.1, Ne.symm u.2.2.1, Ne.symm u.2.1, Ne.symm u.2.2.2, ce⟩⟩
  have n1 : c = a → c = b → False := fun u v => ab (u.symm.trans v)
  have n2 : c = a → e = a → False := fun u v => ce (u.trans v.symm)
  have n3 : c = b → e = b → False := fun u v => ce (u.trans v.symm)
  have n4 : e = a → e = b → False := fun u v => ab (u.symm.trans v)
  simp only [i]
  exact four_cases n1 n2 n3 n4 _
theorem squares {x : ι → ℝ} (hx : ∀ a, x a * x a = 1) : ∑ k, (d k + ∑ a, ∑ b, O k a b * (x a * x b)) ^ 2 =
    form univ (∑ k, d k ^ 2 + 2 * ∑ a, ∑ b, gram O a b a b) 0 (second O d) (fun _ _ _ => 0) (fourth O) x := by
  set G := fun a b c e => gram O a b c e * (x a * (x b * (x c * x e))) with hG
  have all : ∑ k, (∑ a, ∑ b, O k a b * (x a * x b)) ^ 2 = ∑ a, ∑ b, ∑ c, ∑ e, G a b c e := by
    have one (k) : (∑ a, ∑ b, O k a b * (x a * x b)) ^ 2 =
        ∑ a, ∑ b, ∑ c, ∑ e, O k a b * O k c e * (x a * (x b * (x c * x e))) := by
      rw [sq, sum_mul]; refine sum_congr rfl fun a _ => ?_
      rw [sum_mul]; refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun c _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
    simp only [one]
    rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun e _ => by simp only [hG, gram, sum_mul]
  set U := ∑ b, ∑ c, (∑ a, gram O a b a c) * (x b * x c) with hU
  set K := ∑ a, ∑ b, gram O a b a b with hK
  have pull (a b e) : x a * (x b * (x a * x e)) = x b * x e := by linear_combination x b * x e * hx a
  have u1 : ∑ a, ∑ b, ∑ e, G a b a e = U := by
    simp only [hU, hG, sum_mul, pull]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  have swap1 (a b c e) : G a b c e = G b a c e := by simp only [hG]; rw [gram_left h a b]; ring
  have swap2 (a b c e) : G a b c e = G a b e c := by simp only [hG]; rw [gram_right h a b c e]; ring
  have u2 : ∑ a, ∑ b, ∑ e, G a b b e = U := by rw [← u1, sum_comm]; simp only [swap1 _ _ _ _]
  have k1 : ∑ a, ∑ b, G a b a b = K := by simp only [hG, pull, hx, mul_one, hK]
  have split : ∑ a, ∑ b, ∑ c, ∑ e, G a b c e = ∑ a, ∑ b, ∑ c, ∑ e, (if Apart a b c e then G a b c e else 0) + 4 * U - 2 * K := by
    rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun e _ => gram_cases h a b c e _]
    simp only [sum_sub_distrib, sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true]
    have u3 : ∑ a, ∑ b, ∑ c, G a b c a = U := by rw [← u1]; simp only [swap2 _ _ _ _]
    have u4 : ∑ a, ∑ b, ∑ c, G a b c b = U := by rw [← u2]; simp only [swap2 _ _ _ _]
    have k2 : ∑ a, ∑ b, G a b b a = K := by rw [← k1]; simp only [swap2 _ _ _ _]
    simp only [hG] at u1 u2 u3 u4 k1 k2
    rw [u1, u2, u3, u4, k1, k2]; ring
  have four : ∑ a, ∑ b, ∑ c, ∑ e, fourth O a b c e * (x a * (x b * (x c * x e))) =
      ∑ a, ∑ b, ∑ c, ∑ e, if Apart a b c e then G a b c e else 0 := by
    set H := fun a b c e => if Apart a b c e then G a b c e else 0 with hH
    have e (a b c e) : fourth O a b c e * (x a * (x b * (x c * x e))) = (H a b c e + H a c b e + H a e b c) / 3 := by
      have i1 : Apart a c b e ↔ Apart a b c e := by unfold Apart; tauto
      have i2 : Apart a e b c ↔ Apart a b c e := by unfold Apart; tauto
      simp only [fourth, hH, hG, i1, i2]
      split_ifs <;> ring
    have r1 : ∑ a, ∑ b, ∑ c, ∑ e, H a c b e = ∑ a, ∑ b, ∑ c, ∑ e, H a b c e := sum_congr rfl fun _ _ => sum_comm
    have r2 : ∑ a, ∑ b, ∑ c, ∑ e, H a e b c = ∑ a, ∑ b, ∑ c, ∑ e, H a b c e := sum_congr rfl fun _ _ => by
      rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
    simp only [e, ← sum_div, sum_add_distrib, r1, r2]; ring
  have two : ∑ b, ∑ c, second O d b c * (x b * x c) = 4 * U - 4 * K + 2 * ∑ k, d k * ∑ a, ∑ b, O k a b * (x a * x b) := by
    have e (b c) : second O d b c * (x b * x c) = 4 * ((∑ a, gram O a b a c) * (x b * x c)) -
        (if c = b then 4 * ∑ a, gram O a b a c else 0) + 2 * ∑ k, d k * (O k b c * (x b * x c)) := by
      unfold second
      by_cases bc : b = c
      · subst bc; simp [(h _).2, hx]
      · rw [if_neg bc, if_neg (Ne.symm bc), add_mul, mul_assoc 2, sum_mul]
        simp only [mul_assoc, sub_zero]
    simp only [e, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum]
    rw [hU, hK, sum_comm (f := fun a b => gram O a b a b)]
    congr 2
    simp only [mul_sum]
    rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
  unfold form
  simp only [add_sq, sum_add_distrib, all, split, four, two, Pi.zero_apply, zero_mul, sum_const_zero, mul_assoc, ← mul_sum]
  ring
end Graupel.Adaptive.Keygen.Back.Forms
