import Mathlib
import CappedPotential
/-! Lemma 12: a random ternary matrix has a short right inverse, except with probability at most (2n+1)^u (3/4)^n. -/
open Finset Real
set_option linter.unusedSectionVars false
namespace Walk

variable {u : ℕ}
def col (c : Fin u → Coin) : Fin u → ℤ := fun j => cb (c j)
def grow (A : Finset (Fin u → ℤ)) (c : Fin u → Coin) := A ∪ A.image (· + col c)
def run : (n : ℕ) → Finset (Fin u → ℤ) → (Fin n → Fin u → Coin) → Finset (Fin u → ℤ)
  | 0, A, _ => A
  | n+1, A, ω => run n (grow A (ω 0)) (Fin.tail ω)
def Good (A : Finset (Fin u → ℤ)) : Prop :=
  ∀ a, ∃ w ∈ A, ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, Pi.single a 1 = (w - x) - (y - z)
def Dif (A : Finset (Fin u → ℤ)) (v : Fin u → ℤ) : Prop := ∃ w ∈ A, ∃ x ∈ A, v = w - x

theorem run_mem (n : ℕ) (A : Finset (Fin u → ℤ)) (ω) (x) (h : x ∈ run n A ω) :
    ∃ a ∈ A, ∃ b : Fin n → ℤ, (∀ i, b i = 0 ∨ b i = 1) ∧ x = a + ∑ i, b i • col (ω i) := by
  induction n generalizing A with
  | zero => exact ⟨x, h, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, b, hb, e⟩ := ih _ _ h
    rcases mem_union.1 ha with ha | ha
    · exact ⟨a, ha, Fin.cons 0 b, fun i => Fin.cases (by simp) (fun i => by simpa using hb i) i, by
        simp [e, Fin.sum_univ_succ, Fin.tail]⟩
    · obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
      exact ⟨a', ha', Fin.cons 1 b, fun i => Fin.cases (by simp) (fun i => by simpa using hb i) i, by
        simp [e, Fin.sum_univ_succ, Fin.tail, add_assoc]⟩

theorem double (A : Finset (Fin u → ℤ)) (c) (h : ¬ Dif A (col c)) : (grow A c).card = 2 * A.card := by
  rw [grow, card_union_of_disjoint, card_image_of_injective _ (add_left_injective _), two_mul]
  rw [disjoint_left]; intro x hx hx'
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
  exact h ⟨_, hx, y, hy, by abel⟩

open Classical in
/-- if some e_a is missing from (A-A)-(A-A), then A-A has mass ≤ 1/2 -/
theorem mass (A : Finset (Fin u → ℤ)) (h : ¬ Good A) :
    av (fun c : Fin u → Coin => if Dif A (col c) then (1:ℝ) else 0) ≤ 1/2 := by
  obtain ⟨k, hk⟩ := not_forall.1 h
  let f : (Fin u → Coin) → (Fin u → Coin) := fun ω => Function.update ω k (!(ω k).1, (ω k).2)
  have inv : Function.Involutive f := by intro ω; ext i <;> by_cases e : i = k <;> simp [f, e]
  have a := av_equiv (Function.Involutive.toPerm f inv) (fun c => if Dif A (col c) then (1:ℝ) else 0)
  have b : av (fun c => (if Dif A (col (f c)) then (1:ℝ) else 0) + if Dif A (col c) then (1:ℝ) else 0) ≤ 1 := by
    refine (av_mono fun ω => ?_).trans (av_const 1).le
    split_ifs with h1 h2 <;> try norm_num
    obtain ⟨w, hw, x, hx, e1⟩ := h1
    obtain ⟨y, hy, z, hz, e2⟩ := h2
    apply hk
    cases hb : (ω k).1
    · refine ⟨w, hw, x, hx, y, hy, z, hz, ?_⟩
      rw [← e1, ← e2]; ext i; by_cases e : i = k <;> simp [col, f, e, cb, hb]
    · refine ⟨y, hy, z, hz, w, hw, x, hx, ?_⟩
      rw [← e1, ← e2]; ext i; by_cases e : i = k <;> simp [col, f, e, cb, hb]
  rw [av_add] at b; erw [a] at b; linarith

open Classical in
noncomputable def pt (A : Finset (Fin u → ℤ)) : ℝ := if Good A then 0 else 1 / A.card
theorem pt_step (A : Finset (Fin u → ℤ)) (hA : A.Nonempty) : av (fun c => pt (grow A c)) ≤ 3/4 * pt A := by
  classical
  have p : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  by_cases g : Good A
  · have : ∀ c, pt (grow A c) = 0 := fun c => by
      have : Good (grow A c) := fun a => by
        obtain ⟨w, hw, x, hx, y, hy, z, hz, e⟩ := g a
        exact ⟨w, mem_union_left _ hw, x, mem_union_left _ hx, y, mem_union_left _ hy, z, mem_union_left _ hz, e⟩
      simp [pt, this]
    simp only [this, av_const]; simp [pt, g]
  · have m := mass A g
    have : av (fun c => pt (grow A c)) ≤ av (fun c : Fin u → Coin => 1 / (2 * A.card) * (1 + if Dif A (col c) then (1:ℝ) else 0)) := by
      refine av_mono fun c => ?_
      have : pt (grow A c) ≤ 1 / (grow A c).card := by unfold pt; split_ifs; exacts [by positivity, le_rfl]
      refine this.trans ?_
      split_ifs with d
      · have : (A.card : ℝ) ≤ (grow A c).card := by exact_mod_cast card_le_card subset_union_left
        rw [show (1:ℝ) / (2 * A.card) * (1 + 1) = 1 / A.card by field_simp; norm_num]; gcongr
      · rw [double A c d]; simp
    rw [av_mul, av_add, av_const] at this
    simp only [pt, g, ite_false] at this ⊢
    refine this.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl m) (by positivity)).trans (le_of_eq (by field_simp; norm_num)))

theorem av_cons' {Ω : Type} [Fintype Ω] {t : ℕ} (f : (Fin (t+1) → Ω) → ℝ) :
    av f = av (fun p : Ω => av (fun ω : Fin t → Ω => f (Fin.cons p ω))) := by
  simp only [av, ← sum_div, div_div]
  rw [← (Fin.consEquiv (fun _ => Ω)).sum_comp f, Fintype.sum_prod_type]
  congr 1
  simp [pow_succ]

theorem pt_run (n : ℕ) (A : Finset (Fin u → ℤ)) (hA : A.Nonempty) :
    av (fun ω => pt (run n A ω)) ≤ (3/4)^n * pt A ∧ ∀ ω, (run n A ω).Nonempty := by
  induction n generalizing A with
  | zero => exact ⟨by simp [run, av_const], fun _ => hA⟩
  | succ n ih =>
    have ne : ∀ c, (grow A c).Nonempty := fun c => hA.mono subset_union_left
    refine ⟨?_, fun ω => (ih _ (ne _)).2 _⟩
    rw [av_cons']; simp only [run, Fin.cons_zero, Fin.tail_cons]
    refine (av_mono fun c => (ih _ (ne c)).1).trans ?_
    rw [av_mul, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (pt_step A hA) (by positivity)

/-- the matrix P ∈ CBD^(u × n), columns ω i -/
def mat {n : ℕ} (ω : Fin n → Fin u → Coin) : Matrix (Fin u) (Fin n) ℤ := fun j i => cb (ω i j)
def HasV {n : ℕ} (P : Matrix (Fin u) (Fin n) ℤ) : Prop := ∃ V : Matrix (Fin n) (Fin u) ℤ, (∀ i j, |V i j| ≤ 2) ∧ P * V = 1

open Classical in
/-- the first bound of Lemma 12 -/
theorem short_right_inverse (n : ℕ) : av (fun ω : Fin n → Fin u → Coin => if HasV (mat ω) then (0:ℝ) else 1) ≤ (2 * n + 1)^u * (3/4)^n := by
  obtain ⟨a, ne⟩ := pt_run n ({0} : Finset (Fin u → ℤ)) (by simp)
  have p1 : pt ({0} : Finset (Fin u → ℤ)) ≤ 1 := by unfold pt; split_ifs <;> simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.trans (mul_le_of_le_one_right (by positivity) p1)) (by positivity))
  rw [← av_mul]; refine av_mono fun ω => ?_
  split_ifs with h
  · unfold pt; positivity
  have m : ∀ x ∈ run n {0} ω, ∃ b : Fin n → ℤ, (∀ i, b i = 0 ∨ b i = 1) ∧ x = ∑ i, b i • col (ω i) := fun x hx => by
    simpa using run_mem n _ ω x hx
  have g : ¬ Good (run n {0} ω) := fun g => h (by
    have : ∀ a, ∃ v : Fin n → ℤ, (∀ i, |v i| ≤ 2) ∧ Pi.single a 1 = ∑ i, v i • col (ω i) := fun a => by
      obtain ⟨w, hw, x, hx, y, hy, z, hz, e⟩ := g a
      obtain ⟨b1, h1, rfl⟩ := m w hw
      obtain ⟨b2, h2, rfl⟩ := m x hx
      obtain ⟨b3, h3, rfl⟩ := m y hy
      obtain ⟨b4, h4, rfl⟩ := m z hz
      refine ⟨fun i => (b1 i - b2 i) - (b3 i - b4 i), fun i => ?_, by simp only [e, sub_smul, sum_sub_distrib]⟩
      have := h1 i; have := h2 i; have := h3 i; have := h4 i
      simp only [abs_le]; omega
    choose v hv e using this
    refine ⟨Matrix.of fun i a => v a i, fun i a => hv a i, ?_⟩
    ext j a
    have := congrFun (e a) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col, Pi.single_apply] at this
    rw [Matrix.one_apply, this, Matrix.mul_apply]
    exact sum_congr rfl fun i _ => mul_comm (cb (ω i j)) (v a i))
  have c : (run n {0} ω).card ≤ (2 * n + 1)^u := by
    have : run n {0} ω ⊆ Fintype.piFinset fun _ => Icc (-(n:ℤ)) n := fun x hx => by
      obtain ⟨b, hb, rfl⟩ := m x hx
      simp only [Fintype.mem_piFinset, mem_Icc, ← abs_le, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col]
      intro j
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℤ)) fun i _ => ?_).trans (by simp))
      rcases hb i with e | e <;> simp [e, cb_abs]
    refine (card_le_card this).trans (le_of_eq ?_)
    simp only [Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
    congr 1; omega
  have p : (0:ℝ) < (run n {0} ω).card := by exact_mod_cast (ne ω).card_pos
  simp only [pt, g, ite_false]
  rw [mul_one_div, le_div_iff₀ p, one_mul]; exact_mod_cast c

open Classical in
/-- the second bound of Lemma 12 -/
theorem short_right_inverse_small (n l : ℕ) (h : 2.5 * u * logb 2 (2 * n + 1) + 2.5 * l ≤ n) :
    av (fun ω : Fin n → Fin u → Coin => if HasV (mat ω) then (0:ℝ) else 1) ≤ (1/2)^l := by
  refine (short_right_inverse n).trans ?_
  have p : (0:ℝ) < 2 * n + 1 := by positivity
  have l2 := Real.log_two_gt_d9
  have k : log (3/4) ≤ -(2/5 * log 2) := by
    have : log ((3/4)^5 * 2^2) ≤ 0 := log_nonpos (by positivity) (by norm_num)
    rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow] at this; push_cast at this; linarith
  have h2 : (1/2:ℝ) = exp (-log 2) := by rw [exp_neg, exp_log (by norm_num), one_div]
  rw [← exp_log p, ← exp_log (show (0:ℝ) < 3/4 by norm_num), h2, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp]
  have e : log (2 * n + 1) = logb 2 (2 * n + 1) * log 2 := by rw [logb]; field_simp
  rw [e]
  have n0 : (0:ℝ) ≤ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left k n0, mul_le_mul_of_nonneg_right h (show 0 ≤ log 2 by linarith)]
end Walk
#print axioms Walk.short_right_inverse
#print axioms Walk.short_right_inverse_small
