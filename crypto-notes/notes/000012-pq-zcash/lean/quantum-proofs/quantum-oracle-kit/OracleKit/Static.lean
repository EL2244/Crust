import OracleKit.Hiding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.GroupTheory.Perm.Sign
/-! K5. Each list of keys is overwritten with probability λ, independently, and the inequality for the derivative of a bounded polynomial is used at the endpoint λ = 0. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
open Polynomial
section deg
variable {I : Type} [Fintype I]
/-- All bits in A are set. -/
def Up (A : Finset I) (b : I → Bool) : Prop := ∀ i ∈ A, b i
/-- Only bit i is set. -/
def only (i j : I) : Bool := decide (j = i)
/-- A polynomial of degree at most N in the bits b i. -/
inductive Deg (N : ℕ) : ((I → Bool) → ℂ) → Prop
  | mono (a : ℂ) (A : Finset I) (h : #A ≤ N) : Deg N fun b => if Up A b then a else 0
  | add {f g} : Deg N f → Deg N g → Deg N fun b => f b + g b

namespace Deg
variable {N N' : ℕ} {f g : (I → Bool) → ℂ}
theorem const (a : ℂ) : Deg N fun _ : I → Bool => a := by simpa [Up] using mono a ∅ (Nat.zero_le N)
theorem le (h : Deg N f) (k : N ≤ N') : Deg N' f := by
  induction h with
  | mono a A h => exact mono a A (h.trans k)
  | add _ _ a b => exact add a b
theorem mul (h : Deg N f) (k : Deg N' g) : Deg (N + N') fun b => f b * g b := by
  induction h with
  | add _ _ a b => simpa only [add_mul] using add a b
  | mono a A h =>
    induction k with
    | add _ _ a b => simpa only [mul_add] using add a b
    | mono a' A' h' =>
      convert mono (a * a') (A ∪ A') ((card_union_le _ _).trans (add_le_add h h')) using 2 with b
      have : Up (A ∪ A') b ↔ Up A b ∧ Up A' b := by simp [Up, or_imp, forall_and]
      by_cases k : Up A b <;> by_cases k' : Up A' b <;> simp [k, k', this]
theorem conj (h : Deg N f) : Deg N fun b => (starRingEnd ℂ) (f b) := by
  induction h with
  | mono a A h => simpa only [apply_ite (starRingEnd ℂ), map_zero] using mono (starRingEnd ℂ a) A h
  | add _ _ a b => simpa only [map_add] using add a b
theorem sum {ι : Type} (s : Finset ι) {f : ι → (I → Bool) → ℂ} (h : ∀ i, Deg N (f i)) : Deg N fun b => ∑ i ∈ s, f i b := by
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s k ih => simpa only [sum_insert k] using add (h a) ih
theorem prod {ι : Type} (s : Finset ι) {f : ι → (I → Bool) → ℂ} {N : ι → ℕ} (h : ∀ i, Deg (N i) (f i)) :
    Deg (∑ i ∈ s, N i) fun b => ∏ i ∈ s, f i b := by
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | insert a s k ih => simpa only [sum_insert k, prod_insert k] using mul (h a) ih
theorem ite (p : Prop) {d : Decidable p} (h : Deg N f) : Deg N fun b => if p then f b else 0 := by
  split_ifs; exacts [h, const 0]
theorem bit (i : I) (φ : Bool → ℂ) : Deg 1 fun b : I → Bool => φ (b i) := by
  convert add (N := 1) (const (φ false)) (mono (φ true - φ false) {i} (by simp)) using 2 with b
  cases k : b i <;> simp [k, Up]

/-- The weight of b when each bit is set with probability t. -/
def bern (t : ℝ) (b : I → Bool) : ℝ := ∏ i, if b i then t else 1 - t
theorem bern_sum (t : ℝ) (A : Finset I) : ∑ b : I → Bool, bern t b * (if Up A b then 1 else 0) = t ^ #A := by
  have : ∀ b : I → Bool, bern t b * (if Up A b then 1 else 0)
      = ∏ i, if b i then t else if i ∈ A then 0 else 1 - t := fun b => by
    split_ifs with k
    · rw [mul_one]; exact prod_congr rfl fun i _ => by by_cases m : i ∈ A <;> simp [m, k i]
    · obtain ⟨i, m, k⟩ : ∃ i ∈ A, ¬ b i := by simpa [Up] using k
      rw [mul_zero, prod_eq_zero (mem_univ i) (by simp [m, k])]
  simp only [this]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i (y : Bool) => if y then t else if i ∈ A then 0 else 1 - t,
    ← prod_const, ← prod_ite_mem_eq A]
  exact prod_congr rfl fun i _ => by by_cases m : i ∈ A <;> simp [m]
theorem poly (h : Deg N f) : ∃ q : ℝ[X], q.natDegree ≤ N ∧ (∀ t, q.eval t = ∑ b, bern t b * (f b).re) ∧
    q.derivative.eval 0 = ∑ i, ((f (only i)).re - (f fun _ => false).re) := by
  induction h with
  | add _ _ a b =>
    obtain ⟨p, p1, p2, p3⟩ := a
    obtain ⟨q, q1, q2, q3⟩ := b
    refine ⟨p + q, (natDegree_add_le _ _).trans (max_le p1 q1), fun t => by simp [p2, q2, mul_add, sum_add_distrib], ?_⟩
    rw [derivative_add, eval_add, p3, q3, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [Complex.add_re]; ring
  | mono a A h =>
    refine ⟨C a.re * X ^ #A, (natDegree_C_mul_X_pow_le _ _).trans h, fun t => ?_, ?_⟩
    · rw [eval_mul, eval_C, eval_pow, eval_X, ← bern_sum, mul_sum]
      exact sum_congr rfl fun b _ => by by_cases k : Up A b <;> simp [k, mul_comm]
    rcases A.eq_empty_or_nonempty with rfl | ⟨i, m⟩
    · simp [Up]
    have z : ¬ Up A fun _ => false := fun k => by simpa using k i m
    have s : ∀ j, Up A (only j) ↔ A = {j} := fun j =>
      ⟨fun k => eq_singleton_iff_nonempty_unique_mem.2 ⟨⟨i, m⟩, fun x hx => by
        simpa [only] using k x hx⟩, fun k => by simp [k, Up, only]⟩
    simp only [s, if_neg z, Complex.zero_re, sub_zero]
    by_cases o : #A = 1
    · obtain ⟨j, rfl⟩ := card_eq_one.1 o
      simp [apply_ite Complex.re]
    · rw [sum_eq_zero fun j _ => by rw [if_neg fun k => o (by simp [k]), Complex.zero_re]]
      have := card_pos.2 ⟨i, m⟩
      simp [derivative_X_pow, show #A - 1 ≠ 0 by omega]
/-- A function of degree N with values in [0, 1] changes by at most N²/|I| on average when one bit is set. -/
theorem slope {f : (I → Bool) → ℝ} (h : Deg N fun b => f b) (f0 : ∀ b, 0 ≤ f b) (f1 : ∀ b, f b ≤ 1) :
    |∑ i, (f (only i) - f fun _ => false)| ≤ N ^ 2 := by
  obtain ⟨q, q1, q2, q3⟩ := h.poly
  simp only [Complex.ofReal_re] at q2 q3
  have b : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval t ∧ q.eval t ≤ 1 := fun t ⟨t0, t1⟩ => by
    have n : ∀ b : I → Bool, 0 ≤ bern t b := fun b => prod_nonneg fun i _ => by split_ifs <;> linarith
    have o := bern_sum (I := I) t ∅
    simp only [Up, notMem_empty, false_imp_iff, implies_true, if_true, card_empty, pow_zero] at o
    exact q2 t ▸ ⟨sum_nonneg fun b _ => mul_nonneg (n b) (f0 b),
      o ▸ sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (f1 b) (n b)⟩
  have key : ∀ s : ℝ, |s| = 1 → s * -q.derivative.eval 0 ≤ N ^ 2 := fun s hs => by
    have := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (n := N) (k := 1) (x := 1) le_rfl
      (P := C s * (C 2 * q.comp (C (-1 / 2) * X + C (1 / 2)) - 1)) ?_ fun x hx => ?_
    · simp only [Function.iterate_one, Chebyshev.derivative_T_eval_one] at this
      simp [derivative_comp] at this
      norm_num at this
      linarith
    · refine degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le
        ((natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)) (by simp))))
      exact (Nat.mul_le_mul q1 natDegree_linear_le).trans_eq (mul_one _)
    · have := b (-1 / 2 * x + 1 / 2) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one, abs_mul, hs, one_mul]
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  rw [← q3]
  exact abs_le.2 ⟨by linarith [key 1 (by simp)], by linarith [key (-1) (by simp)]⟩
end Deg
end deg

variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

section run
variable {I : Type} [Fintype I] {O : (I → Bool) → X → Y} (hO : ∀ x (φ : Y → ℂ), Deg 1 fun b => φ (O b x)) (H' : X → Y)
include hO
/-- If the amplitude of each basis state with counter N has degree at most N, the same holds after one step. -/
theorem deg_next {c : Cfg X Y M C n T} (h : ∀ w, Deg w.1 fun b => c.ψ (O b) H' w) (o : Op X Y M C n T) (e : o.Out) (w) :
    Deg w.1 fun b => (c.next o e).ψ (O b) H' w := by
  cases o with
  | act V _ => exact Deg.sum univ fun u => by simpa using (Deg.const (N := 0) (V w.1 w.2 u)).mul (h (w.1, u))
  | round inp =>
    cases e
    · exact (h w).ite _
    simp only [Cfg.next, Op.kraus, query]
    split_ifs with a
    swap; · exact Deg.const 0
    have := Deg.sum univ fun η : Fin n → Y => (Deg.prod univ (N := fun j => if inp w.2.1 j ≠ none then 1 else 0)
      (f := fun j b => if η j = w.2.2 j - (inp w.2.1 j).elim 0 (merge c.rel H' (O b)) then 1 else 0) fun j => by
        cases k : inp w.2.1 j with
        | none => simpa using Deg.const _
        | some x =>
          by_cases r : x ∈ c.rel
          · simpa [merge, r] using Deg.const _
          · simpa [merge, r] using hO x fun y => if η j = w.2.2 j - y then 1 else 0).mul
      (h (⟨w.1 - wid (inp w.2.1), by omega⟩, w.2.1, η))
    rw [← card_filter] at this
    convert this.le (N' := w.1) (Nat.add_sub_of_le a).le using 2 with b
    simp [prod_boole, ← funext_iff]
  | read => exact (h w).ite _
  | coin E μ => simpa [Cfg.next, Op.kraus] using (Deg.const (N := 0) (√(μ.p e) : ℂ)).mul (h w)
  | call a => simp only [Cfg.next, Op.kraus]; split_ifs; exacts [h w, Deg.const 0]
  | _ => exact h w
theorem deg_pr (E : C → St Y M n T → Prop) (P : Prog X Y M C n T) : ∀ c, (∀ w, Deg w.1 fun b => c.ψ (O b) H' w) →
    Deg (2 * T) fun b => (P.sum (fun _ _ => 0) (fun c => wt (E c.lab) (c.ψ (O b) H')) c : ℝ) := by
  induction P with
  | stop =>
    intro c h
    have := Deg.sum univ fun w => (((h w).mul (h w).conj).le (N' := 2 * T) (by omega)).ite (E c.lab w) (d := propDecidable _)
    simpa only [Prog.sum, wt, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.mul_conj',
      Complex.ofReal_pow] using this
  | step o k ih =>
    intro c h
    simpa only [Prog.sum, zero_add, Complex.ofReal_sum] using Deg.sum univ fun e => ih e _ (deg_next hO H' h o e)
end run

variable [Inhabited M] [Inhabited C]
theorem pr_mem (P : Prog X Y M C n T) (H H' : X → Y) (E) : 0 ≤ P.pr H H' E ∧ P.pr H H' E ≤ 1 :=
  ⟨Prog.sum_nonneg (fun _ _ => le_rfl) (fun _ => wt_nonneg _ _) _ _, (pr_mono P H H' fun _ _ _ => trivial).trans_eq (P.pr_true H H')⟩

theorem k5 {K Ms : Type} [Fintype K] [Nonempty K] [Fintype Ms] {U : ℕ} (row : K × Ms ↪ X)
    (P : (Fin U → Ms → Y) → Prog X Y M C n T) (G : (Fin U → Ms → Y) → X → Y)
    (E : (Fin U → Ms → Y) → C → St Y M n T → Prop) (big : 0 < Fintype.card K / U) :
    |(𝔼 k, 𝔼 H, (P (rows row k H)).pr H (G (rows row k H)) (E (rows row k H))) - 𝔼 f, 𝔼 H, (P f).pr H (G f) (E f)|
      ≤ 4 * T ^ 2 / (Fintype.card K / U : ℕ) + U ^ 2 / (2 * Fintype.card K) := by
  set m := Fintype.card K / U with hm
  set g : (Fin U → K) → ℝ := fun k => 𝔼 H, (P (rows row k H)).pr H (G (rows row k H)) (E (rows row k H))
  set idl := 𝔼 f, 𝔼 H, (P f).pr H (G f) (E f)
  have g01 : ∀ k, 0 ≤ g k ∧ g k ≤ 1 := fun k =>
    ⟨expect_nonneg fun _ _ => (pr_mem _ _ _ _).1, expect_le univ_nonempty fun _ _ => (pr_mem _ _ _ _).2⟩
  have lists : ∀ κ : Fin m × Fin U → K, Function.Injective κ → |∑ i, (g (fun u => κ (i, u)) - idl)| ≤ 4 * T ^ 2 := fun κ hκ => by
    let J : Fin m × Fin U × Ms → X := fun q => row (κ (q.1, q.2.1), q.2.2)
    have hJ : Function.Injective J := fun q q' e => by
      have := Prod.ext_iff.1 (row.injective e)
      have k := Prod.ext_iff.1 (hκ this.1)
      exact Prod.ext k.1 (Prod.ext k.2 this.2)
    let O : (Fin U → Ms → Y) → (X → Y) → (Fin m → Bool) → X → Y := fun f H b =>
      Function.extend J (fun q => if b q.1 then f q.2.1 q.2.2 else H (J q)) H
    have hO : ∀ f H x (φ : Y → ℂ), Deg 1 fun b => φ (O f H b x) := fun f H x φ => by
      by_cases k : ∃ q, J q = x
      · obtain ⟨q, rfl⟩ := k
        simpa only [O, hJ.extend_apply] using Deg.bit q.1 fun t => φ (if t then f q.2.1 q.2.2 else H (J q))
      · simpa only [O, Function.extend_apply' _ _ _ k] using Deg.const _
    have O0 : ∀ f H, O f H (fun _ => false) = H := fun f H => funext fun x => by
      by_cases k : ∃ q, J q = x
      · obtain ⟨q, rfl⟩ := k; simp [O, hJ.extend_apply]
      · exact Function.extend_apply' _ _ _ k
    have sl := fun f H => (deg_pr (hO f H) (G f) (E f) (P f) .start fun w => Deg.const _).slope
      (fun b => (pr_mem (P f) _ _ _).1) fun b => (pr_mem (P f) _ _ _).2
    have one : ∀ i, g (fun u => κ (i, u)) = 𝔼 f, 𝔼 H, (P f).pr (O f H (only i)) (G f) (E f) := fun i => by
      let e : (Fin U → Ms → Y) × (X → Y) ≃ (Fin U → Ms → Y) × (X → Y) := Function.Involutive.toPerm
        (fun q => (rows row (fun u => κ (i, u)) q.2, O q.1 q.2 (only i))) fun q => by
          have a : ∀ f H u m, O f H (only i) (J (i, u, m)) = f u m := fun f H u m => by simp [O, hJ.extend_apply, only]
          refine Prod.ext (funext₂ fun u m => a _ _ u m) (funext fun x => ?_)
          by_cases k : ∃ q, J q = x
          · obtain ⟨⟨i', u, m⟩, rfl⟩ := k
            by_cases k : i' = i
            · subst k; exact a _ _ u m
            · simp [O, hJ.extend_apply, k, only]
          · simp [O, Function.extend_apply' _ _ _ k]
      rw [← expect_product', univ_product_univ, ← Fintype.expect_equiv e
        (fun q => (P (rows row (fun u => κ (i, u)) q.2)).pr q.2 (G (rows row (fun u => κ (i, u)) q.2))
          (E (rows row (fun u => κ (i, u)) q.2))) _ fun q => by
            have := congrArg Prod.snd (e.symm_apply_apply q)
            exact congrArg (fun H => Prog.pr _ H _ _) this.symm, ← univ_product_univ, expect_product]
      simp [g]
    simp only [one, idl, ← expect_sub_distrib, ← expect_sum_comm]
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun f _ => (abs_expect_le _ _).trans
      (expect_le univ_nonempty fun H _ => ?_))
    have := sl f H
    rw [O0] at this
    exact this.trans_eq (by push_cast; ring)
  obtain ⟨κ⟩ : Nonempty (Fin m × Fin U ↪ K) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.div_mul_le_self _ _)
  have same : ∀ k k' : Fin U → K, Function.Injective k → Function.Injective k' →
      𝔼 σ : Equiv.Perm K, g (σ ∘ k) = 𝔼 σ : Equiv.Perm K, g (σ ∘ k') := fun k k' a a' => by
    obtain ⟨τ, e⟩ := Equiv.Perm.exists_extending_pair _ _ a' a
    exact Fintype.expect_equiv (Equiv.mulRight τ) _ _ fun σ => congrArg g (funext fun u => by simp [e])
  have ki : ∀ i, Function.Injective fun u => κ (i, u) := fun i u u' e => (Prod.ext_iff.1 (κ.injective e)).2
  set A := 𝔼 σ : Equiv.Perm K, g (σ ∘ fun u => κ (⟨0, big⟩, u))
  have m0 : (0 : ℝ) < m := by exact_mod_cast big
  have a1 : |A - idl| ≤ 4 * T ^ 2 / m := by
    have : m * (A - idl) = 𝔼 σ : Equiv.Perm K, ∑ i, (g (σ ∘ fun u => κ (i, u)) - idl) := by
      simp only [expect_sum_comm, expect_sub_distrib, fun i => same _ _ (ki i) (ki ⟨0, big⟩), Fintype.expect_const]
      simp [A, mul_sub]
    rw [le_div_iff₀' m0, ← abs_of_pos m0, ← abs_mul, this]
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun σ _ => lists (σ ∘ κ) (σ.injective.comp κ.injective))
  have a2 : |𝔼 k, g k - A| ≤ U ^ 2 / (2 * Fintype.card K) := by
    have : 𝔼 k, g k = 𝔼 k, 𝔼 σ : Equiv.Perm K, g (σ ∘ k) := by
      rw [expect_comm (f := fun k (σ : Equiv.Perm K) => g (σ ∘ k)), ← Fintype.expect_const (ι := Equiv.Perm K) (𝔼 k, g k)]
      exact expect_congr rfl fun σ _ => (Fintype.expect_equiv ((Equiv.refl _).arrowCongr σ) _ _ fun _ => rfl).symm
    rw [this, ← Fintype.expect_const (ι := Fin U → K) A, ← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (le_trans (expect_le_expect fun k _ => ?_) (keys_collide K U))
    split_ifs with i
    · simp [same _ _ i (ki ⟨0, big⟩), A]
    have b : ∀ k : Fin U → K, 0 ≤ 𝔼 σ : Equiv.Perm K, g (σ ∘ k) ∧ 𝔼 σ : Equiv.Perm K, g (σ ∘ k) ≤ 1 := fun k =>
      ⟨expect_nonneg fun _ _ => (g01 _).1, expect_le univ_nonempty fun _ _ => (g01 _).2⟩
    have := b k; have := b fun u => κ (⟨0, big⟩, u)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  linarith [abs_sub_le (𝔼 k, g k) A idl]

end OracleKit
