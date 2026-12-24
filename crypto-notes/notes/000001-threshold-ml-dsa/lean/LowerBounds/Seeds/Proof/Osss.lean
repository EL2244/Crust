import LowerBounds.Seeds.Statement.Stock
/-! # The OSSS inequality for decision trees

If a decision tree computes `f` on a product space, two independent inputs give different values with chance at most
the sum, over coordinates, of the chance that the coordinate is read times its influence (O'Donnell, Saks, Schramm
and Servedio, 2005, Theorem 3.1, for the discrete metric). The proof is by induction on the tree. -/

set_option linter.unusedSectionVars false

namespace LowerBounds.Seeds.Stock
open Finset Function
open scoped Classical

universe u v w

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {X : ι → Type v} [∀ i, Fintype (X i)] {Z : Type w}

theorem pw_nonneg {w : ∀ i, X i → ℝ} (h : IsProd w) (ω) : 0 ≤ pw w ω :=
  Finset.prod_nonneg fun i _ => h.nonneg i _

theorem pw_sum {w : ∀ i, X i → ℝ} (h : IsProd w) : ∑ ω, pw w ω = 1 := by
  unfold pw
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  simp [h.sum_one]

theorem pw_update (w : ∀ i, X i → ℝ) (ω) (i : ι) (x : X i) :
    pw w (Function.update ω i x) = w i x * ∏ j ∈ univ.erase i, w j (ω j) := by
  unfold pw
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

theorem pw_eq (w : ∀ i, X i → ℝ) (ω) (i : ι) :
    pw w ω = w i (ω i) * ∏ j ∈ univ.erase i, w j (ω j) := by
  conv_lhs => rw [← Function.update_eq_self i ω]
  exact pw_update w ω i _


/-- Overwrite the input by a partial assignment. -/
def ov (ρ : ∀ i, Option (X i)) (x : ∀ i, X i) : ∀ i, X i := fun i => (ρ i).getD (x i)

/-- δ_i: the probability that coordinate i, not fixed by ρ, is read. -/
noncomputable def delta (w : ∀ i, X i → ℝ) (T : Tree ι X Z) (ρ : ∀ i, Option (X i)) (i : ι) : ℝ :=
  ∑ x, pw w x * ind (i ∈ T.reads (ov ρ x) ∧ ρ i = none)

/-- Inf_i(g) = Pr[g(x) ≠ g(x with coordinate i resampled)]. -/
noncomputable def infl (w : ∀ i, X i → ℝ) (g : (∀ i, X i) → Z) (i : ι) : ℝ :=
  ∑ x, pw w x * ∑ a, w i a * ind (g (update x i a) ≠ g x)

/-- Pr[f(x) ≠ g(y)] for independent x, y. -/
noncomputable def dist2 (w : ∀ i, X i → ℝ) (f g : (∀ i, X i) → Z) : ℝ :=
  ∑ x, pw w x * ∑ y, pw w y * ind (f x ≠ g y)

/-- Pr[f(x) ≠ g(x)]. -/
noncomputable def dist1 (w : ∀ i, X i → ℝ) (f g : (∀ i, X i) → Z) : ℝ :=
  ∑ x, pw w x * ind (f x ≠ g x)

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num

theorem ind_tri (a b c : Z) : ind (a ≠ c) ≤ ind (a ≠ b) + ind (b ≠ c) := by
  unfold ind
  by_cases h1 : a = b
  · subst h1; by_cases h2 : a = c <;> simp [h2]
  · rw [if_pos h1]; split_ifs <;> norm_num

/-- Integrating out coordinate i. -/
theorem sum_update {w : ∀ i, X i → ℝ} (hw : IsProd w) (i : ι) (F : (∀ i, X i) → ℝ) :
    ∑ x, pw w x * F x = ∑ a, w i a * ∑ x, pw w x * F (update x i a) := by
  have hinv : Involutive fun y : (∀ i, X i) × X i => (update y.1 i y.2, y.1 i) := by
    rintro ⟨x, a⟩; simp
  calc ∑ x, pw w x * F x = ∑ y : (∀ i, X i) × X i, pw w y.1 * w i y.2 * F y.1 := by
        simp only [Fintype.sum_prod_type, mul_right_comm _ _ (F _), ← mul_sum, hw.sum_one i, mul_one]
    _ = ∑ y : (∀ i, X i) × X i, pw w (update y.1 i y.2) * w i (y.1 i) * F (update y.1 i y.2) :=
        (Equiv.sum_comp hinv.toPerm fun y : (∀ i, X i) × X i => pw w y.1 * w i y.2 * F y.1).symm
    _ = _ := by
        rw [Fintype.sum_prod_type, sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [pw_update, pw_eq w x i]; ring

theorem ov_update {ρ : ∀ i, Option (X i)} {i : ι} (hρ : ρ i = none) (x : ∀ i, X i) (a : X i) :
    ov (update ρ i (some a)) x = ov ρ (update x i a) := by
  funext j
  by_cases h : j = i
  · subst h; simp [ov, hρ]
  · simp [ov, update_of_ne h]

/-- OSSS, two-function form, with a partial assignment. -/
theorem osss_gen {w : ∀ i, X i → ℝ} (hw : IsProd w) (T : Tree ι X Z) :
    ∀ (ρ : ∀ i, Option (X i)) (g : (∀ i, X i) → Z),
      dist2 w (fun x => T.eval (ov ρ x)) g ≤ dist1 w (fun x => T.eval (ov ρ x)) g +
        ∑ i, delta w T ρ i * infl w g i := by
  induction T with
  | leaf z =>
    intro ρ g
    have : ∀ i, delta w (Tree.leaf z) ρ i = 0 := fun i => by simp [delta, Tree.reads, ind]
    simp only [this, zero_mul, sum_const_zero, add_zero, dist2, dist1, Tree.eval]
    rw [← Finset.sum_mul, pw_sum hw, one_mul]
  | node i k ih =>
    intro ρ g
    rcases hρi : ρ i with _ | a
    · -- coordinate i is free: integrate it out
      have hxi : ∀ x, (ov ρ x) i = x i := fun x => by simp [ov, hρi]
      have hev : ∀ x, (Tree.node i k).eval (ov ρ x) = (k (x i)).eval (ov ρ x) := fun x => by
        simp only [Tree.eval, hxi]
      have hD2 : dist2 w (fun x => (Tree.node i k).eval (ov ρ x)) g =
          ∑ a, w i a * dist2 w (fun x => (k a).eval (ov (update ρ i (some a)) x)) g := by
        unfold dist2
        rw [sum_update hw i]
        refine sum_congr rfl fun a _ => ?_
        congr 1
        refine sum_congr rfl fun x _ => ?_
        simp only [hev, update_self, ov_update hρi]
      have step : ∀ a, dist1 w (fun x => (k a).eval (ov (update ρ i (some a)) x)) g ≤
          ∑ x, pw w x * ind ((k a).eval (ov ρ (update x i a)) ≠ g (update x i a)) +
            ∑ x, pw w x * ind (g (update x i a) ≠ g x) := by
        intro a
        unfold dist1
        rw [← sum_add_distrib]
        refine sum_le_sum fun x _ => ?_
        rw [← mul_add]
        beta_reduce
        rw [ov_update hρi]
        exact mul_le_mul_of_nonneg_left (ind_tri _ _ _) (pw_nonneg hw x)
      have e1 : ∑ a, w i a * ∑ x, pw w x * ind ((k a).eval (ov ρ (update x i a)) ≠ g (update x i a)) =
          dist1 w (fun x => (Tree.node i k).eval (ov ρ x)) g := by
        unfold dist1
        rw [sum_update hw i (fun x => ind ((Tree.node i k).eval (ov ρ x) ≠ g x))]
        refine sum_congr rfl fun a _ => ?_
        congr 1
        refine sum_congr rfl fun x _ => ?_
        simp only [hev, update_self]
      have e2 : ∑ a, w i a * ∑ x, pw w x * ind (g (update x i a) ≠ g x) = infl w g i := by
        unfold infl
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by ring
      have hD1 : ∑ a, w i a * dist1 w (fun x => (k a).eval (ov (update ρ i (some a)) x)) g ≤
          dist1 w (fun x => (Tree.node i k).eval (ov ρ x)) g + infl w g i := by
        calc _ ≤ ∑ a, w i a * (∑ x, pw w x * ind ((k a).eval (ov ρ (update x i a)) ≠ g (update x i a)) +
              ∑ x, pw w x * ind (g (update x i a) ≠ g x)) :=
              sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (step a) (hw.nonneg i a)
          _ = _ := by simp only [mul_add, sum_add_distrib]; rw [e1, e2]
      have hdel : ∀ j, j ≠ i → ∑ a, w i a * delta w (k a) (update ρ i (some a)) j =
          delta w (Tree.node i k) ρ j := by
        intro j hj
        unfold delta
        rw [sum_update hw i (fun x => ind (j ∈ (Tree.node i k).reads (ov ρ x) ∧ ρ j = none))]
        refine sum_congr rfl fun a _ => ?_
        congr 1
        refine sum_congr rfl fun x _ => ?_
        simp only [Tree.reads, hxi, update_self, ov_update hρi, update_of_ne hj, mem_insert, hj, false_or]
      have hdi : delta w (Tree.node i k) ρ i = 1 := by
        unfold delta; simp [Tree.reads, hρi, ind, pw_sum hw]
      have hdi' : ∀ a, delta w (k a) (update ρ i (some a)) i = 0 := by
        intro a; unfold delta; simp [ind]
      have hswap : ∑ a, w i a * ∑ j, delta w (k a) (update ρ i (some a)) j * infl w g j =
          ∑ j, (∑ a, w i a * delta w (k a) (update ρ i (some a)) j) * infl w g j := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring
      have hsplit : ∑ j, (∑ a, w i a * delta w (k a) (update ρ i (some a)) j) * infl w g j + infl w g i =
          ∑ j, delta w (Tree.node i k) ρ j * infl w g j := by
        have h1 : ∑ j ∈ univ.erase i, (∑ a, w i a * delta w (k a) (update ρ i (some a)) j) * infl w g j =
            ∑ j ∈ univ.erase i, delta w (Tree.node i k) ρ j * infl w g j :=
          sum_congr rfl fun j hj => by rw [hdel j (ne_of_mem_erase hj)]
        rw [← add_sum_erase univ (fun j => (∑ a, w i a * delta w (k a) (update ρ i (some a)) j) * infl w g j)
            (mem_univ i),
          ← add_sum_erase univ (fun j => delta w (Tree.node i k) ρ j * infl w g j) (mem_univ i), h1]
        simp only [hdi', mul_zero, sum_const_zero, zero_mul, hdi, one_mul]
        ring
      have hI : ∀ a, w i a * dist2 w (fun x => (k a).eval (ov (update ρ i (some a)) x)) g ≤
          w i a * (dist1 w (fun x => (k a).eval (ov (update ρ i (some a)) x)) g +
            ∑ j, delta w (k a) (update ρ i (some a)) j * infl w g j) :=
        fun a => mul_le_mul_of_nonneg_left (ih a _ g) (hw.nonneg i a)
      have hsum := sum_le_sum fun a (_ : a ∈ univ) => hI a
      simp only [mul_add, sum_add_distrib] at hsum
      rw [hswap] at hsum
      rw [hD2]
      linarith
    · -- coordinate i is fixed to a by ρ
      have hx : ∀ x, (ov ρ x) i = a := fun x => by simp [ov, hρi]
      have he : (fun x => (Tree.node i k).eval (ov ρ x)) = (fun x => (k a).eval (ov ρ x)) := by
        funext x; simp only [Tree.eval, hx]
      have hd : ∀ j, delta w (Tree.node i k) ρ j = delta w (k a) ρ j := by
        intro j; unfold delta; refine sum_congr rfl fun x _ => ?_; congr 1; unfold ind
        simp only [Tree.reads, hx, mem_insert]
        by_cases hj : j = i
        · subst hj; simp [hρi]
        · simp [hj]
      rw [he]; simp only [hd]; exact ih a ρ g

/-- The inequality of O'Donnell, Saks, Schramm and Servedio, for the discrete metric: for f computed by a decision tree T,
Pr[f(x) ≠ f(y)] ≤ Σ_i Pr[T reads i] Inf_i(f). -/
theorem osss {w : ∀ i, X i → ℝ} (hw : IsProd w) (T : Tree ι X Z) :
    dist2 w T.eval T.eval ≤ ∑ i, delta w T (fun _ => none) i * infl w T.eval i := by
  have hov : ∀ x : ∀ i, X i, ov (fun _ => none) x = x := fun x => by funext i; simp [ov]
  have h := osss_gen hw T (fun _ => none) T.eval
  simp only [hov] at h
  have h0 : dist1 w T.eval T.eval = 0 := by simp [dist1, ind]
  rw [h0, zero_add] at h
  exact h

end LowerBounds.Seeds.Stock
