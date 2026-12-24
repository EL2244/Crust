import LowerBounds.Joint.Statement.ShortPieces
import LowerBounds.Joint.Proof.Order

/-! # Long shifts

The squared length of the difference of two shifts is a quadratic form in independent coefficients. Its variance is found one
coefficient at a time, and Cantelli's inequality bounds the chance that it falls short. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open Var
variable {J : Type} [Fintype J] [DecidableEq J] {A : J → Type} [∀ j, Fintype (A j)] {P : Inputs A} {val : ∀ j, A j → ℝ}
  {ρ : J → ℝ}

theorem moment_step (hm : ∀ j, ∑ x, P.p j x * val j x = 0 ∧ ∑ x, P.p j x * val j x ^ 2 = ρ j ^ 2 ∧
      ∑ x, P.p j x * val j x ^ 3 = 0 ∧ ∑ x, P.p j x * val j x ^ 4 ≤ 3 * ρ j ^ 4) (m : J) (c₀ c₁ : (∀ j, A j) → ℝ) (t : ℝ)
    (h₀ : ∀ ω x, c₀ (update ω m x) = c₀ ω) (h₁ : ∀ ω x, c₁ (update ω m x) = c₁ ω) :
    P.mean (fun ω => c₀ ω + c₁ ω * val m (ω m) + t * (val m (ω m) ^ 2 - ρ m ^ 2)) = P.mean c₀ ∧
    P.mean (fun ω => (c₀ ω + c₁ ω * val m (ω m) + t * (val m (ω m) ^ 2 - ρ m ^ 2)) ^ 2) ≤
      P.mean (fun ω => c₀ ω ^ 2) + ρ m ^ 2 * P.mean (fun ω => c₁ ω ^ 2) + 2 * (t * ρ m ^ 2) ^ 2 := by
  obtain ⟨m1, m2, m3, m4⟩ := hm m
  have poly : ∀ a b c d e : ℝ, ∑ x, P.p m x * (a + b * val m x + c * val m x ^ 2 + d * val m x ^ 3 + e * val m x ^ 4) =
      a + c * ρ m ^ 2 + e * ∑ x, P.p m x * val m x ^ 4 := fun a b c d e => by
    simp only [mul_add, sum_add_distrib, mul_left_comm _ b, mul_left_comm _ c, mul_left_comm _ d, mul_left_comm _ e,
      ← mul_sum, ← sum_mul, m1, m2, m3, P.sum_one]; ring
  have e : ∀ f, P.mean f = ∑ ω, P.wt ω * ∑ x, P.p m x * f (update ω m x) := fun f => mean_avg P.isDist m f
  constructor
  · rw [e]
    refine sum_congr rfl fun ω _ => congrArg _ ?_
    simp only [h₀, h₁, update_self]
    exact (sum_congr rfl fun x _ => by ring).trans ((poly (c₀ ω - t * ρ m ^ 2) (c₁ ω) t 0 0).trans (by ring))
  · rw [e, show 2 * (t * ρ m ^ 2) ^ 2 = ∑ ω, P.wt ω * (2 * (t * ρ m ^ 2) ^ 2) by rw [← sum_mul, P.wt_sum, one_mul]]
    simp only [Inputs.mean, mul_sum _ _ (ρ m ^ 2), ← sum_add_distrib, h₀, h₁, update_self]
    refine sum_le_sum fun ω _ => ?_
    rw [mul_left_comm, ← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (P.wt_nonneg ω)
    rw [(sum_congr rfl fun x _ => by ring).trans (poly ((c₀ ω - t * ρ m ^ 2) ^ 2) (2 * (c₀ ω - t * ρ m ^ 2) * c₁ ω)
      (c₁ ω ^ 2 + 2 * (c₀ ω - t * ρ m ^ 2) * t) (2 * c₁ ω * t) (t ^ 2))]
    nlinarith [mul_le_mul_of_nonneg_left m4 (sq_nonneg t)]

theorem mean_const (P : Inputs A) (c : ℝ) : P.mean (fun _ => c) = c := by rw [Inputs.mean, ← sum_mul, P.wt_sum, one_mul]

theorem claimLongShift : ClaimLongShift := by
  intro J _ _ A _ P val ρ D B a b l hb hm hb2 hl long
  classical
  let u : Fin D → ℝ := fun k => ∑ j, B k j * a j
  let M : J → J → ℝ := fun i j => ∑ k, B k i * B k j
  let g : J → ℝ := fun j => ∑ k, B k j * u k
  have ind : ∀ {S : Finset J} {m : J}, m ∉ S → ∀ (c : J → ℝ) (ω : ∀ j, A j) x,
      ∑ j ∈ S, c j * val j (update ω m x j) = ∑ j ∈ S, c j * val j (ω j) := fun hm c ω x =>
    sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hm)]
  have lin : ∀ (c : J → ℝ) (c₀ : ℝ) (S : Finset J),
      P.mean (fun ω => (c₀ + ∑ j ∈ S, c j * val j (ω j)) ^ 2) ≤ c₀ ^ 2 + ∑ j ∈ S, (c j * ρ j) ^ 2 := fun c c₀ S => by
    induction S using Finset.induction_on with
    | empty => simp [mean_const]
    | insert m S hS ih =>
      have := (moment_step hm m (fun ω => c₀ + ∑ j ∈ S, c j * val j (ω j)) (fun _ => c m) 0
        (fun ω x => by simp only [ind hS]) fun _ _ => rfl).2
      rw [mean_const] at this
      simp only [sum_insert hS]
      refine le_trans (le_of_eq (congrArg _ (funext fun ω => by ring))) (this.trans (by nlinarith))
  let W : Finset J → (∀ j, A j) → ℝ := fun S ω =>
    ∑ k, (u k - ∑ j ∈ S, B k j * val j (ω j)) ^ 2 - ∑ k, u k ^ 2 - ∑ j ∈ S, M j j * ρ j ^ 2
  have quad : ∀ S, P.mean (W S) = 0 ∧ P.mean (fun ω => W S ω ^ 2) ≤
      2 * ∑ i ∈ S, ∑ j ∈ S, (M i j * ρ i * ρ j) ^ 2 + 4 * ∑ j ∈ S, (g j * ρ j) ^ 2 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp [W, mean_const]
    | insert m S hS ih =>
      have e : W (insert m S) = fun ω => W S ω + (-2 * g m + ∑ j ∈ S, 2 * M m j * val j (ω j)) * val m (ω m) +
          M m m * (val m (ω m) ^ 2 - ρ m ^ 2) := funext fun ω => by
        have e1 : ∑ j ∈ S, 2 * M m j * val j (ω j) = 2 * ∑ k, B k m * ∑ j ∈ S, B k j * val j (ω j) := by
          simp only [M, mul_sum, sum_mul]; rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        have e2 : ∑ k, (u k - (B k m * val m (ω m) + ∑ j ∈ S, B k j * val j (ω j))) ^ 2 =
            ∑ k, (u k - ∑ j ∈ S, B k j * val j (ω j)) ^ 2 + (-2 * g m + 2 * ∑ k, B k m * ∑ j ∈ S, B k j * val j (ω j)) *
              val m (ω m) + M m m * val m (ω m) ^ 2 := by
          simp only [M, g, mul_sum univ, ← sum_add_distrib, sum_mul univ]
          exact sum_congr rfl fun k _ => by ring
        simp only [W, sum_insert hS, e1, e2]; ring
      have st := moment_step hm m (W S) (fun ω => -2 * g m + ∑ j ∈ S, 2 * M m j * val j (ω j)) (M m m)
        (fun ω x => by simp only [W, ind hS]) fun ω x => by simp only [ind hS]
      rw [e]
      refine ⟨st.1.trans ih.1, st.2.trans ?_⟩
      have := mul_le_mul_of_nonneg_left (lin (fun j => 2 * M m j) (-2 * g m) S) (sq_nonneg (ρ m))
      have s1 : ∑ i ∈ S, (M i m * ρ i * ρ m) ^ 2 = ∑ j ∈ S, (M m j * ρ m * ρ j) ^ 2 :=
        sum_congr rfl fun j _ => by simp only [M, mul_comm (B _ j)]; ring
      have s2 : ρ m ^ 2 * ∑ j ∈ S, (2 * M m j * ρ j) ^ 2 = 4 * ∑ j ∈ S, (M m j * ρ m * ρ j) ^ 2 := by
        simp only [mul_sum]; exact sum_congr rfl fun j _ => by ring
      simp only [sum_insert hS, sum_add_distrib, s1]
      nlinarith [ih.2]
  obtain ⟨w0, w2⟩ := quad univ
  obtain ⟨t, ht⟩ : ∃ t, t = b ^ 2 / 2 + ∑ k, u k ^ 2 := ⟨_, rfl⟩
  have u0 : 0 ≤ ∑ k, u k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have t0 : 0 < t := by rw [ht]; positivity
  have v1 : ∑ i, ∑ j, (M i j * ρ i * ρ j) ^ 2 ≤ l * b ^ 2 := by
    rw [hb2, sum_comm (f := fun k j => (B k j * ρ j) ^ 2), mul_sum]
    refine sum_le_sum fun i _ => le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (hl fun k => B k i * ρ i)
    simp only [M, sum_mul]; exact congrArg (· ^ 2) (sum_congr rfl fun k _ => by ring)
  have v2 : ∑ j, (g j * ρ j) ^ 2 ≤ l * ∑ k, u k ^ 2 := le_trans (le_of_eq (sum_congr rfl fun j _ => by
    simp only [g, sum_mul]; exact congrArg (· ^ 2) (sum_congr rfl fun k _ => by ring))) (hl u)
  have var : P.mean (fun ω => W univ ω ^ 2) ≤ 4 * l * t := by rw [ht]; linarith
  have l0 : 0 ≤ l := by
    have : 0 ≤ P.mean fun ω => W univ ω ^ 2 := sum_nonneg fun ω _ => mul_nonneg (P.wt_nonneg ω) (sq_nonneg _)
    nlinarith
  have eW : ∀ ω, ∑ k, (∑ j, B k j * (a j - val j (ω j))) ^ 2 = W univ ω + t + b ^ 2 / 2 := fun ω => by
    have : ∑ j, M j j * ρ j ^ 2 = b ^ 2 := by
      rw [hb2, sum_comm]; exact sum_congr rfl fun j _ => by simp only [M, sum_mul]; exact sum_congr rfl fun k _ => by ring
    simp only [W, this, ht, u, mul_sub, sum_sub_distrib]; ring
  have d0 : 0 < 4 * l + t := by positivity
  have can : 1 - 4 * l / (4 * l + t) ≤ long := by
    have := sum_le_sum (s := univ) fun ω _ => show P.wt ω * (1 - (4 * l - W univ ω) ^ 2 / (4 * l + t) ^ 2) ≤
        if b ^ 2 / 2 ≤ ∑ k, (∑ j, B k j * (a j - val j (ω j))) ^ 2 then P.wt ω else 0 by
      split_ifs with c
      · exact mul_le_of_le_one_right (P.wt_nonneg ω) (sub_le_self _ (by positivity))
      · rw [eW] at c
        refine mul_nonpos_of_nonneg_of_nonpos (P.wt_nonneg ω) (sub_nonpos.2 ((one_le_div (by positivity)).2 ?_))
        exact pow_le_pow_left₀ d0.le (by linarith [not_le.1 c]) 2
    refine le_trans ?_ (this.trans (le_of_eq (by simp only [long, pr])))
    have e : ∑ ω, P.wt ω * (1 - (4 * l - W univ ω) ^ 2 / (4 * l + t) ^ 2) =
        1 - (16 * l ^ 2 - 8 * l * P.mean (W univ) + P.mean fun ω => W univ ω ^ 2) / (4 * l + t) ^ 2 := by
      rw [← mean_const P (16 * l ^ 2), ← P.wt_sum]
      simp only [Inputs.mean, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_div, P.wt_sum]
      rw [← P.wt_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun ω _ => by rw [P.wt_sum]; ring
    rw [e, w0, sub_le_sub_iff_left, div_le_div_iff₀ (by positivity) d0]
    nlinarith [mul_le_mul_of_nonneg_right var d0.le]
  have main : 1 / (1 + 8 * l / b ^ 2) ≤ long := by
    refine le_trans ?_ can
    rw [show 1 - 4 * l / (4 * l + t) = t / (4 * l + t) by field_simp; ring,
      show 1 / (1 + 8 * l / b ^ 2) = b ^ 2 / (b ^ 2 + 8 * l) by field_simp, div_le_div_iff₀ (by positivity) d0]
    nlinarith [mul_nonneg l0 u0]
  refine ⟨main, fun h => le_trans ?_ main⟩
  have : 8 * l / b ^ 2 ≤ 8 * 49 / 1280 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [le_div_iff₀ (by positivity)]; linarith

theorem claimSchur : ClaimSchur := by
  intro J _ D N s hr hc s0 y
  have one : ∀ j, (∑ k, N k j * y k) ^ 2 ≤ s * ∑ k, |N k j| * y k ^ 2 := fun j =>
    (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f := fun k => |N k j|) (g := fun k => |N k j| * y k ^ 2)
      (fun _ _ => abs_nonneg _) (fun _ _ => by positivity) fun k _ => le_of_eq (by
        rw [← mul_assoc, ← sq, sq_abs, mul_pow])).trans
      (mul_le_mul_of_nonneg_right (hc j) (sum_nonneg fun _ _ => by positivity))
  refine (sum_le_sum fun j _ => one j).trans ?_
  rw [← mul_sum, sum_comm, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ s0
  rw [mul_sum]
  exact sum_le_sum fun k _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hr k) (sq_nonneg _)

end LowerBounds.Joint
