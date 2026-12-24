import RerandomisableKeys.SecondMomentRetry
/-! Cores of the extraction theorem: two i.i.d. wins leave the first key shut in the second run with chance at least 1 / (q + 2); equal vectors give the key. -/
namespace EitherOrderSigning.ManyMessageSet
open DecisionTreeGames Classical Finset
/-- (i, O) and (i', O') i.i.d. under any weights w, i outside O, |O| <= q -/
theorem shut_twice {Ω I : Type} [Fintype Ω] [Fintype I] (w : Ω → ℝ) (w0 : ∀ a, 0 ≤ w a) (i : Ω → I) (O : Ω → Finset I) {q : ℕ}
    (h : ∀ a, i a ∉ O a ∧ (O a).card ≤ q) : (∑ a, w a) ^ 2 ≤ (q + 2) * ∑ a, ∑ b, w a * w b * ind (i a ∉ O b) := by
  let p := fun k => ∑ a, w a * ind (i a = k)
  have p0 : ∀ k, 0 ≤ p k := fun k => sum_nonneg fun a _ => mul_nonneg (w0 a) (ind_nonneg _)
  have ps : ∀ S : Finset I, ∑ k ∈ S, p k = ∑ a, w a * ind (i a ∈ S) := fun S => by
    rw [sum_comm]; exact sum_congr rfl fun a _ => by simp [ind]
  have s0 := sum_nonneg fun a (_ : a ∈ univ) => w0 a
  have c : ∑ k, p k ^ 2 ≤ ∑ a, ∑ b, w a * w b * ind (i a ∉ O b) := by
    simp only [p, sq, sum_mul_sum]; rw [sum_comm]
    refine sum_le_sum fun a _ => (sum_comm ..).trans_le (sum_le_sum fun b _ => le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (ind_mono (p := i b = i a) fun e => e ▸ (h b).1) (mul_nonneg (w0 a) (w0 b))))
    simp [ind, eq_comm]
  generalize e : ∑ a, ∑ b, w a * w b * ind (i a ∉ O b) = X at *
  have X0 := (sum_nonneg fun _ _ => sq_nonneg _).trans c
  have d : ∀ b, ∑ a, w a * ind (i a ∈ O b) ≤ √(q * X) := fun b => Real.le_sqrt_of_sq_le (ps _ ▸ sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul (Nat.cast_le.2 (h b).2) ((sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans c) (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)))
  have f : (∑ a, w a) * (∑ a, w a - √(q * X)) ≤ X := by
    rw [sum_mul]; conv_rhs => rw [← e, sum_comm]
    refine sum_le_sum fun b _ => (mul_le_mul_of_nonneg_left (sub_le_sub_left (d b) _) (w0 b)).trans_eq ?_
    rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun a _ => by by_cases m : i a ∈ O b <;> simp [ind, m, mul_comm]
  have g := Real.sq_sqrt (show 0 ≤ q * X by positivity)
  nlinarith [sq_nonneg (∑ a, w a - √(q * X))]
/-- a win gives f(a - z s) = w; two wins at one point give a kernel vector of f, or (z - z') s = a - a', which fixes s -/
theorem two_wins_alg {R X Y} [CommRing R] [IsDomain R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y] [Module.IsTorsionFree R X] (f : X →ₗ[R] Y)
    {s s' a a' : X} {z z' : R} {w} (h : f a - z • f s = w) (h' : f a' - z' • f s' = w) : f (a - z • s - (a' - z' • s')) = 0 ∧
    (a - z • s = a' - z' • s → z ≠ z' → ∀ u, (z - z') • u = a - a' ↔ u = s) ∧ (∀ v, a - z • s = v → z ≠ 0 → ∀ u, z • u = a - v ↔ u = s) := by
  refine ⟨by simp [h, h'], fun e n u => ?_, fun v e n u => ?_⟩
  · rw [show a - a' = (z - z') • s by rw [sub_smul]; exact sub_eq_sub_iff_sub_eq_sub.1 e, smul_right_inj (sub_ne_zero.2 n)]
  · rw [← e, sub_sub_cancel, smul_right_inj n]
/-- honest objects: Rand gives the witness x = s + r - e of rk and L's equation with e' = e - t_lo; rh gives R's equation -/
theorem honest_alg {R X Y} [CommRing R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y] (f : X →ₗ[R] Y) {s r e lo z l : X} {z0 : R}
    {b0 del dh w : Y} (k : f s + b0 = dh + f lo) (a : f s + b0 + f r = del + f e) (h : f z - z0 • (del - b0) = w + f l) :
    del - b0 = f (s + r - e) ∧ del - b0 = dh - b0 + f (r - (e - lo)) ∧ f (z - l) - z0 • (del - b0) = w := by
  simp only [map_sub, map_add]
  exact ⟨by rw [← sub_eq_of_eq_add a]; abel, by rw [← sub_eq_of_eq_add a, k]; abel, by rw [sub_right_comm, h, add_sub_cancel_right]⟩
end EitherOrderSigning.ManyMessageSet
#print axioms EitherOrderSigning.ManyMessageSet.honest_alg
#print axioms EitherOrderSigning.ManyMessageSet.shut_twice
#print axioms EitherOrderSigning.ManyMessageSet.two_wins_alg
