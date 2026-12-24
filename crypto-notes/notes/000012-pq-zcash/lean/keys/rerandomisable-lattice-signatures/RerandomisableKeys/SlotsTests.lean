import RerandomisableKeys.SlotsRing
/-! The norm tests of Rand pass with probability at least 0.0945, by Cantelli's inequality. -/
namespace EitherOrderSigning.ManyMessageSet.Slots
open DecisionTreeGames Classical Finset
variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] [DecidableEq I]
theorem cantelli {X : Ω → ℝ} {v t : ℝ} (m : avg X = 0) (s : avg (fun a => X a ^ 2) = v) (v0 : 0 < v) (t0 : 0 < t) : Pr (fun a => t < X a) ≤ v / (v + t ^ 2) := by
  refine (Pr_mono fun a h => add_lt_add_left h (v / t)).trans ((markov (fun a => X a + v / t) (by positivity)).trans_eq ?_)
  simp only [add_sq, avg_add, avg_const, s, mul_assoc, ← mul_avg, avg_mul, m]; field_simp; ring
theorem moments (g : Ω → ℝ) (m : avg g = 0) : avg (fun t : I → Ω => ∑ i, g (t i)) = 0 ∧
    avg (fun t : I → Ω => (∑ i, g (t i)) ^ 2) = Fintype.card I * avg fun a => g a ^ 2 := by
  have one : ∀ (i : I) (f : Ω → ℝ), avg (fun t : I → Ω => f (t i)) = avg f := fun i f => by rw [avg_upd i]; simp [avg_const]
  refine ⟨by simp [avg_sum, one, m], ?_⟩
  simp only [sq, sum_mul_sum, avg_sum]
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun i _ => (sum_eq_single i (fun j _ e => ?_) (by simp)).trans (one i fun a => g a * g a)
  rw [avg_upd j]; simp [Function.update_of_ne e.symm, ← mul_avg, m, avg_const]
theorem window (g : Ω → ℝ) {μ v lo hi : ℝ} (m : avg g = μ) (s : Fintype.card I * (avg (fun a => g a ^ 2) - μ ^ 2) = v) (v0 : 0 < v)
    (l : lo < Fintype.card I * μ) (h : Fintype.card I * μ < hi) :
    1 - v / (v + (hi - Fintype.card I * μ) ^ 2) - v / (v + (Fintype.card I * μ - lo) ^ 2) ≤ Pr fun t : I → Ω => lo ≤ ∑ i, g (t i) ∧ ∑ i, g (t i) ≤ hi := by
  obtain ⟨a, b⟩ := moments (I := I) (fun a => g a - μ) (by rw [avg_sub, m, avg_const, sub_self])
  have e : Fintype.card I * avg (fun a => (g a - μ) ^ 2) = v := by
    simp only [sub_sq, avg_add, avg_sub, avg_const, mul_assoc, ← mul_avg, avg_mul, m, ← s]; ring
  have c := cantelli a (b.trans e) v0 (sub_pos.2 h)
  have d := cantelli (X := fun t : I → Ω => -∑ i, (g (t i) - μ)) (by simp only [neg_eq_neg_one_mul (∑ _, _), ← mul_avg, a, mul_zero])
    (by simp only [neg_sq]; exact b.trans e) v0 (sub_pos.2 l)
  have u := (Pr_or _ _).trans (add_le_add_right (Pr_or _ _) _ |>.trans (add_le_add_right (add_le_add c d)
    (Pr fun t : I → Ω => lo ≤ ∑ i, g (t i) ∧ ∑ i, g (t i) ≤ hi)))
  refine le_trans (by linarith) (sub_le_iff_le_add.2 (le_trans ((avg_const 1).symm.trans_le (avg_mono fun t => (ind_pos ?_).ge)) u))
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  by_contra! z
  exact z.1 (by linarith [z.2.2]) |>.not_ge (by linarith [z.2.1])
/-- the shift r, and the remainder e as magnitudes and signs: 2 e + 1 = ±(2 m + 1) -/
abbrev Rr := Fin 10 × Fin 256 → Fin 384
abbrev Ee := (Fin 6 × Fin 256 → Fin 256) × (Fin 6 × Fin 256 → Bool)
def rInt (r : Rr) (j : Fin 10) (i : Fin 256) : ℤ := (r (j, i) : ℕ) - 192
def eInt (e : Ee) (k : Fin 6) (i : Fin 256) : ℤ := if e.2 (k, i) then (e.1 (k, i) : ℕ) else -(e.1 (k, i) : ℕ) - 1
def ok1 (r : Rr) : Prop := 29428153 ≤ ∑ p : Fin 10 × Fin 256, rInt r p.1 p.2 ^ 2 ∧ ∑ p : Fin 10 × Fin 256, rInt r p.1 p.2 ^ 2 ≤ 31807993
def ok2 (e : Ee) : Prop := 121964986 ≤ ∑ p : Fin 6 × Fin 256, (2 * eInt e p.1 p.2 + 1) ^ 2 ∧ ∑ p : Fin 6 × Fin 256, (2 * eInt e p.1 p.2 + 1) ^ 2 ≤ 137280274
def okM (m : Fin 6 × Fin 256 → Fin 256) : Prop := (121964986 : ℝ) ≤ ∑ p, (2 * (m p : ℕ) + 1 : ℝ) ^ 2 ∧ ∑ p, (2 * (m p : ℕ) + 1 : ℝ) ^ 2 ≤ 137280274
/-- the test on e reads only the magnitudes -/
theorem ok2_iff (e : Ee) : ok2 e ↔ okM e.1 := by
  have : ∀ p : Fin 6 × Fin 256, (((2 * eInt e p.1 p.2 + 1) ^ 2 : ℤ) : ℝ) = (2 * (e.1 p : ℕ) + 1 : ℝ) ^ 2 := fun p => by
    unfold eInt; split <;> push_cast <;> ring
  simp only [ok2, okM, ← this, ← Int.cast_sum, ← Int.cast_le (R := ℝ), Int.cast_ofNat]
theorem avg_int {n : ℕ} (f : Fin n → ℤ) {c : ℤ} (h : ∑ a, f a = c) : avg (fun a => (f a : ℝ)) = c / n := by rw [avg, ← Int.cast_sum, h, Fintype.card_fin]
theorem p_ok : 0.0945 ≤ Pr fun t : Rr × Ee => ok1 t.1 ∧ ok2 t.2 := by
  have a := window (I := Fin 10 × Fin 256) (lo := 29428153) (hi := 31807993) (fun a : Fin 384 => ((((a : ℕ) - 192 : ℤ) ^ 2 : ℤ) : ℝ))
    (avg_int _ (c := 4718656) (by decide +kernel)) (v := 2783327550080 / 9) (by
      simp only [← Int.cast_pow]; rw [avg_int _ (c := 104372423872) (by decide +kernel)]; norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := window (I := Fin 6 × Fin 256) (lo := 121964986) (hi := 137280274) (fun a : Fin 256 => (((2 * (a : ℕ) + 1 : ℤ) ^ 2 : ℤ) : ℝ))
    (avg_int _ (c := 22369536) (by decide +kernel)) (v := 9382320267264) (by
      simp only [← Int.cast_pow]; rw [avg_int _ (c := 3518392469760) (by decide +kernel)]; norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : Pr (fun t : Rr × Ee => ok1 t.1 ∧ ok2 t.2) = Pr ok1 * Pr okM := by
    simp only [Pr, avg_prod, ind_and, ok2_iff, ← mul_avg, avg_const, avg_mul]
  have a' : 0.21421 ≤ Pr ok1 := le_trans (by norm_num) (a.trans_eq (by
    congr; funext r; simp only [ok1, rInt, ← Int.cast_sum, ← Int.cast_le (R := ℝ), Int.cast_ofNat]))
  have b' : 0.44117 ≤ Pr okM := le_trans (by norm_num) (b.trans_eq (by congr; funext m; unfold okM; push_cast; rfl))
  rw [e]; exact le_trans (by norm_num) (mul_le_mul a' b' (by norm_num) (by linarith))
end EitherOrderSigning.ManyMessageSet.Slots
#print axioms EitherOrderSigning.ManyMessageSet.Slots.p_ok
