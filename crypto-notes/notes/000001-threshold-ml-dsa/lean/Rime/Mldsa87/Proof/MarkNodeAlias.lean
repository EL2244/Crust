import Rime.Mldsa87.Proof.MarkNodeCoeff
import Rime.Mldsa87.Proof.MarkNodeRoot
noncomputable section
namespace Rime.Lemmas.OneRound.Mark.Node
open Classical Finset Polynomial
variable {c ρ : ℝ} {N : ℕ}

theorem node_pos (hρ : 0 < ρ) {j : ℕ} (hj : j ∈ Ico 1 (2 * N)) : 0 < node N ρ j := by
  obtain ⟨h1, h2⟩ := mem_Ico.1 hj
  have a : (0 : ℝ) < j := by exact_mod_cast h1
  have b : (j : ℝ) < 2 * N := by exact_mod_cast h2
  have p := Real.pi_pos
  have : 0 < Real.sin (j * Real.pi / (2 * N)) := Real.sin_pos_of_pos_of_lt_pi
    (div_pos (by positivity) (a.trans b)) (by rw [div_lt_iff₀ (a.trans b)]; nlinarith)
  unfold node; positivity
theorem signed_sum (G : ℂ[X]) (hN : 0 < N) {m : ℕ} (hm : m + G.natDegree = N + 2 * N * G.natDegree) :
    ∑ j ∈ range (2 * N), (-1) ^ j * G.eval (node N ρ j : ℂ) = ∑ i ∈ range ((spread G ρ).natDegree + 1),
      if 2 * N ∣ m + i then ((2 * N : ℕ) : ℂ) * (spread G ρ).coeff i else 0 := by
  have hω := Complex.isPrimitiveRoot_exp (2 * N) (by omega)
  set ω := Complex.exp (2 * Real.pi * Complex.I / (2 * N : ℕ)) with hw
  have n0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have half : ω ^ N = -1 := (hω.pow (by omega) (mul_comm 2 N)).eq_neg_one_of_two_right
  have at_node (j : ℕ) : phi ρ (ω ^ j) = node N ρ j := by
    rw [node, ← phi_exp, hw, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    field_simp
  rw [← root_filter hω (spread G ρ) m]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_spread G ρ (pow_ne_zero j (Complex.exp_ne_zero _)), at_node, ← mul_assoc, ← pow_add, hm, pow_add,
    ← pow_mul ω j N, mul_comm j N, pow_mul, half, ← pow_mul ω j, mul_comm j, mul_assoc (2 * N), pow_mul ω (2 * N),
    hω.pow_eq_one, one_pow, mul_one]
theorem signed_le (G : ℂ[X]) (hN : 0 < N) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ ζ : ℂ, ‖ζ‖ = 11 ∨ ‖ζ‖ = 1 / 11 → ‖G.eval (phi ρ ζ)‖ ≤ M) :
    ‖∑ j ∈ range (2 * N), (-1) ^ j * G.eval (node N ρ j : ℂ)‖ ≤ 22 / 5 * N * M / 11 ^ N := by
  obtain ⟨m, hm⟩ : ∃ m, m + G.natDegree = N + 2 * N * G.natDegree :=
    ⟨N + 2 * N * G.natDegree - G.natDegree, Nat.sub_add_cancel
      ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_left _ _))⟩
  have co {r : ℝ} (hr : 0 < r) (e : r = 11 ∨ r = 1 / 11) (i : ℕ) :
      ‖(spread G ρ).coeff i‖ ≤ r ^ G.natDegree * M / r ^ i := by
    refine coeff_le _ hr (fun ζ hζ => ?_) i
    rw [eval_spread G ρ (norm_pos_iff.1 (hζ ▸ hr)), norm_mul, norm_pow, hζ]
    exact mul_le_mul_of_nonneg_left (h ζ (hζ ▸ e)) (by positivity)
  rw [signed_sum G hN hm]
  generalize G.natDegree = D at hm co
  have each (i : ℕ) : ‖if 2 * N ∣ m + i then ((2 * N : ℕ) : ℂ) * (spread G ρ).coeff i else 0‖ ≤
      2 * N * M * 11 ^ D * (if D + N ≤ i then (1 / 11 : ℝ) ^ i else 0) +
      2 * N * M * (1 / 11) ^ D * (if i + N ≤ D then (11 : ℝ) ^ i else 0) := by
    have p1 : 0 ≤ 2 * N * M * 11 ^ D * (if D + N ≤ i then (1 / 11 : ℝ) ^ i else 0) := by split <;> positivity
    have p2 : 0 ≤ 2 * N * M * (1 / 11) ^ D * (if i + N ≤ D then (11 : ℝ) ^ i else 0) := by split <;> positivity
    split
    · next d =>
      rw [norm_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_two]
      rcases far hm d with l | l
      · refine le_add_of_le_of_nonneg ?_ p2
        rw [if_pos l]
        refine (mul_le_mul_of_nonneg_left (co (by norm_num) (.inl rfl) i) (by positivity)).trans_eq ?_
        rw [one_div_pow]; ring
      · refine le_add_of_nonneg_of_le p1 ?_
        rw [if_pos l]
        refine (mul_le_mul_of_nonneg_left (co (by norm_num) (.inr rfl) i) (by positivity)).trans_eq ?_
        rw [one_div_pow (11 : ℝ) i, div_div_eq_mul_div]; ring
    · rw [norm_zero]; exact add_nonneg p1 p2
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => each i).trans ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (sum_high N D _) (by positivity))
    (mul_le_mul_of_nonneg_left (sum_low N D _) (by positivity))).trans_eq ?_
  rw [one_div_pow]
  field_simp
  ring
theorem first_coeff (F : ℂ[X]) (h0 : F.coeff 0 = 0) (g : ∀ z : ℂ, ‖F.eval z‖ ≤ 2 * Real.exp (c * ‖z‖)) (hN : 0 < N)
    (hρ : 0 < ρ) (hc : 11 ≤ 25 * c * ρ) :
    ‖F.coeff 1 - ∑ j ∈ Ico 1 (2 * N), (factor N ρ j : ℂ) * F.eval (node N ρ j : ℂ)‖ ≤ error c N ρ := by
  have hG (z : ℂ) : F.eval z = F.divX.eval z * z := by simpa [h0] using (congrArg (eval z) (divX_mul_X_add F)).symm
  have c0 : 0 < c := by by_contra e; nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 e)) hρ.le]
  have e : F.coeff 1 - ∑ j ∈ Ico 1 (2 * N), (factor N ρ j : ℂ) * F.eval (node N ρ j : ℂ) =
      ∑ j ∈ range (2 * N), (-1) ^ j * F.divX.eval (node N ρ j : ℂ) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (a := 0) (by omega), sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · simp [node, ← coeff_zero_eq_eval_zero]
    · refine sum_congr rfl fun j hj => ?_
      have : (node N ρ j : ℂ) ≠ 0 := by exact_mod_cast (node_pos hρ hj).ne'
      rw [hG, factor]
      push_cast
      field_simp
      ring
  rw [e]
  refine (signed_le F.divX hN (M := 2 * (Real.exp (c * (36 * ρ / 11)) / (36 * ρ / 11))) (by positivity)
    fun ζ hζ => ?_).trans ?_
  · obtain ⟨l, u⟩ := phi_mem hρ hζ
    have t0 : 0 < ‖phi ρ ζ‖ := lt_of_lt_of_le (by positivity) l
    have := g (phi ρ ζ)
    rw [hG, norm_mul, ← le_div_iff₀ t0, mul_div_assoc] at this
    refine this.trans (mul_le_mul_of_nonneg_left (exp_div_le t0 ?_ u) zero_le_two)
    nlinarith [mul_le_mul_of_nonneg_left l c0.le]
  · rw [error, show c * (36 * ρ / 11) = 36 * c * ρ / 11 by ring]
    have p : 0 ≤ N * Real.exp (36 * c * ρ / 11) / (ρ * 11 ^ N) := by positivity
    calc _ = 121 / 45 * (N * Real.exp (36 * c * ρ / 11) / (ρ * 11 ^ N)) := by field_simp; ring
      _ ≤ 2.69 * (N * Real.exp (36 * c * ρ / 11) / (ρ * 11 ^ N)) := mul_le_mul_of_nonneg_right (by norm_num) p
      _ = _ := by ring
theorem slopes : Slope := fun c ρ N hN hρ hc E _ v₁ v₀ g₁ g₀ e => by
  have := first_coeff (poly v₁ - poly v₀) (by rw [coeff_sub, coeff_zero, coeff_zero, e, sub_self])
    (fun z => by rw [eval_sub]; linarith [norm_sub_le ((poly v₁).eval z) ((poly v₀).eval z), g₁ z, g₀ z]) hN hρ hc
  simp only [coeff_sub, coeff_one, eval_sub, eval_real] at this
  rw [miss, ← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  exact this
end Rime.Lemmas.OneRound.Mark.Node
