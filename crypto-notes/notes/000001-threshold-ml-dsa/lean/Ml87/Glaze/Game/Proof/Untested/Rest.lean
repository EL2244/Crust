import Ml87.Glaze.Game.Proof.Untested.Known
import Ml87.Glaze.Game.Proof.Grid
-- A copy of `Glaze.Game.Proof.Untested.Rest` at the constants of ML-DSA-87.
/-! # The first part of a rest has a coefficient beyond one -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Gauss Function Classical JointTest Real
open Finset hiding image
open scoped ENNReal
namespace Rest
variable {ι Y : Type} [Fintype ι] {p : ℝ} {V : ι → ℝ}

theorem joint_eq (hp : 0 < p) (hV : ∀ k, 0 < V k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : ι → ℤ) (s : ℤ), Grid.joint p V (y, s) =
    .ofReal (C * exp (-((s : ℝ) ^ 2 / (2 * p) + ∑ k, ((y k : ℝ) - s) ^ 2 / (2 * V k)))) := by
  have t {v : ℝ} (h : 0 < v) := theta_pos (sqrt_pos.2 h) 0
  have one {v : ℝ} (h : 0 < v) (x : ℤ) : gauss √v 0 x = .ofReal ((theta √v 0)⁻¹ * exp (-((x : ℝ) ^ 2 / (2 * v)))) := by
    rw [gauss_apply (sqrt_pos.2 h).ne', rho, sq_sqrt h.le, sub_zero, neg_div, div_eq_inv_mul (exp _)]
  refine ⟨(theta √p 0)⁻¹ * ∏ k, (theta √(V k) 0)⁻¹, mul_nonneg (inv_pos.2 (t hp)).le (prod_nonneg fun k _ => (inv_pos.2 (t (hV k))).le), fun y s => ?_⟩
  rw [Grid.joint_apply, one hp, prod_congr rfl fun k _ => one (hV k) _,
    ← ENNReal.ofReal_prod_of_nonneg fun k _ => (mul_pos (inv_pos.2 (t (hV k))) (exp_pos _)).le,
    ← ENNReal.ofReal_mul (mul_pos (inv_pos.2 (t hp)) (exp_pos _)).le, prod_mul_distrib, ← exp_sum, neg_add, exp_add, sum_neg_distrib,
    mul_mul_mul_comm]
  simp only [Int.cast_sub]
/-- The masses two places up and down cover a share of the three masses in the middle. -/
theorem shift_le (hp : 0 < p) (hV : ∀ k, 0 < V k) (τ : 1 / p + ∑ k, 1 / V k ≤ 1) (y : ι → ℤ) (s : ℤ) :
    3 * (Grid.joint p V (y, s - 1) + Grid.joint p V (y, s) + Grid.joint p V (y, s + 1)) ≤
      25 * (Grid.joint p V (y, s - 2) + Grid.joint p V (y, s + 2)) := by
  obtain ⟨C, c, e⟩ := joint_eq hp hV
  let q (x : ℝ) : ℝ := x ^ 2 / (2 * p) + ∑ k, ((y k : ℝ) - x) ^ 2 / (2 * V k)
  let d : ℝ := s / p + ∑ k, ((s : ℝ) - y k) / V k
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / p + ∑ k, 1 / V k := ⟨_, rfl⟩
  have sum (j : ℝ) : -q (s + j) = -q s + (j * -d + j ^ 2 * (-t / 2)) := by
    have (k : ι) : ((y k : ℝ) - (s + j)) ^ 2 / (2 * V k) = (y k - s) ^ 2 / (2 * V k) + (j * ((s - y k) / V k) + j ^ 2 / 2 * (1 / V k)) := by
      have := (hV k).ne'; field_simp; ring
    simp only [q, d, ht, this, sum_add_distrib, ← mul_sum]
    field_simp; ring
  have g : 0.606 ≤ exp (-t / 2) := by
    refine le_trans (abs_le_of_sq_le_sq ?_ (exp_pos _).le |>.trans' (le_abs_self _)) (exp_le_exp.2 (show (-1 / 2 : ℝ) ≤ -t / 2 by linarith))
    rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * (-1 / 2) = -1 by norm_num]
    linarith [exp_neg_one_gt_d9]
  have uv : exp (-d) * exp d = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have up (j : ℕ) : exp (-q (s + j)) = exp (-q s) * (exp (-d) ^ j * exp (-t / 2) ^ (j ^ 2)) := by
    rw [sum, exp_add, exp_add, exp_nat_mul, ← exp_nat_mul _ (j ^ 2), Nat.cast_pow]
  have down (j : ℕ) : exp (-q (s - j)) = exp (-q s) * (exp d ^ j * exp (-t / 2) ^ (j ^ 2)) := by
    rw [sub_eq_add_neg, sum, exp_add, exp_add, neg_mul_neg, exp_nat_mul, ← exp_nat_mul _ (j ^ 2), Nat.cast_pow, neg_sq]
  have u1 := up 1; have u2 := up 2; have d1 := down 1; have d2 := down 2
  rw [e, e, e, e, e, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_ofNat 25]
  simp (disch := positivity) only [← ENNReal.ofReal_add, ← ENNReal.ofReal_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast at u1 u2 d1 d2 ⊢
  change 3 * (C * exp (-q (s - 1)) + C * exp (-q s) + C * exp (-q (s + 1))) ≤ 25 * (C * exp (-q (s - 2)) + C * exp (-q (s + 2)))
  rw [u1, u2, d1, d2]
  have E := mul_nonneg c (exp_pos (-q s)).le
  have u0 := exp_pos (-d); have v0 := exp_pos d
  generalize exp (-d) = u at *
  generalize exp d = v at *
  generalize exp (-t / 2) = w at *
  have two : 2 ≤ u + v := by nlinarith [sq_nonneg (u - 1), sq_nonneg (u - v)]
  have sq : u + v ≤ u ^ 2 + v ^ 2 := by nlinarith
  have w3 : 0.606 ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by norm_num) g 3
  have w4 : 1.5 ≤ 25 * w ^ 4 - 3 * w := by nlinarith
  have all : 3 * (1 + w * (u + v)) ≤ 25 * (w ^ 4 * (u ^ 2 + v ^ 2)) := by
    nlinarith [mul_le_mul_of_nonneg_left sq (show 0 ≤ w ^ 4 by positivity), mul_le_mul w4 two (by norm_num) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left all E]
/-- So an interval of length two holds at most 25/28 of the mass. -/
theorem box_le {m : ℤ → ℝ≥0∞} (h : ∀ s, 3 * (m (s - 1) + m s + m (s + 1)) ≤ 25 * (m (s - 2) + m (s + 2))) (u : ℝ) :
    ∑' s, m s * ind (|s - u| ≤ 1) ≤ 28⁻¹ * 25 * ∑' s, m s := by
  obtain ⟨a, near⟩ : ∃ a : ℤ, |u - a| ≤ 1 / 2 := ⟨_, abs_sub_round u⟩
  have b : ∑' s, m s * ind (|s - u| ≤ 1) ≤ m (a - 1) + m a + m (a + 1) := by
    rw [tsum_eq_sum (s := {a - 1, a, a + 1}) fun s hs => ?_]
    · refine (sum_le_sum fun s _ => mul_le_of_le_one_right' (ind_le_one _)).trans_eq ?_
      rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega), sum_pair (by omega), add_assoc]
    · rw [ind_neg fun c => hs ?_, mul_zero]
      rw [abs_le] at c near
      have l : a - 2 < s := by exact_mod_cast (show (a : ℝ) - 2 < s by linarith)
      have r : s < a + 2 := by exact_mod_cast (show (s : ℝ) < a + 2 by linarith)
      simp only [mem_insert, mem_singleton]; omega
  have c : m (a - 1) + m a + m (a + 1) + (m (a - 2) + m (a + 2)) ≤ ∑' s, m s := by
    refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum {a - 1, a, a + 1, a - 2, a + 2})
    rw [sum_insert, sum_insert, sum_insert, sum_pair (by omega), add_assoc, add_assoc] <;> simp only [mem_insert, mem_singleton] <;> omega
  rw [mul_assoc, ← ENNReal.mul_le_iff_le_inv (by norm_num) ENNReal.ofNat_ne_top]
  refine (mul_le_mul_right b _).trans (le_trans ?_ (mul_le_mul_right c _))
  rw [show (28 : ℝ≥0∞) = 25 + 3 by norm_num, add_mul, mul_add 25 (_ + _ + _)]
  exact add_le_add le_rfl (h a)
/-- Independent columns, where the centre at each place may read the first parts of all columns. -/
theorem columns_le {q : PMF (Y × ℤ)} {θ : ℝ≥0∞} (h : ∀ y (u : ℝ), ∑' s, q (y, s) * ind (|s - u| ≤ 1) ≤ θ * ∑' s, q (y, s)) (n : ℕ)
    (f : (Fin n → Y) → Fin n → ℝ) : mean (each n fun _ => q) (fun a => ind (∀ k, |(a k).2 - f (fun k => (a k).1) k| ≤ 1)) ≤ θ ^ n := by
  have e (E : Fin n → Prop) : ind (∀ k, E k) = ∏ k, ind (E k) := by simp only [ind, Fintype.prod_ite_zero, prod_const_one]; congr
  rw [mean, ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Y) fun _ => ℤ).symm.tsum_eq, ENNReal.tsum_prod']
  calc _ = ∑' y : Fin n → Y, ∏ k, ∑' s : ℤ, q (y k, s) * ind (|s - f y k| ≤ 1) := tsum_congr fun y => by
        rw [← Subgaussian.tsum_pi]
        exact tsum_congr fun s => by rw [each_apply, e, ← prod_mul_distrib]; rfl
    _ ≤ ∑' y : Fin n → Y, ∏ k, θ * ∑' s : ℤ, q (y k, s) := ENNReal.tsum_le_tsum fun y => prod_le_prod' fun k _ => h _ _
    _ = _ := by
        rw [Subgaussian.tsum_pi fun _ y => θ * ∑' s : ℤ, q (y, s), ENNReal.tsum_mul_left, ← ENNReal.tsum_prod', q.tsum_coe, mul_one, Fin.prod_const]

theorem share_pow : (28⁻¹ * 25 : ℝ≥0∞) ^ (7 * 256) ≤ 2⁻¹ ^ 290 := by
  have h : ((25 ^ 1792 * 2 ^ 290 : ℕ) : ℝ≥0∞) ≤ (28 ^ 1792 : ℕ) := Nat.cast_le.2 (by decide +kernel)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow] at h
  rw [mul_pow, ← ENNReal.inv_pow, ← ENNReal.inv_pow, ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff' (by simp) (by simp), ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact h
theorem rows_wide : ∀ ρ ∈ rows, ρ.width.1 = 1 ∧ 0 < ρ.width.2 ∧ ρ.width.2 ≤ 1 := by decide +kernel
theorem rows_pos : ∀ ρ ∈ rows, 0 < ρ.α ∧ ∀ b ∈ ρ.α₀.toList ++ ρ.groups, 0 < b := by decide +kernel
variable {ρ : Row}
theorem var_pos (row : ρ ∈ rows) (U : PieceSet ρ) (G : Holder U) : 0 < ρ.var G.1 := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 G.2.2
  refine (rows_pos ρ row).2 _ ?_
  rw [Row.var, hb, Option.getD_some, List.mem_append]
  unfold Row.noise at hb
  split at hb
  exacts [.inl (by simp [hb]), .inr (List.mem_of_getElem? hb)]
/-- The key does not lie within one of a function of the other pieces and all estimates. -/
theorem deal_le (row : ρ ∈ rows) (U : PieceSet ρ) (f : Deal ρ → Common.Vec 7 ℝ) :
    mean (deal ρ) (fun d => ind (∀ k, |d.secret.1 k - f ⟨update d.piece U 0, d.estimate⟩ k| ≤ 1)) ≤ 2⁻¹ ^ 290 := by
  refine le_trans ?_ share_pow
  have x₁ : (ρ.width.1 : ℝ) = 1 := by exact_mod_cast (rows_wide ρ row).1
  have x₂ : (0 : ℝ) < ρ.width.2 := by exact_mod_cast (rows_wide ρ row).2.1
  have w (v : ℝ) : wide ρ v = gauss₂ √(v * ρ.width.1 ^ 2) √(v * ρ.width.2 ^ 2) := by rw [root _ (by linarith), root _ x₂.le, wide]
  have shown := seen_deal U
  simp only [w] at shown
  rw [columns] at shown
  have a : (0 : ℝ) < ρ.α := by exact_mod_cast (rows_pos ρ row).1
  have v (G : Holder U) : (0 : ℝ) < ρ.var G.1 := by exact_mod_cast var_pos row U G
  have τ : 1 / (ρ.α * ρ.width.1 ^ 2 : ℝ) + ∑ G : Holder U, 1 / (ρ.var G.1 * ρ.width.1 ^ 2 : ℝ) ≤ 1 := by
    have b := (Rat.cast_le (K := ℝ)).2 (((rows_budget ρ row).2 U).trans_le (rows_budget ρ row).1)
    push_cast at b
    simpa only [x₁, one_pow, mul_one] using b
  rw [← mean_map _ (fun d : Deal ρ => ((⟨update d.piece U 0, d.estimate⟩ : Deal ρ), d.secret)) fun x => ind (∀ k, |x.2.1 k - f x.1 k| ≤ 1), shown]
  simp only [mean_bind, mean_map, assemble]
  rw [mean_comm]
  refine mean_le _ fun b _ => ?_
  rw [mean_comm]
  refine mean_le _ fun d _ => le_trans (mean_mono _ fun c _ => ind_mono fun h k => ?_) (columns_le
    (fun y => box_le (shift_le (by rw [x₁]; positivity) (fun G => by have := v G; rw [x₁]; positivity) τ y)) _ fun y k =>
      let o : Deal ρ := ⟨update d.piece U 0, fun G => if q : Holds U G then ∑ W with Disjoint W.1 G, update d.piece U 0 W +
        (fun i => y i ⟨G, q⟩, fun i => (b i).1 ⟨G, q⟩) else d.estimate G⟩
      f o k - o.secret.1 k)
  have := h k
  rwa [Prod.fst_add, Pi.add_apply, Int.cast_add, add_sub_assoc, ← neg_sub, ← sub_eq_add_neg] at this
end Rest

theorem restPasses : RestPasses := by
  intro Γ Qa Qs P r row fits s
  have card : #P.C = Γ.ρ.T - 1 := by rw [Probe.C, card_erase_of_mem fits.2.2.1, fits.1, fits.2.2.2.2.2.2.2.1]
  have p : 0 < ((deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d}).toReal :=
    ENNReal.toReal_nonneg.lt_of_ne fun e => by simpa [← e] using s.rate
  have r0 : 0 ≤ r := ((mul_pos_iff_of_pos_left p).1 (s.rate ▸ one_pos)).le
  have e : ((deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d})⁻¹ = .ofReal r := by
    rw [← ENNReal.ofReal_toReal (event_ne_top (deal Γ.ρ) {d | Γ.Δ.pass d}), ← ENNReal.ofReal_inv_of_pos p, inv_eq_of_mul_eq_one_right s.rate]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [← mean_ind]
  refine ((ratioLe_given _ _).mean_le _).trans ((mul_le_mul' e.le ((mean_mono _ fun d _ => ind_mono fun h k => ?_).trans
    (Rest.deal_le row ⟨P.C, card⟩ P.handed))).trans ?_)
  · rw [readsNoPiece Γ Qa Qs P d _ 0 row fits rfl]
    simpa [Probe.handed, real] using h k
  · rw [div_eq_mul_inv, ENNReal.ofReal_mul r0, ← inv_pow, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end Glaze.Game.Untested.Proof
