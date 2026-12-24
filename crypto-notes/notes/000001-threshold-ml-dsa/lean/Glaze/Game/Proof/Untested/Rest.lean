import Glaze.Game.Proof.Untested.Known
import Glaze.Game.Proof.Grid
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
/-- The masses three places up and down cover the mass in the middle. -/
theorem shift_le (hp : 0 < p) (hV : ∀ k, 0 < V k) (τ : 1 / p + ∑ k, 1 / V k ≤ 1 / 9) (y : ι → ℤ) (s : ℤ) :
    Grid.joint p V (y, s) ≤ Grid.joint p V (y, s + 3) + Grid.joint p V (y, s - 3) := by
  obtain ⟨C, c, e⟩ := joint_eq hp hV
  let q (x : ℝ) : ℝ := x ^ 2 / (2 * p) + ∑ k, ((y k : ℝ) - x) ^ 2 / (2 * V k)
  have sum : q (s + 3) + q (s - 3) = 2 * q s + 9 * (1 / p + ∑ k, 1 / V k) := by
    have (k : ι) : ((y k : ℝ) - (s + 3)) ^ 2 / (2 * V k) + (y k - (s - 3)) ^ 2 / (2 * V k) = 2 * ((y k - s) ^ 2 / (2 * V k)) + 9 * (1 / V k) := by
      have := (hV k).ne'; field_simp; ring
    simp only [q]
    rw [add_add_add_comm, ← sum_add_distrib, sum_congr rfl fun k _ => this k, sum_add_distrib, ← mul_sum, ← mul_sum]
    field_simp; ring
  have low (x : ℝ) : exp (-q s) * (q s - x + 1) ≤ exp (-x) :=
    (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans_eq (by rw [← exp_add]; congr 1; ring)
  rw [e, e, e, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ c)
  push_cast
  change exp (-q s) ≤ exp (-q (s + 3)) + exp (-q (s - 3))
  nlinarith [low (q (s + 3)), low (q (s - 3)), exp_pos (-q s)]
/-- So an interval of length two holds at most half of the mass. -/
theorem box_le {m : ℤ → ℝ≥0∞} (h : ∀ s, m s ≤ m (s + 3) + m (s - 3)) (u : ℝ) : ∑' s, m s * ind (|s - u| ≤ 1) ≤ 2⁻¹ * ∑' s, m s := by
  rw [← ENNReal.mul_le_iff_le_inv two_ne_zero ENNReal.ofNat_ne_top, two_mul]
  have a : ∑' s, m (s + 3) * ind (|(s : ℝ) - u| ≤ 1) = ∑' s, m s * ind (|(s : ℝ) - 3 - u| ≤ 1) := by
    rw [← (Equiv.addRight (3 : ℤ)).tsum_eq fun s => m s * ind (|(s : ℝ) - 3 - u| ≤ 1)]
    simp
  have b : ∑' s, m (s - 3) * ind (|(s : ℝ) - u| ≤ 1) = ∑' s, m s * ind (|(s : ℝ) + 3 - u| ≤ 1) := by
    rw [← (Equiv.subRight (3 : ℤ)).tsum_eq fun s => m s * ind (|(s : ℝ) + 3 - u| ≤ 1)]
    simp
  refine (add_le_add le_rfl (ENNReal.tsum_le_tsum fun s => (mul_le_mul_left (h s) _).trans_eq (add_mul ..))).trans ?_
  rw [ENNReal.tsum_add, a, b, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun s => ?_
  rw [← mul_add, ← mul_add]
  refine mul_le_of_le_one_right' ?_
  simp only [abs_le]
  by_cases c : -1 ≤ (s : ℝ) - u ∧ (s : ℝ) - u ≤ 1
  · rw [ind_neg (p := _ ≤ (s : ℝ) - 3 - u ∧ _) fun e => by linarith [c.2, e.1], ind_neg (p := _ ≤ (s : ℝ) + 3 - u ∧ _) fun e => by linarith [c.1, e.2],
      add_zero, add_zero]
    exact ind_le_one _
  · rw [ind_neg c, zero_add]
    by_cases d : -1 ≤ (s : ℝ) - 3 - u ∧ (s : ℝ) - 3 - u ≤ 1
    · rw [ind_neg (p := _ ≤ (s : ℝ) + 3 - u ∧ _) fun e => by linarith [d.1, e.2], add_zero]
      exact ind_le_one _
    · rw [ind_neg d, zero_add]; exact ind_le_one _
/-- Independent columns, where the centre at each place may read the first parts of all columns. -/
theorem columns_le {q : PMF (Y × ℤ)} (h : ∀ y (u : ℝ), ∑' s, q (y, s) * ind (|s - u| ≤ 1) ≤ 2⁻¹ * ∑' s, q (y, s)) (n : ℕ)
    (f : (Fin n → Y) → Fin n → ℝ) : mean (each n fun _ => q) (fun a => ind (∀ k, |(a k).2 - f (fun k => (a k).1) k| ≤ 1)) ≤ 2⁻¹ ^ n := by
  have e (E : Fin n → Prop) : ind (∀ k, E k) = ∏ k, ind (E k) := by simp only [ind, Fintype.prod_ite_zero, prod_const_one]; congr
  rw [mean, ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Y) fun _ => ℤ).symm.tsum_eq, ENNReal.tsum_prod']
  calc _ = ∑' y : Fin n → Y, ∏ k, ∑' s : ℤ, q (y k, s) * ind (|s - f y k| ≤ 1) := tsum_congr fun y => by
        rw [← Subgaussian.tsum_pi]
        exact tsum_congr fun s => by rw [each_apply, e, ← prod_mul_distrib]; rfl
    _ ≤ ∑' y : Fin n → Y, ∏ k, 2⁻¹ * ∑' s : ℤ, q (y k, s) := ENNReal.tsum_le_tsum fun y => prod_le_prod' fun k _ => h _ _
    _ = _ := by
        rw [Subgaussian.tsum_pi fun _ y => 2⁻¹ * ∑' s : ℤ, q (y, s), ENNReal.tsum_mul_left, ← ENNReal.tsum_prod', q.tsum_coe, mul_one, Fin.prod_const]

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
theorem deal_le (row : ρ ∈ rows) (U : PieceSet ρ) (f : Deal ρ → Common.Vec 5 ℝ) :
    mean (deal ρ) (fun d => ind (∀ k, |d.secret.1 k - f ⟨update d.piece U 0, d.estimate⟩ k| ≤ 1)) ≤ 2⁻¹ ^ (5 * 256) := by
  have w (v : ℝ) : wide v = gauss₂ √(v * 7.2 ^ 2) √(v * 1.475 ^ 2) := by rw [root _ (by norm_num), root _ (by norm_num), wide]
  have shown := seen_deal U
  simp only [w] at shown
  rw [columns] at shown
  have a : (0 : ℝ) < ρ.α := by exact_mod_cast (rows_pos ρ row).1
  have v (G : Holder U) : (0 : ℝ) < ρ.var G.1 := by exact_mod_cast var_pos row U G
  have τ : 1 / (ρ.α * 7.2 ^ 2 : ℝ) + ∑ G : Holder U, 1 / (ρ.var G.1 * 7.2 ^ 2 : ℝ) ≤ 1 / 9 := by
    have b := (Rat.cast_le (K := ℝ)).2 (((rows_budget ρ row).2 U).trans_le (rows_budget ρ row).1)
    push_cast at b
    simp only [← div_div, ← sum_div, ← add_div]
    rw [div_le_iff₀ (by norm_num)]; linarith
  rw [← mean_map _ (fun d : Deal ρ => ((⟨update d.piece U 0, d.estimate⟩ : Deal ρ), d.secret)) fun x => ind (∀ k, |x.2.1 k - f x.1 k| ≤ 1), shown]
  simp only [mean_bind, mean_map, assemble]
  rw [mean_comm]
  refine mean_le _ fun b _ => ?_
  rw [mean_comm]
  refine mean_le _ fun d _ => le_trans (mean_mono _ fun c _ => ind_mono fun h k => ?_) (columns_le
    (fun y => box_le (shift_le (by positivity) (fun G => by have := v G; positivity) τ y)) _ fun y k =>
      let o : Deal ρ := ⟨update d.piece U 0, fun G => if q : Holds U G then ∑ W with Disjoint W.1 G, update d.piece U 0 W +
        (fun i => y i ⟨G, q⟩, fun i => (b i).1 ⟨G, q⟩) else d.estimate G⟩
      f o k - o.secret.1 k)
  have := h k
  rwa [Prod.fst_add, Pi.add_apply, Int.cast_add, add_sub_assoc, ← neg_sub, ← sub_eq_add_neg] at this
end Rest

theorem restPasses : RestPasses := by
  intro Γ Qa Qs P r row fits s
  have card : #P.C = Γ.ρ.T - 1 := by rw [Probe.C, card_erase_of_mem fits.2.2.1, fits.1]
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
    exact mul_le_mul_right (pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) (by norm_num)) _

end Glaze.Game.Untested.Proof
