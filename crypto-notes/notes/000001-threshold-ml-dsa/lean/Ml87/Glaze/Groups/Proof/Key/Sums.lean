import Ml87.Glaze.Groups.Proof.Key.Normals
/-! # The sum of the parts, given copies and residues -/
noncomputable section
namespace Glaze.Game.Joined.Groups
open Common hiding Vec
open Common.Gauss Common.Subgaussian Real Classical Function
open Finset hiding image pi
open scoped ENNReal
variable {κ : Type} [Fintype κ]

/-- One step of the sum over integers. -/
theorem step_mem {n : ℝ} (hn : 1 ≤ n) (u w : ℝ) (s : ℤ) : let x := ∑' j : ℤ, ENNReal.ofReal (phi1 √8 (j - u) * phi1 √(8 * n) ((s - j : ℤ) - w))
    .ofReal ((1 - delta 2) * phi1 √(8 * (n + 1)) (s - (u + w))) ≤ x ∧ x ≤ .ofReal ((1 + delta 2) * phi1 √(8 * (n + 1)) (s - (u + w))) := by
  intro x
  obtain ⟨a, ha, a2, ea⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = 8 ∧ √8 = a := ⟨_, sqrt_pos.2 (by norm_num), sq_sqrt (by norm_num), rfl⟩
  obtain ⟨b, hb, b2, eb⟩ : ∃ b : ℝ, 0 < b ∧ b ^ 2 = 8 * n ∧ √(8 * n) = b := ⟨_, sqrt_pos.2 (by linarith), sq_sqrt (by linarith), rfl⟩
  obtain ⟨c, hc, c2, ec⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = 8 * (n + 1) ∧ √(8 * (n + 1)) = c := ⟨_, sqrt_pos.2 (by linarith), sq_sqrt (by linarith), rfl⟩
  have hw : 0 < a * b / c := by positivity
  have two : 2 ≤ a * b / c := by
    rw [le_div_iff₀ hc]
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, a2, b2, c2]; linarith
  have join (j : ℤ) : phi1 a (j - u) * phi1 b ((s - j : ℤ) - w) =
      phi1 c (s - (u + w)) / (a * b / c * √(2 * π)) * rho (a * b / c) (j - (u + (s - (u + w)) / (n + 1))) := by
    have x : rho a (j - u) * rho b ((s - j : ℤ) - w) = rho c (s - (u + w)) * rho (a * b / c) (j - (u + (s - (u + w)) / (n + 1))) := by
      simp only [rho, ← exp_add]
      congr 1
      rw [div_pow, mul_pow, a2, b2, c2]; push_cast; field_simp; ring
    simp only [phi1]
    rw [div_mul_div_comm, x]; field_simp
  have p := phi1_pos hc (s - (u + w))
  have e : x = .ofReal (phi1 c (s - (u + w)) / (a * b / c * √(2 * π)) * theta (a * b / c) (u + (s - (u + w)) / (n + 1))) := by
    simp only [x, ea, eb, join]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (by positivity) (rho_pos ..).le) ((summable_rho hw _).mul_left _), tsum_mul_left]; rfl
  obtain ⟨lo, hi⟩ := theta_mem two_pos two (u + (s - (u + w)) / (n + 1))
  have k : 0 < a * b / c * √(2 * π) := by positivity
  rw [e, ec]
  generalize a * b / c * √(2 * π) = k₀ at *
  refine ⟨ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left lo (by positivity))),
    ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_)⟩ <;> field_simp
/-- The weights of all integer vectors of the sum `s`. -/
def total (v : κ → ℝ) (s : ℤ) : ℝ≥0∞ := ∑' a : κ → ℤ, ind (∑ i, a i = s) * ∏ i, .ofReal (phi1 √8 (a i - v i))
theorem total_succ {n : ℕ} (v : Fin (n + 1) → ℝ) (s : ℤ) : total v s = ∑' j : ℤ, .ofReal (phi1 √8 (j - v 0)) * total (fun i : Fin n => v i.succ) (s - j) := by
  rw [total, ← (Fin.consEquiv fun _ => ℤ).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun j => ?_
  rw [total, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [mul_left_comm, ind_congr (eq_sub_iff_add_eq'.symm)]
theorem total_fin : ∀ (n : ℕ) (v : Fin (n + 1) → ℝ) (s : ℤ), .ofReal ((1 - delta 2) ^ n * phi1 √(8 * (n + 1)) (s - ∑ i, v i)) ≤ total v s ∧
    total v s ≤ .ofReal ((1 + delta 2) ^ n * phi1 √(8 * (n + 1)) (s - ∑ i, v i))
  | 0, v, s => by
    have : total v s = .ofReal (phi1 √8 (s - v 0)) := by
      rw [total_succ, tsum_eq_single s fun j n => by simp [total, ind_neg (sub_ne_zero.2 n.symm).symm]]; simp [total]
    simp [this]
  | n + 1, v, s => by
    have d := (one_add_delta_pos 2).le
    have d' := (one_sub_delta_pos (α := 2) one_le_two).le
    have p (x) := (phi1_pos (s := √8) (by positivity) x).le
    obtain ⟨lo, hi⟩ := step_mem (n := n + 1) (by simp) (v 0) (∑ i : Fin (n + 1), v i.succ) s
    rw [total_succ, Fin.sum_univ_succ v]
    push_cast at lo hi ⊢
    constructor
    · rw [pow_succ, mul_assoc, ENNReal.ofReal_mul (pow_nonneg d' _)]
      refine (mul_le_mul_right lo _).trans ?_
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun j => le_trans (le_of_eq ?_) (mul_le_mul_right (total_fin n _ _).1 _)
      rw [← ENNReal.ofReal_mul (pow_nonneg d' _), ← ENNReal.ofReal_mul (p _), mul_left_comm]; push_cast; rfl
    · rw [pow_succ, mul_assoc, ENNReal.ofReal_mul (pow_nonneg d _)]
      refine le_trans ?_ (mul_le_mul_right hi _)
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun j => (mul_le_mul_right (total_fin n _ _).2 _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg d _), ← ENNReal.ofReal_mul (p _), mul_left_comm]; push_cast; rfl
/-- The sum over `m` integers is the normal density up to `m - 1` factors in `1 ± ϑ`. -/
theorem total_eq {m : ℕ} (hm : 0 < m) (card : Fintype.card κ = m) (v : κ → ℝ) (s : ℤ) :
    ∃ t : ℝ, ((1 - delta 2) ^ (m - 1) ≤ t ∧ t ≤ (1 + delta 2) ^ (m - 1)) ∧ total v s = .ofReal (t * phi1 √(8 * m) (s - ∑ i, v i)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let e := Fintype.equivFinOfCardEq card
  have same : total v s = total (v ∘ e.symm) s := by
    rw [total, total, ← (e.arrowCongr (Equiv.refl ℤ)).tsum_eq]
    refine tsum_congr fun a => congrArg₂ _ (ind_congr ?_) ?_
    · simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, comp_apply, id, e.symm.sum_comp a]
    · exact (e.symm.prod_comp fun i => ENNReal.ofReal (phi1 √8 (a i - v i))).symm
  obtain ⟨lo, hi⟩ := total_fin n (v ∘ e.symm) s
  rw [← same, show ∑ i, (v ∘ e.symm) i = ∑ i, v i from e.symm.sum_comp v] at lo hi
  have p := phi1_pos (s := √(8 * (n + 1))) (by positivity) (s - ∑ i, v i)
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
  push_cast
  refine ⟨(total v s).toReal / phi1 √(8 * (n + 1)) (s - ∑ i, v i), ⟨(le_div_iff₀ p).2 ((ENNReal.ofReal_le_iff_le_toReal fin).1 lo),
    (div_le_iff₀ p).2 (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (pow_nonneg (one_add_delta_pos 2).le _) p.le) hi)⟩, ?_⟩
  rw [div_mul_cancel₀ _ p.ne', ENNReal.ofReal_toReal fin]

variable (m : ℕ)
/-- The residues lie in their range. -/
def Boxed (r : κ → ℤ) : Prop := ∀ i, -16 * m ≤ r i ∧ r i < 16 * m
/-- The residues and the sum of the parts, given the own copies `n`. -/
def residues (n : κ → ℤ) : PMF ((κ → ℤ) × ℤ) := (pi fun _ : κ => gauss √(8192 * m ^ 2)).map fun ψ =>
  (fun i => n i + ψ i - 32 * m * ((n i + ψ i + 16 * m) / (32 * m)), ∑ i, (n i + ψ i + 16 * m) / (32 * m))
/-- What the reduction draws in their place. -/
def drawn (n : κ → ℤ) : PMF ((κ → ℤ) × ℤ) := (pi fun _ : κ => interval (-16 * m) (32 * m - 1)).bind fun r =>
  (gauss √(8 * m) ((32 * m : ℝ)⁻¹ * (∑ i, (n i - r i) : ℤ))).map (r, ·)
/-- The constant of one noise. -/
def scaleOf : ℝ := √8 * √(2 * π) / theta √(8192 * m ^ 2) 0
variable {m}
theorem root_eq : √(8192 * m ^ 2 : ℝ) = √8 * (32 * m) := by
  rw [show (8192 * m ^ 2 : ℝ) = 8 * (32 * m) ^ 2 by ring, sqrt_mul (by norm_num), sqrt_sq (by positivity)]
theorem scaleOf_mem (hm : 0 < m) : ((1 + delta 2) * (32 * m))⁻¹ ≤ scaleOf m ∧ scaleOf m ≤ (32 * m : ℝ)⁻¹ := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have r8 : 2 ≤ √(8 : ℝ) := le_sqrt_of_sq_le (by norm_num)
  have pos : 0 < √(8192 * m ^ 2 : ℝ) := by positivity
  have hi := (theta_mem two_pos (show 2 ≤ √(8192 * m ^ 2 : ℝ) by rw [root_eq]; nlinarith) 0).2
  have lo := le_theta_zero pos
  have d := one_add_delta_pos 2
  have t := theta_pos pos 0
  rw [scaleOf, le_div_iff₀ t, div_le_iff₀ t, inv_mul_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity)]
  generalize theta √(8192 * m ^ 2 : ℝ) 0 = θ at *
  rw [root_eq] at hi lo
  constructor <;> linarith
theorem residues_apply (hm : 0 < m) (card : Fintype.card κ = m) (n r : κ → ℤ) (s : ℤ) : ∃ t : ℝ, ((1 - delta 2) ^ (m - 1) ≤ t ∧ t ≤ (1 + delta 2) ^ (m - 1)) ∧
    residues m n (r, s) = ind (Boxed m r) * .ofReal (scaleOf m ^ m * t * phi1 √(8 * m) (s - (32 * m : ℝ)⁻¹ * (∑ i, (n i - r i) : ℤ))) := by
  have M : (0 : ℤ) < 32 * m := by positivity
  have M' : (0 : ℝ) < 32 * m := by positivity
  have k0 : 0 ≤ scaleOf m := le_trans (by have := one_add_delta_pos 2; positivity) (scaleOf_mem hm).1
  obtain ⟨t, ht, e⟩ := total_eq hm card (fun i => (32 * m : ℝ)⁻¹ * (n i - r i)) s
  refine ⟨t, ht, ?_⟩
  rw [residues, ← mean_ind_eq, mean_map, mean]
  by_cases box : Boxed m r
  swap
  · rw [ind_neg box, zero_mul]
    refine ENNReal.tsum_eq_zero.2 fun ψ => by
      rw [ind_neg fun c => box fun i => ?_, mul_zero]
      rw [← congrFun (Prod.mk.inj c).1 i]
      have a := Int.emod_nonneg (n i + ψ i + 16 * m) M.ne'; have b := Int.emod_lt_of_pos (n i + ψ i + 16 * m) M
      rw [Int.emod_def] at a b
      constructor <;> linarith
  have quot (a : κ → ℤ) (i) : (n i + (32 * m * a i + r i - n i) + 16 * m) / (32 * m) = a i := by
    rw [show n i + (32 * m * a i + r i - n i) + 16 * m = r i + 16 * m + 32 * m * a i by ring, Int.add_mul_ediv_left _ _ M.ne',
      Int.ediv_eq_zero_of_lt (by linarith [(box i).1]) (by linarith [(box i).2]), zero_add]
  rw [ind_pos box, one_mul, ← (show Injective fun (a : κ → ℤ) i => 32 * m * a i + r i - n i from fun a b c => funext fun i => by
      have := congrFun c i; exact mul_left_cancel₀ M.ne' (by linarith)).tsum_eq fun ψ h => ?_]
  swap
  · have c := of_not_not fun c => right_ne_zero_of_mul h (ind_neg c)
    exact ⟨fun i => (n i + ψ i + 16 * m) / (32 * m), funext fun i => by have := congrFun (Prod.mk.inj c).1 i; dsimp only at this ⊢; linarith⟩
  rw [mul_assoc, ENNReal.ofReal_mul (pow_nonneg k0 _), show ((32 * m : ℝ)⁻¹ * (∑ i, (n i - r i) : ℤ)) = ∑ i, (32 * m : ℝ)⁻¹ * (n i - r i) by
    push_cast; rw [mul_sum], ← e, total, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  have one (i) : gauss √(8192 * m ^ 2) 0 (32 * m * a i + r i - n i) = .ofReal (scaleOf m) * .ofReal (phi1 √8 (a i - (32 * m : ℝ)⁻¹ * (n i - r i))) := by
    rw [gauss_apply (by positivity), ← ENNReal.ofReal_mul k0, scaleOf, phi1, div_mul_div_comm, mul_comm (theta ..), mul_div_mul_left _ _ (by positivity), rho, rho]
    congr 3
    rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]; push_cast; field_simp; ring
  simp only [pi_apply, one, quot, prod_mul_distrib, prod_const, card_univ, card, ENNReal.ofReal_pow k0]
  rw [mul_assoc, mul_comm (∏ i, _), ind_congr (p' := ∑ i, a i = s) ⟨fun c => congrArg Prod.snd c, fun c => Prod.ext (funext fun i => by ring) c⟩]
theorem interval_apply (hm : 0 < m) (x : ℤ) : interval (-16 * m) (32 * m - 1) x = ind (-16 * m ≤ x ∧ x < 16 * m) * .ofReal (32 * m : ℝ)⁻¹ := by
  have c : (Fintype.card (Fin (32 * m - 1 + 1)) : ℝ≥0∞)⁻¹ = .ofReal (32 * m : ℝ)⁻¹ := by
    rw [Fintype.card_fin, show 32 * m - 1 + 1 = 32 * m by omega, ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_natCast]; push_cast; rfl
  rw [interval, ← mean_ind_eq, mean_map', mean]
  by_cases h : -16 * m ≤ x ∧ x < 16 * m
  · rw [ind_pos h, one_mul, tsum_eq_single ⟨(x + 16 * m).toNat, by omega⟩ fun v n => by
      rw [ind_neg fun c => n (Fin.ext (by dsimp only; omega)), mul_zero], ind_pos (by dsimp only; omega), mul_one, unif_apply, c]
  · rw [ind_neg h, zero_mul]
    exact ENNReal.tsum_eq_zero.2 fun v => by rw [ind_neg fun c => h (by have := v.2; omega), mul_zero]
theorem drawn_apply (hm : 0 < m) (card : Fintype.card κ = m) (n r : κ → ℤ) (s : ℤ) : drawn m n (r, s) =
    ind (Boxed m r) * .ofReal ((32 * m : ℝ)⁻¹ ^ m * dpm √(8 * m) ((32 * m : ℝ)⁻¹ * (∑ i, (n i - r i) : ℤ)) s) := by
  rw [drawn, PMF.bind_apply, tsum_eq_single r fun r' ne => by simp [PMF.map_apply, ne.symm], PMF.map_apply, tsum_eq_single s fun s' ne => by simp [ne.symm], if_pos rfl,
    ENNReal.ofReal_mul (by positivity), ofReal_dpm (by positivity), ← mul_assoc, ENNReal.ofReal_pow (by positivity)]
  simp only [pi_apply, interval_apply hm, prod_mul_distrib, prod_const, card_univ, card]
  congr 2
  by_cases box : Boxed m r
  · rw [ind_pos box]; exact prod_eq_one fun i _ => ind_pos (box i)
  · obtain ⟨i, hi⟩ := not_forall.1 box
    rw [ind_neg box]; exact prod_eq_zero (mem_univ i) (ind_neg hi)
/-- Both lie within `e^(m ι)` of each other. -/
theorem residues_near (hm : 0 < m) (card : Fintype.card κ = m) (n : κ → ℤ) :
    RatioLe (.ofReal (band ^ m)) (residues m n) (drawn m n) ∧ RatioLe (.ofReal (band ^ m)) (drawn m n) (residues m n) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have d := one_add_delta_pos 2
  have d' := one_sub_delta_pos (α := 2) one_le_two
  have d0 := delta_nonneg 2
  have b0 : 0 ≤ band ^ m := pow_nonneg (zero_le_one.trans one_le_band) _
  obtain ⟨k1, k2⟩ := scaleOf_mem hm
  have k0 : 0 ≤ scaleOf m := le_trans (by positivity) k1
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  refine ⟨fun ⟨r, s⟩ => ?_, fun ⟨r, s⟩ => ?_⟩ <;> obtain ⟨t, ⟨t1, t2⟩, e⟩ := residues_apply hm card n r s <;>
    obtain ⟨lo, hi⟩ := dpm_mem one_le_two (show 2 ≤ √(8 * (N + 1 : ℕ) : ℝ) from le_sqrt_of_sq_le (by linarith)) ((32 * (N + 1 : ℕ) : ℝ)⁻¹ * (∑ i, (n i - r i) : ℤ)) s <;>
    have p := (phi1_pos (s := √(8 * (N + 1 : ℕ) : ℝ)) (by positivity) (s - (32 * (N + 1 : ℕ) : ℝ)⁻¹ * (∑ i, (n i - r i) : ℤ))).le <;>
    rw [e, drawn_apply hm card, mul_left_comm, ← ENNReal.ofReal_mul b0] <;> refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _ <;>
    rw [Nat.add_sub_cancel] at t1 t2 <;> generalize phi1 _ _ = φ at * <;> generalize dpm _ _ _ = D at * <;> generalize (32 * (N + 1 : ℕ) : ℝ) = M at * <;>
    have M0 : 0 ≤ M⁻¹ := k0.trans k2
  · calc _ ≤ M⁻¹ ^ (N + 1) * (1 + delta 2) ^ N * φ := by gcongr; exact (pow_nonneg d'.le _).trans t1
      _ = (1 + delta 2) ^ (N + 1) * (M⁻¹ ^ (N + 1) * ((1 + delta 2)⁻¹ * φ)) := by field_simp; ring
      _ ≤ _ := by gcongr; exact le_div_self d.le d' (by linarith)
  · calc _ ≤ M⁻¹ ^ (N + 1) * ((1 - delta 2)⁻¹ * φ) := by gcongr
      _ = band ^ (N + 1) * (((1 + delta 2) * M)⁻¹ ^ (N + 1) * (1 - delta 2) ^ N * φ) := by rw [band, mul_inv, mul_pow, div_pow, inv_pow (1 + delta 2)]; field_simp; ring
      _ ≤ _ := by gcongr; rw [mul_inv]; positivity

end Glaze.Game.Joined.Groups
