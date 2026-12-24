import Pingo.Witness.Signs.Small
import Pingo.Scores.Fixed.Main
import Pingo.Witness.Signs.Zero

/-! # Pingo: nonces that the integer programs can give

The sampler can give zero on the rows on a ramp. For a small part the centre then lies within 60 of zero, under each string, so the rounding reaches each
vector with entries of at most 100. -/
noncomputable section
namespace Pingo.Honest.Keyed.Coded
open Classical Finset Common Aimed JointTest JointTest.Proof Pingo.Relation Pingo.Scores Pingo.Scores.Fixed
open Pingo.Coin (Row rows varpi)
open Pingo.Squares (variance atRoots fromRoots cosine)
variable {ρ : Row}

/-! ## The sampler and the rounding -/
theorem zero_sampled (row : ρ ∈ rows) (ramp : ρ.key = .ramp) : 0 ∈ (sampled ρ).support := by
  obtain ⟨X, e⟩ := samples_zero row ramp
  refine (PMF.mem_support_map_iff ..).2 ⟨some 0, mem_given ((PMF.mem_support_map_iff ..).2
    ⟨X, PMF.mem_support_uniformOfFintype _, e⟩) rfl, funext fun i => ?_⟩
  split_ifs <;> rfl
theorem table_pos {v : ℤ} (h : |v| ≤ 160) : 0 < tableMass v := by
  rw [tableMass, if_pos (by omega), Nat.floor_pos, Gauss.gauss_apply_real (by norm_num), ← mul_div_assoc,
    one_le_div (Gauss.theta_pos' (by norm_num) _), Gauss.rho]
  have t := (theta_near (s := 16) (by norm_num) 0).2
  have s : √(2 * Real.pi) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_le_four]⟩
  have v2 : (v : ℝ) ^ 2 ≤ 160 ^ 2 := sq_le_sq' (by exact_mod_cast (abs_le.1 h).1) (by exact_mod_cast (abs_le.1 h).2)
  have e : (1 / 3 : ℝ) ^ 50 ≤ Real.exp (-(v - 0) ^ 2 / (2 * 16 ^ 2)) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show ((50 : ℕ) : ℝ) * -1 ≤ _ by push_cast; linarith))
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) Real.exp_neg_one_gt_d9.le) _
  norm_num at e ⊢
  linarith
theorem mem_rounded {c y : ℤ} (hc : |c| ≤ 60 * 2 ^ 64) (hy : |y| ≤ 100) : y ∈ (JointTest.rounded (c / 2 ^ 64) (keepOf c)).support := by
  have b : |(c : ℝ)| ≤ 60 * 2 ^ 64 := by exact_mod_cast hc
  rw [abs_le] at b hy
  have b₁ : -60 ≤ ⌊(c : ℝ) / 2 ^ 64 + 1 / 2⌋ := Int.le_floor.2 (by push_cast; linarith [b.1])
  have b₂ : ⌊(c : ℝ) / 2 ^ 64 + 1 / 2⌋ < 61 := Int.floor_lt.2 (by push_cast; linarith [b.2])
  set v := y - ⌊(c : ℝ) / 2 ^ 64 + 1 / 2⌋
  have hv : |v| ≤ 160 := by rw [abs_le]; omega
  have k := (abs_le.1 (keepPart c v (by omega))).1
  have one : (2 : ℝ) ^ (-62.7 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  generalize (2 : ℝ) ^ (-62.7 : ℝ) = ε at k one
  have p : 0 < keepOf c v := (div_pos_iff_of_pos_right (Real.exp_pos _)).1 (by linarith)
  refine (PMF.mem_support_map_iff ..).2 ⟨(some v, true), mem_given ((PMF.mem_support_bind_iff ..).2 ⟨some v, ?_,
    (PMF.mem_support_bind_iff ..).2 ⟨true, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩) rfl, add_sub_cancel ..⟩
  · have := table_pos hv
    exact (table_apply v).trans_ne (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · exact flip_true.trans_ne (ENNReal.ofReal_pos.2 (lt_min p one_pos)).ne'

/-! ## The centre -/
theorem inv_small {κ : Fin 128 → ℤ} (flat : ∀ t, t ≠ 0 → κ t = 0) (big : 5000 ≤ κ 0) (m) :
    |Relation.whole (inv κ) m| ≤ (if m = 0 then 1211 * 2 ^ 96 else 0) + 1 := by
  obtain ⟨I, e, i₀, i₁⟩ : ∃ I, (∀ k, inverseAt κ k = I) ∧ 0 ≤ I ∧ I ≤ 1211 * 2 ^ 96 := by
    have r := abs_le.1 (abs_sub_round (2 ^ 96 * varpi))
    simp only [inverseAt, Squares.Witness.atRoots_flat flat]
    have ϖ := Rate.varpi_mem
    generalize round (2 ^ 96 * varpi) = R at r ⊢
    have r₀ : (0 : ℝ) ≤ R := by linarith [r.2, ϖ.1]
    have r₁ : (R : ℝ) ≤ 1211 * 2 ^ 96 * 5000 := by linarith [r.1, ϖ.2]
    have s₀ : 0 ≤ R := by exact_mod_cast r₀
    have s₁ : R ≤ 1211 * 2 ^ 96 * 5000 := by exact_mod_cast r₁
    refine ⟨R * 2 ^ 96 / (2 ^ 96 * κ 0), fun k => ?_, Int.ediv_nonneg (by positivity) (by omega),
      Int.ediv_le_of_le_mul (by omega) (by omega)⟩
    congr 1; omega
  have off (t : Fin 128) (ht : t ≠ 0) : |inv κ t| ≤ 1 := by
    have a1 : |((∑ k : Fin 128, cosine ((2 * k + 1) * t) : ℤ) : ℝ)| ≤ 64 := by
      rw [← sub_zero (Int.cast _), ← mul_zero (2 ^ 120 : ℝ), ← Squares.Witness.sum_wave (t := t) (Fin.pos_iff_ne_zero.2 ht) (by omega), mul_sum,
        Int.cast_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (1 / 2) fun k _ => ?_).trans_eq (by simp; norm_num))
      rw [abs_sub_comm]; exact abs_sub_round _
    have a2 : |∑ k : Fin 128, cosine ((2 * k + 1) * t)| ≤ 64 := by exact_mod_cast a1
    have a3 : |I * ∑ k : Fin 128, cosine ((2 * k + 1) * t)| ≤ 1211 * 2 ^ 96 * 64 := by
      rw [abs_mul, abs_of_nonneg i₀]; gcongr
    simp only [inv, fromRoots, e, ← mul_sum]
    rw [abs_le] at a3 ⊢; omega
  have zero : inv κ 0 = I := by
    simp only [inv, fromRoots, e, Fin.val_zero, mul_zero, Squares.Witness.cosine_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; omega
  by_cases h : m = 0
  · subst h
    rw [show Relation.whole (inv κ) 0 = inv κ 0 from rfl, zero, if_pos rfl, abs_le]; omega
  have : m.val ≠ 0 := fun z => h (Fin.ext z)
  rw [if_neg h, zero_add, Relation.whole]
  split_ifs
  · exact off _ fun z => this (congrArg Fin.val z)
  · rw [abs_neg]; exact off _ fun z => by have := congrArg Fin.val z; simp at this; omega
  · simp
theorem spin_le {c g : Fin 256 → ℤ} {B G : ℤ} (hc : ∑ m, |c m| ≤ B) (hg : ∀ e, |g e| ≤ G) (t) : |spin c g t| ≤ B * G := by
  have G0 : 0 ≤ G := (abs_nonneg _).trans (hg 0)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun e => |c (t - e)| * G) fun e _ => ?_).trans ?_)
  · rw [abs_mul]
    refine mul_le_mul (le_of_eq ?_) (hg e) (abs_nonneg _) (abs_nonneg _)
    split_ifs <;> simp
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (((Equiv.subLeft t).sum_comp fun m => |c m|).le.trans hc) G0
theorem centre_zero (D x κ g i) : centreOf ρ D x κ g 0 i =
    spin (x i.divNat) (fun t => spin (Relation.whole (inv κ)) (fun e => g e.castSucc) t * 2 ^ 16 / 2 ^ 112) i.modNat / (D * 2 ^ 16) := by
  have z (c : Fin 256 → ℤ) (t) : spin c (fun _ => (0 : ℤ)) t = 0 := by simp [spin]
  simp only [centreOf, Pi.zero_apply, z, sum_const_zero, zero_mul, Int.zero_ediv, sub_zero, zero_add]
theorem pull_small {κ : Fin 128 → ℤ} (flat : ∀ t, t ≠ 0 → κ t = 0) (big : 5000 ≤ κ 0) {g : Fin 256 → ℤ} (hg : ∀ t, |g t| ≤ 25 * 2 ^ 80) (t) :
    |spin (Relation.whole (inv κ)) g t * 2 ^ 16 / 2 ^ 112| ≤ 30301 * 2 ^ 80 := by
  have s : ∑ m, |Relation.whole (inv κ) m| ≤ 1212 * 2 ^ 96 := (sum_le_sum fun m _ => inv_small flat big m).trans (by
    rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), sum_const, card_univ, Fintype.card_fin]; norm_num)
  have := spin_le s hg t
  generalize spin (Relation.whole (inv κ)) g t = X at this ⊢
  rw [abs_le] at this ⊢; omega
theorem div_small {D n X : ℤ} (D0 : 0 < D) (hn : 512 * |n| ≤ D) (h : |X| ≤ |n| * (30301 * 2 ^ 80)) : |X / (D * 2 ^ 16)| ≤ 60 * 2 ^ 64 := by
  rw [abs_le] at h ⊢
  exact ⟨Int.le_ediv_of_mul_le (by omega) (by omega), Int.ediv_le_of_le_mul (by omega) (by omega)⟩
theorem centre_small {D : ℤ} (D0 : 0 < D) {x : Part} (hx : Small D x) {g : Fin 257 → ℤ} (hg : ∀ t, |g t| ≤ 25 * 2 ^ 80) (i) :
    |centreOf ρ D (scaledRest D x) x.kappa g 0 i| ≤ 60 * 2 ^ 64 := by
  rw [centre_zero]
  rcases hx with e | ⟨l, big, n, e, hn⟩
  · have : Relation.whole (inv x.kappa) = fun _ => 0 := funext fun m => by simp [Relation.whole, inv, fromRoots, inverseAt, atRoots, e]
    simp [this, spin]
  rw [e]
  refine div_small D0 hn (spin_le ?_ (pull_small l.1 big fun e => hg e.castSucc) _)
  rw [sum_eq_single 0 (fun m _ h => by simp [lone, h]) (by simp), lone]
  split_ifs <;> simp

/-- **The programs can give each small nonce**, for a small part, under each matrix and string. -/
theorem commit_small [Nonempty KeptWords] (row : ρ ∈ rows) (ramp : ρ.key = .ramp) {D : ℤ} (D0 : 0 < D) {x : Part} (hx : Small D x) {A : Mat} {y : Nonce}
    (hy : ∀ i, |y i| ≤ 100) (good : ∀ i, image A (parts y) i ≠ -1) (w : printed.W) (e : Leaf → ℤ) (h : (Fin 257 → ℤ) × ℤ × (Fin 257 → ℤ))
    (hh : h.1 ∈ hatLaw.support) : ∃ rad g, (y, h.1, rad, g) ∈ ((programs ρ D printed fun w => vectors w.2).commit A x w e h).support := by
  obtain ⟨rad, m⟩ := (radiusProgram (shell (rank (e .u) (printed.shift w)))).support_nonempty
  obtain ⟨dir, d1, -, d3⟩ := directionPart
  obtain ⟨len, r1, -, r3⟩ := radiusPart _ (Proof.shell_lt (rank (e .u) (printed.shift w)))
  have := d1 h.1; have := r1 rad
  obtain ⟨a, ha⟩ := (d3 _ hh).exists
  obtain ⟨ϱ, hϱ⟩ := (r3 _ m).exists
  obtain ⟨n₁, n₂⟩ := latent_near turnPart (printedTurns w).2.2 ha hϱ
  have hg t : |rad * (vectors w.2).turned h.1 t / 2 ^ 112| ≤ 25 * 2 ^ 80 := by
    have b : |(2 ^ 80 : ℝ)⁻¹ * (rad * (vectors w.2).turned h.1 t / 2 ^ 112 : ℤ)| ≤ _ :=
      (PiLp.norm_apply_le _ t).trans ((norm_le_norm_add_norm_sub' _ _).trans (add_le_add n₂ n₁))
    generalize rad * (vectors w.2).turned h.1 t / 2 ^ 112 = G at b ⊢
    have c : |(G : ℝ)| ≤ 25 * 2 ^ 80 := by
      have b' : |(2 ^ 80 : ℝ)⁻¹ * G| ≤ _ := b
      rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)] at b'
      exact b'.trans (by norm_num)
    exact_mod_cast c
  refine ⟨rad, _, (PMF.mem_support_bind_iff ..).2 ⟨rad, m, (PMF.mem_support_bind_iff ..).2 ⟨y, mem_given ((PMF.mem_support_bind_iff ..).2
    ⟨0, zero_sampled row ramp, ?_⟩) (by simpa [images] using good), (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
  rw [PMF.mem_support_iff, indep_apply]
  exact prod_ne_zero_iff.2 fun i _ => mem_rounded (centre_small D0 hx hg i) (hy i)
end Pingo.Honest.Keyed.Coded
