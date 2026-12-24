import Pingo.Witness.Signs.Small
import Pingo.Programs.Main

/-! # Pingo: the program Direction can point along an axis, and there the test of Entries passes

The rounding of such a direction errs in one place alone, so the test passes for all other words. For each rotation some axis is turned to a vector that is
nearly orthogonal to the challenge and to the last axis, so the score is small. -/
noncomputable section
namespace Pingo.Honest.Keyed.Coded
open Classical Finset Function Common Toy Squares Pingo.Relation Aimed Pingo.Game
open Pingo.Coin (Row rows delta varpi)
open scoped RealInnerProductSpace

theorem printed_live [Nonempty Scores.KeptWords] : ∃ w, ¬ Scores.printed.void w := by
  by_contra! all
  have := (MeasureTheory.measure_mono_ae (Scores.Twist.ae_kept.mono fun ω h (_ : ω ∈ Set.univ) =>
    all (0, ⟨Scores.Twist.stream ω, fun t => (h t).2⟩))).trans Scores.Twist.void_le
  exact (MeasureTheory.measure_univ.ge.trans this).not_gt (pow_lt_one₀ zero_le (by norm_num) (by norm_num))
/-- The place `2 j`. -/
def even (j : Fin 128) : Fin 257 := ⟨2 * j, by omega⟩
theorem axis_hat (j : Fin 128) : ∃ h ∈ Scores.hatLaw.support, ∀ t, t ≠ even j → h t = 0 := by
  let v : Fin 128 → ℤ := fun i => if i < j then 0 else 2 ^ 192 - 1
  have mono : Monotone v := fun a b e => by simp only [v]; split_ifs <;> omega
  have s (k : Fin 130) : (Fin.cons 0 (Fin.snoc (α := fun _ => ℤ) (v ∘ Tuple.sort v) (2 ^ 192)) : Fin 130 → ℤ) k =
      if k.val ≤ j then 0 else if k.val = 129 then 2 ^ 192 else 2 ^ 192 - 1 := by
    rw [Tuple.sort_eq_refl_iff_monotone.2 mono]
    refine Fin.cases (by simp) (fun k => Fin.lastCases ?_ (fun k => ?_) k) k
    · rw [Fin.cons_succ, Fin.snoc_last, if_neg (by simp; omega), if_pos (by simp)]
    · have := k.2
      simp only [Fin.cons_succ, Fin.snoc_castSucc, Equiv.coe_refl, comp_id, v, Fin.val_succ, Fin.val_castSucc, Fin.lt_def]
      split_ifs <;> omega
  refine ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨v, Keyed.mem_given (mem_each.2 fun i => mem_bits.2 (by simp only [v]; split_ifs <;> omega))
    ⟨j, by simp only [v, lt_irrefl, if_false]; omega⟩, (PMF.mem_support_bind_iff ..).2 ⟨fun _ => (2 ^ 103, 0), mem_each.2 fun _ =>
      Keyed.mem_given ((PMF.mem_support_bind_iff ..).2 ⟨2 ^ 104 + 2 ^ 103, mem_bits.2 (by norm_num), (PMF.mem_support_bind_iff ..).2
        ⟨2 ^ 104, mem_bits.2 (by norm_num), (PMF.mem_support_pure_iff ..).2 (by norm_num)⟩⟩) (by norm_num),
      (PMF.mem_support_pure_iff ..).2 rfl⟩⟩, fun t ht => ?_⟩
  have := t.2
  have : t.val ≠ 2 * j := fun e => ht (Fin.ext e)
  rw [Words.hat, Words.z, Words.scaled]
  simp only [s, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | (rw [show ∀ a b c d : ℤ, a / b = 0 → a / b * c / d = 0 from fun _ _ _ _ e => by simp [e]]; decide +kernel)
/-- The rotation sends the axis `t` to a vector that is nearly orthogonal to the challenge and to the last axis. -/
def Apart (O : Turn) (t : Fin 257) : Prop :=
  (∑ k : Fin 256, (challenge k : ℝ) * O (EuclideanSpace.single t 1) k.castSucc) ^ 2 / 49 + O (EuclideanSpace.single t 1) (Fin.last 256) ^ 2 ≤ 1 / 64
theorem apart (O : Turn) : ∃ j, Apart O (even j) := by
  have part (x : Glaze.Vec 257) : ∑ j, ⟪x, O (EuclideanSpace.single (even j) 1)⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← O.symm.norm_map, EuclideanSpace.real_norm_sq_eq, ← sum_image (s := univ) (g := even)
      (f := fun t => ⟪x, O (EuclideanSpace.single t 1)⟫ ^ 2) fun a _ b _ e => Fin.ext (by have := congrArg Fin.val e; simp [even] at this; omega)]
    refine (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans_eq (sum_congr rfl fun t _ => ?_)
    rw [← O.symm.inner_map_map, O.symm_apply_apply, EuclideanSpace.inner_single_right]; simp
  let c : Glaze.Vec 257 := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun k : Fin 256 => (challenge k : ℝ)) 0)
  have a := part c
  have b := part (EuclideanSpace.single (Fin.last 256) 1)
  have c49 : ∑ k, (challenge k : ℝ) ^ 2 = 49 := by exact_mod_cast fit.1
  have n : ‖c‖ ^ 2 = 49 := by
    simp only [c, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc (n := 256), Fin.snoc_castSucc, Fin.snoc_last, c49]; norm_num
  simp only [inner_eq, c, Fin.sum_univ_castSucc (n := 256), Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero] at a
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.norm_single, norm_one, one_pow] at b
  by_contra! k
  have := sum_lt_sum_of_nonempty univ_nonempty fun j _ => not_le.1 (k j)
  rw [sum_const, sum_add_distrib, ← sum_div, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [n] at a
  rw [Nat.cast_ofNat] at this
  linarith

variable {r : Row} {P : Relation.Public} {O : Turn} {d : Squares.Draws} {n : ℤ} {t : Fin 257}
theorem axis_passes (hr : r ∈ rows) (nr : Near Squares.close P.matrix O) (h : d.Core r P O (Scores.reach 257) n) (one : ∀ s, s ≠ t → d.hat s = 0)
    (w) : (d.withScore n (Squares.rounded d.hat w)).Passes r P := by
  have near := (tail_proof d.hat).2 w
  have e : ‖real (Squares.rounded d.hat w) - (2 ^ 67 : ℝ)⁻¹ • real d.hat‖ ≤ 7.47 + √257 / 2 ^ 32 := by
    refine le_trans (abs_le_of_sq_le_sq' ?_ (by norm_num : (0 : ℝ) ≤ 2)).2 (le_add_of_le_of_nonneg (by norm_num) (by positivity))
    rw [EuclideanSpace.real_norm_sq_eq, sum_eq_single t (fun s _ hs => ?_) (by simp)]
    · simp only [real, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
      exact sq_le_sq' (by have := abs_lt.1 (near t); norm_num at this ⊢; linarith [this.1]) (by have := abs_lt.1 (near t); norm_num at this ⊢; linarith [this.2])
    · have := (w s).2
      have : Squares.rounded d.hat w s = 0 := by rw [Squares.rounded, one s hs]; omega
      simp [real, this, one s hs]
  have k (x : Glaze.Vec 257) := (abs_real_inner_le_norm x _).trans ((mul_le_mul_of_nonneg_left e (norm_nonneg x)).trans_eq (mul_comm ..))
  exact h.passes (allTuned r hr) Scores.Proof.ends' nr near (k _) (k _)
theorem small_real {δ n y B b : ℝ} (d : 0.0027 < δ) (e : B = b * δ / 2 ^ 14) (b0 : 0 ≤ b) (B1 : B ≤ 0.17)
    (s : |n - (-y - B ^ 2 / 2) / δ| ≤ 1.001) (t : |y| ≤ B * 1.943) : 16384000 * |n| ≤ 1943 * b + 7 * 16384000 := by
  have d0 : 0 < δ := by linarith
  have B0 : 0 ≤ B := by rw [e]; positivity
  have a : |(-y - B ^ 2 / 2) / δ| ≤ b * 1.943 / 2 ^ 14 + 5.4 := by
    rw [abs_div, abs_of_pos d0, div_le_iff₀ d0, abs_le]
    rw [abs_le] at t
    have : B * 1.943 = b * 1.943 / 2 ^ 14 * δ := by rw [e]; ring
    constructor <;> nlinarith [t.1, t.2]
  have := abs_sub_abs_le_abs_sub n ((-y - B ^ 2 / 2) / δ)
  linarith
theorem axis_score (hr : r ∈ rows) (h : d.Core r P O (Scores.reach 257) n) (one : ∀ s, s ≠ t → d.hat s = 0) (ap : Apart O t)
    (hc : P.c = challenge) {x : Part} (κ : d.kappa = x.kappa) (hκ : Level x) (sh : d.shell P = 0) :
    16384000 * |n| ≤ 1943 * r.Bt + 7 * 16384000 := by
  have ϖ := Squares.varpi_pos
  have B0 : (0 : ℝ) ≤ r.Bt := Nat.cast_nonneg _
  have kc (k : Fin 256) : (d.kc P k : ℝ) = challenge k * x.kappa 0 := by rw [Draws.kc, hc, κ, hκ.spin]; push_cast; rfl
  have c49 : ∑ k, (challenge k : ℝ) ^ 2 = 49 := by exact_mod_cast fit.1
  have sq : ∑ k, (d.kc P k : ℝ) ^ 2 = 49 * (x.kappa 0 : ℝ) ^ 2 := by simp only [kc, mul_pow, ← sum_mul, c49]
  have room : 0 ≤ (r.Bt : ℝ) ^ 2 - ∑ k, (d.kc P k : ℝ) ^ 2 := sub_nonneg.2 (by exact_mod_cast h.room)
  have pad := Real.sq_sqrt room
  have nk : ‖d.padded r P‖ = r.Bt := by
    rw [← pow_left_inj₀ (norm_nonneg _) B0 two_ne_zero]
    simp only [Draws.padded, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc (n := 256), Fin.snoc_castSucc, Fin.snoc_last, pad]
    exact add_sub_cancel ..
  have ax : |⟪d.padded r P, O (EuclideanSpace.single t 1)⟫| ≤ r.Bt / 8 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    simp only [inner_eq, Draws.padded, Fin.sum_univ_castSucc (n := 256), Fin.snoc_castSucc, Fin.snoc_last]
    rw [Apart] at ap
    rw [sum_congr rfl fun k _ => by rw [kc, mul_right_comm], ← sum_mul]
    rw [sq] at pad ⊢
    generalize ∑ k : Fin 256, (challenge k : ℝ) * O (EuclideanSpace.single t 1) k.castSucc = p at *
    generalize O (EuclideanSpace.single t 1) (Fin.last 256) = q at *
    generalize √((r.Bt : ℝ) ^ 2 - 49 * (x.kappa 0 : ℝ) ^ 2) = s at *
    nlinarith [sq_nonneg (p / 7 * s - 7 * x.kappa 0 * q), sq_nonneg (r.Bt : ℝ)]
  have unit : d.unit = d.unit t • EuclideanSpace.single t 1 := by
    ext s; by_cases e : s = t
    · simp [e]
    · simp [Draws.unit, real, one s e, e]
  have len : |d.length| ≤ 15.54 := by
    have a := Int.le_ceil (2 ^ 12 * Scores.reach 257 0)
    rw [Scores.Proof.ends' 0 (by norm_num), show Scores.ends 0 = 63636 from rfl] at a
    have b := h.radius
    rw [sh, if_pos rfl] at b
    push_cast at a
    norm_num at b
    rw [abs_le]; constructor <;> linarith [b.1, b.2]
  have y : |⟪d.padded r P, d.g⟫| ≤ r.Bt * 1.943 := by
    have a := (abs_real_inner_le_norm (d.padded r P) _).trans (mul_le_mul nk.le h.latent (norm_nonneg _) B0)
    have b : |⟪d.padded r P, d.length • O d.unit⟫| ≤ 15.54 * (1 * (r.Bt / 8)) := by
      rw [unit, map_smul, inner_smul_right, inner_smul_right, abs_mul, abs_mul]
      exact mul_le_mul len (mul_le_mul (h.unit.2 t) ax (abs_nonneg _) zero_le_one) (by positivity) (by norm_num)
    rw [inner_sub_right] at a
    have := abs_sub_abs_le_abs_sub ⟪d.padded r P, d.g⟫ ⟪d.padded r P, d.length • O d.unit⟫
    norm_num at a b ⊢
    linarith
  have := small_real (lt_trans (by norm_num) Scores.Proof.delta_mem.1) (by rw [dev, varpi]; field_simp) B0 (allTuned r hr).deviation h.score
    (y := ⟪varpi⁻¹ • d.padded r P, d.g⟫) (by
      rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.2 ϖ), dev, div_mul_eq_mul_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right y ϖ.le)
  exact_mod_cast this
end Pingo.Honest.Keyed.Coded
