import Glaze.Committees.Proof.Rows.Sampled
import Glaze.Committees.Proof.Core.Join
/-! # The figures under Theorem 1, and the core in numbers -/
noncomputable section
set_option exponentiation.threshold 7000
namespace Glaze.Committees
open Real Common Ogive
open Ogive.Ints hiding lines tables line_of plain kit_pow Roomy roomy Read Figures
open Rime.Constants (ec)

/-- The cost of the stakes, and a lower bound on the floor times 2^127. -/
def cost (α Ω : ℕ) : ℚ := 12221 / 10000 * Ω / (64 * α)
def room (r : Line) : ℚ := if r.N = 5 ∧ r.ρ.dist = .uniform then 3482 / 1000 else 49245 / 10000
theorem roomy : ∀ x ∈ lines, 147001 / 10000000 + cost x.1.α x.2.omega ≤ 693147 / 1000000 * (x.1.lost / 1000 - 204 * (1 / x.1.α + 1 / 2 ^ 14)) ∧
    cost x.1.α x.2.omega ≤ 1 ∧ 100741 / 100000 * (1 / 2 + (1 / (1 - (127001 / 10000000 + cost x.1.α x.2.omega + 8803 / (100 * x.1.α)) / 256)) ^ 256) ≤ room x.1 := by
  decide +kernel
theorem room_le (r : Line) : (room r : ℝ) / 2 ^ 127 ≤ r.floor := by
  have step {c y : ℝ} {k : ℕ} (c0 : 0 ≤ c) (h : c ^ 10 ≤ 2 ^ k) (e : y = k / 10 - (127 : ℕ)) : c / 2 ^ 127 ≤ 2 ^ y := by
    rw [e, rpow_sub two_pos, rpow_natCast]
    gcongr
    rwa [← pow_le_pow_iff_left₀ c0 (by positivity) (show 10 ≠ 0 by norm_num), ← rpow_natCast (2 ^ _), ← rpow_mul zero_le_two, Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num), rpow_natCast]
  unfold room Line.floor
  split_ifs
  · exact step (k := 18) (by norm_num) (by norm_num) (by norm_num)
  · exact step (k := 23) (by norm_num) (by norm_num) (by norm_num)
theorem kit_pow {m : ℕ} (hm : (m : ℝ) ≤ 2 ^ 70) : ((1 + 2 ^ (-76.3 : ℝ)) * ec ^ 6) ^ m ≤ exp 0.0127 := by
  have e1 := one_le_ec
  have a : (2 : ℝ) ^ (0.7 : ℝ) ≤ 1.6246 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (show 10 ≠ 0 by norm_num), ← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  have b : (2 : ℝ) ^ (-76.3 : ℝ) ≤ 1.6246 / 2 ^ 77 := by
    rw [show (-76.3 : ℝ) = 0.7 - (77 : ℕ) by norm_num, rpow_sub two_pos, rpow_natCast]; gcongr
  have c : 1 + (2 : ℝ) ^ (-76.3 : ℝ) ≤ exp (1.6246 / 2 ^ 77) := by linarith [add_one_le_exp (1.6246 / 2 ^ 77 : ℝ)]
  have d : ec ≤ exp (1 / 2 ^ 108) := by linarith [add_one_le_exp (1 / 2 ^ 108 : ℝ), Rime.Num.ec_near]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul c (pow_le_pow_left₀ (by linarith) d 6) (by positivity) (exp_pos _).le) m).trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_nat_mul]
  exact exp_le_exp.2 ((mul_le_mul_of_nonneg_right hm (by positivity)).trans (by norm_num))
theorem figured : Figures := by
  intro r h Qa hq F
  obtain ⟨t, ht, f⟩ := line_of h
  obtain ⟨lost, w1, low⟩ := roomy _ ht
  rw [← Rat.cast_le (K := ℝ)] at lost w1 low
  have α1 : (88 : ℝ) ≤ r.α := by exact_mod_cast (sized r h).1.2.2
  have e1 := one_le_ec
  have q' : (Qa : ℝ) ≤ 2 ^ 70 := by exact_mod_cast hq
  have q0 : (0 : ℝ) ≤ Qa := Nat.cast_nonneg _
  have o0 : 0 ≤ r.ρ.omega r.α r.cut := le_trans (by positivity) f.weights.2.le
  have st := stake_pow (α := r.α) o0 f.omega (by linarith) q0 one_pos (by linarith)
  obtain ⟨d0, d1⟩ := ec_pow (n := 2 * Qa) (by push_cast; linarith)
  have hw : ((cost r.α t.omega : ℚ) : ℝ) = 12221 / 10000 * t.omega / (64 * r.α) / 1 := by unfold cost; push_cast; ring
  rw [← hw] at st
  have w0 : (0 : ℝ) ≤ (cost r.α t.omega : ℚ) := by rw [hw]; positivity
  push_cast at lost w1 low
  generalize ((cost r.α t.omega : ℚ) : ℝ) = w at *
  have z0 : 0 < 1 / (r.α : ℝ) := by positivity
  have z1 : 1 / (r.α : ℝ) ≤ 1 / 88 := one_div_le_one_div_of_le (by norm_num) α1
  have F0 : 0 ≤ F := by simp only [F, errors]; positivity
  have inner {x : ℝ} (x0 : 0 ≤ x) : F * (ec ^ (2 * Qa) * x) ^ (1 - 1 / r.α : ℝ) ≤ exp (0.0127001 + w) * x ^ (1 - 1 / r.α : ℝ) := by
    refine (mul_le_mul (mul_le_mul (kit_pow q') st (by positivity) (exp_pos _).le) ((mul_rpow_le d0 x0 (by linarith)).trans
      (mul_le_mul_of_nonneg_right (d1.trans (by linarith [add_one_le_exp (1 / 2 ^ 35 : ℝ)] : _ ≤ exp (1 / 2 ^ 35))) (rpow_nonneg x0 _)))
      (by positivity) (by positivity)).trans ?_
    rw [← mul_assoc, ← exp_add, ← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by norm_num; linarith)) (rpow_nonneg x0 _)
  refine ⟨?_, fun x hx => ?_⟩
  · have a : (Qa / 2 ^ 197 : ℝ) ^ (1 - 1 / r.α : ℝ) ≤ 1 / 2 ^ 127 * exp (8803 / (100 * r.α)) := by
      refine (rpow_le_rpow (y := 1 / 2 ^ 127) (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith) (by linarith)).trans ?_
      rw [rpow_sub (by positivity), rpow_one, div_eq_mul_inv _ (_ ^ _), one_div (2 ^ 127 : ℝ), inv_rpow (by positivity), inv_inv, rpow_def_of_pos (by positivity), log_pow]
      gcongr
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := log_two_lt_d9
      push_cast; nlinarith
    have y1 : 8803 / (100 * (r.α : ℝ)) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have b := exp_le_pow (x := 0.0127001 + w + 8803 / (100 * r.α)) (y := 127001 / 10000000 + w + 8803 / (100 * r.α)) (by norm_num) (by positivity) (by linarith) le_rfl
    generalize (1 / (1 - (127001 / 10000000 + w + 8803 / (100 * (r.α : ℝ))) / 256)) ^ 256 = B at b low
    have B1 : 1 ≤ B := (one_le_exp (by positivity)).trans b
    have c : 4 * Qa / 2 ^ 200 + F * (ec ^ (2 * Qa) * (Qa / 2 ^ 197)) ^ (1 - 1 / r.α : ℝ) ≤ (1 / 2 + B) / 2 ^ 127 := by
      have := (inner (x := Qa / 2 ^ 197) (by positivity)).trans (mul_le_mul_of_nonneg_left a (exp_pos _).le)
      rw [mul_left_comm, ← exp_add] at this
      have := this.trans (mul_le_mul_of_nonneg_left b (by positivity))
      linarith
    refine le_trans ?_ (room_le r)
    refine (mul_le_mul_of_nonneg_left (rpow_scaled 127 (by positivity) (.inr (by linarith)) c (by norm_num) (by norm_num)) (exp_pos _).le).trans ?_
    rw [mul_left_comm, ← exp_add]
    have e : exp (0.002 + 0.6932 * (127 : ℕ) * (1 / 2 ^ 14)) ≤ 1.00741 := exp_le_pow (y := 0.007374) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (mul_le_mul_of_nonneg_left e (by positivity)).trans ?_
    rw [div_mul_eq_mul_div]
    gcongr
    linarith
  · have x0 : 0 ≤ x := le_trans (by positivity) hx
    have two := (rpow_le_rpow (by positivity) (inner x0) (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 14)).trans
      (mul_rpow_le (one_le_exp (by positivity)) (rpow_nonneg x0 _) (by norm_num))
    rw [← rpow_mul x0] at two
    refine (mul_le_mul_of_nonneg_left (two.trans (mul_le_mul_of_nonneg_left (rpow_level hx (by nlinarith)) (exp_pos _).le)) (exp_pos _).le).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add, rpow_def_of_pos two_pos]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) x0
    have l := log_two_gt_d9
    have s : 1 - (1 - 1 / (r.α : ℝ)) * (1 - 1 / 2 ^ 14) ≤ 1 / r.α + 1 / 2 ^ 14 := by nlinarith
    have p : 0 ≤ r.lost / 1000 - 204 * (1 / (r.α : ℝ) + 1 / 2 ^ 14) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right (show 693147 / 1000000 ≤ log 2 by linarith) p]
theorem inNumbers : InNumbers := by
  intro r h Γ at' B calls x hx adv
  obtain ⟨near, loss⟩ := sampledNear.1 r h Γ at'
  obtain ⟨e, -, hq⟩ := at'
  have fit := (rowsFit r h).1
  obtain ⟨floor, level⟩ := figured r h Γ.Qa hq
  have level := level x hx
  refine (coreStep Γ r.test errors (e ▸ fit) near B _ calls).trans ?_
  have e1 := one_le_ec
  have x0 : 0 ≤ x := le_trans (by positivity) hx
  have α1 : (88 : ℝ) ≤ r.α := by exact_mod_cast (sized r h).1.2.2
  have z0 : 0 < 1 / (r.α : ℝ) := by positivity
  have z1 : 1 / (r.α : ℝ) ≤ 1 / 88 := one_div_le_one_div_of_le (by norm_num) α1
  have o0 : 0 ≤ r.ρ.omega r.α r.cut := le_trans (by positivity) fit.weights.2.le
  have Λ : exp (Three.Λs Γ errors) ≤ exp 0.002 := exp_le_exp.2 (loss.trans (sampledNear.2 _ hq 0 (by norm_num)).le)
  have q' : (Γ.Qa : ℝ) ≤ 2 ^ 70 := by exact_mod_cast hq
  have s0 : 0 ≤ ε₂ Γ (2 ^ 256) := by unfold ε₂; positivity
  have s1 : ε₂ Γ (2 ^ 256) ≤ 1 / 2 ^ (300 + 1) := by
    have : (Γ.Qa : ℝ) * ec * ((2 ^ 256 : ℕ) + 8 * Γ.Qa) ≤ 2 ^ 70 * 2 * 2 ^ 257 :=
      mul_le_mul (mul_le_mul q' (by linarith [ec_tight]) (by linarith) (by positivity)) (by push_cast; linarith) (by positivity) (by positivity)
    rw [ε₂, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
    rw [← pow_succ, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by norm_num)
  simp only [bound, coreTerm, Line.test, e, Three.εcut, ε₃] at adv ⊢
  generalize keyTerm _ B + targetTerm _ B = y at adv
  generalize hF : ((1 + errors.kit) * ec ^ 6) ^ Γ.Qa * (1 + 1.21 * (1.01 * r.ρ.omega r.α r.cut)) ^ (Γ.Qa / r.α : ℝ) = F at floor level ⊢
  have F0 : 0 ≤ F := by rw [← hF]; unfold errors; positivity
  have a : (ec ^ (2 * Γ.Qa) * (y + Γ.Qa / 2 ^ 197)) ^ (1 - 1 / r.α : ℝ) ≤
      (ec ^ (2 * Γ.Qa) * (Γ.Qa / 2 ^ 197)) ^ (1 - 1 / r.α : ℝ) + (ec ^ (2 * Γ.Qa) * x) ^ (1 - 1 / r.α : ℝ) :=
    (rpow_mono (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity) (by linarith) (by linarith)).trans
      (rpow_add_le_add_rpow (by positivity) (by positivity) (by linarith) (by linarith))
  have b := (mul_le_mul_of_nonneg_left a F0).trans_eq (mul_add ..)
  have u0 : 0 ≤ 4 * Γ.Qa / 2 ^ 200 + F * (ec ^ (2 * Γ.Qa) * (Γ.Qa / 2 ^ 197)) ^ (1 - 1 / r.α : ℝ) := by positivity
  have v0 : 0 ≤ F * (ec ^ (2 * Γ.Qa) * x) ^ (1 - 1 / r.α : ℝ) := by positivity
  have c := (rpow_mono (x := ε₂ Γ (2 ^ 256) + 4 * Γ.Qa / 2 ^ 200 + F * (ec ^ (2 * Γ.Qa) * (y + Γ.Qa / 2 ^ 197)) ^ (1 - 1 / r.α : ℝ))
    (p := 1 - 1 / 2 ^ 14) (by linarith) (add_nonneg s0 (add_nonneg u0 v0)) (by norm_num) (by norm_num)).trans
    ((rpow_add_le_add_rpow s0 (add_nonneg u0 v0) (by norm_num) (by norm_num)).trans (add_le_add (rpow_tiny 300 s0 s1 (by norm_num))
      (rpow_add_le_add_rpow u0 v0 (by norm_num) (by norm_num))))
  have d := mul_le_of (exp_pos _).le Λ c (by positivity)
  have g : exp 0.002 ≤ 2 := (Ints.exp_le_inv le_rfl (by norm_num) (by norm_num)).trans (by norm_num)
  have A : Three.εA + exp 0.002 * (1 / 2 ^ 300) ≤ 1 / 2 ^ 218 := by
    unfold Three.εA
    refine (add_le_add_right (mul_le_mul_of_nonneg_right g (by positivity)) _).trans (by norm_num)
  rw [mul_add (exp 0.002), mul_add (exp 0.002)] at d
  linarith
end Glaze.Committees
