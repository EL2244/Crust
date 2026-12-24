import Pingo.Squares.Proof.Rotation
import Pingo.Squares.Proof.Complete

/-! # The precision of the printed programs -/
noncomputable section
namespace Pingo.Squares
open Finset Coin Relation
open scoped RealInnerProductSpace

theorem floor_sq {a b : ℤ} (hb : 0 < b) : a ^ 2 ≤ 2 * b ^ 2 * (a / b) ^ 2 + 2 * b ^ 2 ∧ b ^ 2 * (a / b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h1 := Int.mul_ediv_add_emod a b
  have h2 := pow_le_pow_left₀ (Int.emod_nonneg a hb.ne') (Int.emod_lt_of_pos a hb).le 2
  generalize a / b = z, a % b = e at *
  subst h1
  constructor <;> nlinarith [sq_nonneg (b * z - e), sq_nonneg (b * z + 2 * e)]

theorem floor_vec {n : ℕ} (v : Fin n → ℤ) (k : ℕ) : ‖real (fun i => v i / 2 ^ k) - (2 ^ k : ℝ)⁻¹ • real v‖ ≤ √n := by
  refine (norm_le_card (s := univ) (c := 1) (ρ := fun i => ((v i / 2 ^ k : ℤ) : ℝ) - (2 ^ k : ℝ)⁻¹ * v i) zero_le_one
    fun i => ?_).trans_eq (by simp)
  have p : (0 : ℤ) < 2 ^ k := by positivity
  have h1 : ((v i / 2 ^ k : ℤ) : ℝ) * 2 ^ k ≤ v i := by exact_mod_cast Int.ediv_mul_le _ p.ne'
  have h2 : (v i : ℝ) ≤ ((v i / 2 ^ k : ℤ) + 1) * 2 ^ k := by exact_mod_cast (Int.lt_ediv_add_one_mul_self _ p).le
  have p' : (0 : ℝ) < 2 ^ k := by positivity
  rw [← le_div_iff₀ p'] at h1
  rw [← div_le_iff₀ p'] at h2
  rw [if_pos (mem_univ i), abs_le, inv_mul_eq_div]
  constructor <;> linarith

theorem root257 : √((257 : ℕ) : ℝ) ≤ 17 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

namespace Words
variable {w : Words} {r : Row} {P : Public} {T : Vectors} {q : ℕ → ℝ}

theorem pair_mem (h : w.Kept) (j : Fin 129) :
    w.s j.succ - w.s j.castSucc ≤ 2 ^ 34 * (w.scaled j (w.x j) ^ 2 + w.scaled j (w.y j) ^ 2) + 2 ^ 36 ∧
    2 ^ 32 * (w.scaled j (w.x j) ^ 2 + w.scaled j (w.y j) ^ 2) ≤ 8 * (w.s j.succ - w.s j.castSucc) + 2 ^ 34 := by
  have g0 : 0 ≤ w.s j.succ - w.s j.castSucc := sub_nonneg.2 (h.sorted.1 j.castSucc_lt_succ.le)
  have n0 : 0 ≤ w.x j ^ 2 + w.y j ^ 2 := by positivity
  have m1 : 1 ≤ isqrt (w.x j ^ 2 + w.y j ^ 2) := le_isqrt (by have := (h.ring j).1; omega)
  have m2 := isqrt_sq_le n0
  have m3 := lt_isqrt_succ_sq n0
  have r0 := isqrt_nonneg (w.s j.succ - w.s j.castSucc)
  have r1 := isqrt_sq_le g0
  have r2 := lt_isqrt_succ_sq g0
  unfold scaled
  generalize isqrt (w.x j ^ 2 + w.y j ^ 2) = m, isqrt (w.s j.succ - w.s j.castSucc) = ρ at *
  generalize w.s j.succ - w.s j.castSucc = G at *
  obtain ⟨a1, a2⟩ := floor_sq (a := w.x j * ρ) (b := m * 2 ^ 16) (by positivity)
  obtain ⟨b1, b2⟩ := floor_sq (a := w.y j * ρ) (b := m * 2 ^ 16) (by positivity)
  generalize w.x j * ρ / (m * 2 ^ 16) = u, w.y j * ρ / (m * 2 ^ 16) = v at *
  have p0 : 0 < m ^ 2 := by positivity
  have c1 : ρ ^ 2 ≤ 2 ^ 33 * (u ^ 2 + v ^ 2) + 2 ^ 34 := le_of_mul_le_mul_left (by
    have := mul_le_mul_of_nonneg_right m2 (sq_nonneg ρ)
    linarith) p0
  have c2 : 2 ^ 32 * (u ^ 2 + v ^ 2) ≤ 8 * ρ ^ 2 + 2 ^ 34 := le_of_mul_le_mul_left (by
    have := mul_le_mul_of_nonneg_right (show w.x j ^ 2 + w.y j ^ 2 ≤ 4 * m ^ 2 by nlinarith) (sq_nonneg ρ)
    linarith) p0
  constructor <;> nlinarith [sq_nonneg (ρ - 1)]

theorem sum_z (w : Words) : ∑ t, w.z t ^ 2 = ∑ j : Fin 128,
    (w.scaled j.castSucc (w.x j.castSucc) ^ 2 + w.scaled j.castSucc (w.y j.castSucc) ^ 2) + w.scaled 128 (w.x 128) ^ 2 := by
  rw [Fin.sum_univ_castSucc (n := 256), ← (finProdFinEquiv (m := 128) (n := 2)).sum_comp, Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => ?_) rfl
  have e (i : Fin 2) : (⟨(finProdFinEquiv (j, i)).castSucc / 2, by omega⟩ : Fin 129) = j.castSucc :=
    Fin.ext (by have := i.2; simp only [Fin.val_castSucc, finProdFinEquiv_apply_val]; omega)
  rw [Fin.sum_univ_two]
  simp only [z, e]
  rw [if_pos (by rw [Fin.val_castSucc, finProdFinEquiv_apply_val]; simp),
    if_neg (by rw [Fin.val_castSucc, finProdFinEquiv_apply_val]; simp)]

theorem z_mem (h : w.Kept) : 2 ^ 156 ≤ ∑ t, w.z t ^ 2 ∧ ∑ t, w.z t ^ 2 ≤ 2 ^ 164 := by
  obtain ⟨-, s0, s1, s2⟩ := h.sorted
  have tele : ∑ j : Fin 128, (w.s j.castSucc.succ - w.s j.castSucc.castSucc) = w.s 128 - w.s 0 := by
    have := Fin.sum_univ_succ (n := 128) fun j => w.s j.castSucc
    rw [Fin.sum_univ_castSucc] at this
    rw [sum_sub_distrib]
    exact sub_eq_sub_iff_add_eq_add.2 ((add_comm _ _).trans (this.symm.trans (add_comm _ _)))
  have lo := sum_le_sum fun (j : Fin 128) (_ : j ∈ univ) => (pair_mem h j.castSucc).1
  have hi := sum_le_sum fun (j : Fin 128) (_ : j ∈ univ) => (pair_mem h j.castSucc).2
  rw [sum_add_distrib (g := fun _ => _), ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at lo hi
  rw [tele] at lo
  rw [← mul_sum, tele] at hi
  have l1 : 2 ^ 32 * (_ + _) ≤ 8 * (w.s 129 - w.s 128) + 2 ^ 34 := (pair_mem h 128).2
  have l2 := sq_nonneg (w.scaled 128 (w.x 128))
  have l3 := sq_nonneg (w.scaled 128 (w.y 128))
  rw [sum_z]
  omega

theorem hat_mem (h : w.Kept) : |‖real w.hat‖ - 2 ^ 80| ≤ 18 ∧ ∀ t, |w.hat t| ≤ 2 ^ 80 := by
  obtain ⟨q1, q2⟩ := z_mem h
  have hN0 : 0 ≤ (∑ i, w.z i ^ 2) * 2 ^ 32 := by omega
  have n1 := isqrt_sq_le hN0
  have n2 := lt_isqrt_succ_sq hN0
  have n3 : 2 ^ 94 ≤ isqrt ((∑ i, w.z i ^ 2) * 2 ^ 32) := le_isqrt (by omega)
  have n4 : isqrt ((∑ i, w.z i ^ 2) * 2 ^ 32) < 2 ^ 99 := isqrt_lt hN0 (by norm_num) (by omega)
  have n5 : ∀ t, 2 ^ 16 * |w.z t| ≤ isqrt ((∑ i, w.z i ^ 2) * 2 ^ 32) := fun t => le_isqrt (by
    have := sq_le_sum w.z t
    rw [mul_pow, sq_abs]; omega)
  have e : w.hat = fun t => w.z t * (2 ^ 192 / isqrt ((∑ i, w.z i ^ 2) * 2 ^ 32)) / 2 ^ 96 := rfl
  generalize isqrt ((∑ i, w.z i ^ 2) * 2 ^ 32) = N at *
  have i1 := Int.ediv_mul_le (2 ^ 192) (show N ≠ 0 by omega)
  have i2 := Int.lt_ediv_add_one_mul_self (2 ^ 192) (show 0 < N by omega)
  have i0 : 0 ≤ 2 ^ 192 / N := Int.ediv_nonneg (by norm_num) (by omega)
  generalize 2 ^ 192 / N = I at *
  have i3 : I ≤ 2 ^ 98 := by nlinarith
  refine ⟨?_, fun t => ?_⟩
  · have f := floor_vec (fun t => w.z t * I) 96
    rw [← e, show real (fun t => w.z t * I) = (I : ℝ) • real w.z by ext t; simp [real, mul_comm]] at f
    have f' := (abs_norm_sub_norm_le _ _).trans (f.trans root257)
    have I0 : (0 : ℝ) ≤ I := by exact_mod_cast i0
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg I0] at f'
    have L1 : (N : ℝ) ≤ 2 ^ 16 * ‖real w.z‖ := (abs_le_of_sq_le_sq' (by
      rw [mul_pow, norm_real_sq]; exact_mod_cast (by omega : N ^ 2 ≤ (2 ^ 16) ^ 2 * ∑ i, w.z i ^ 2)) (by positivity)).2
    have L2 : 2 ^ 16 * ‖real w.z‖ ≤ (N + 1 : ℤ) := (abs_le_of_sq_le_sq' (by
      rw [mul_pow, norm_real_sq]; exact_mod_cast (by omega : (2 ^ 16) ^ 2 * ∑ i, w.z i ^ 2 ≤ (N + 1) ^ 2))
      (by exact_mod_cast (by omega : 0 ≤ N + 1))).2
    have a1 := mul_le_mul_of_nonneg_left L1 I0
    have a2 := mul_le_mul_of_nonneg_left L2 I0
    have b1 : ((2 ^ 192 - 2 ^ 99 : ℤ) : ℝ) ≤ I * N := by exact_mod_cast (by linarith : 2 ^ 192 - 2 ^ 99 ≤ I * N)
    have b2 : (I : ℝ) * (N + 1 : ℤ) ≤ (2 ^ 192 + 2 ^ 98 : ℤ) := by exact_mod_cast (by linarith : I * (N + 1) ≤ 2 ^ 192 + 2 ^ 98)
    rw [abs_le] at f' ⊢
    norm_num at a1 a2 b1 b2 f' ⊢
    constructor <;> linarith [f'.1, f'.2]
  · have a1 : 2 ^ 16 * |w.z t * I| ≤ 2 ^ 192 := by
      rw [abs_mul, abs_of_nonneg i0]; nlinarith [mul_le_mul_of_nonneg_right (n5 t) i0]
    have a2 : |w.z t * I| ≤ 2 ^ 176 := by omega
    rw [e, abs_le] at *
    beta_reduce
    omega

theorem rho_mem (hq : Ceilings q) (h : w.Kept) :
    max 8 (if (w.draws r P T q).shell P = 0 then 0 else q ((w.draws r P T q).shell P - 1)) ≤ (w.draws r P T q).length ∧
    (w.draws r P T q).length ≤ q ((w.draws r P T q).shell P) ∧ (w.draws r P T q).length ≤ 24.02 := by
  have hl : (w.draws r P T q).shell P < 16 := (((w.draws r P T q).secrets 0).shell_mem P).1
  have e : (w.draws r P T q).length = ((lowEnd q ((w.draws r P T q).shell P) + (highEnd q ((w.draws r P T q).shell P) -
    lowEnd q ((w.draws r P T q).shell P)) * w.word / 2 ^ 128 : ℤ) : ℝ) / 2 ^ 112 := rfl
  rw [e]
  generalize (w.draws r P T q).shell P = l at *
  have up : ∀ k < 16, 2 ^ 12 * q k ≤ Scores.ends k := fun k hk => by
    have := Int.le_ceil (2 ^ 12 * q k); rw [hq k hk] at this; exact_mod_cast this
  have dn : ∀ k < 16, (Scores.ends k : ℝ) - 1 ≤ 2 ^ 12 * q k := fun k hk => by
    have := Int.ceil_lt_add_one (2 ^ 12 * q k); rw [hq k hk] at this; push_cast at this; linarith
  have fig : ∀ k < 16, 63636 ≤ Scores.ends k ∧ Scores.ends k ≤ 98377 ∧ (k ≠ 0 → Scores.ends (k - 1) + 2 ≤ Scores.ends k) := by
    decide +kernel
  obtain ⟨f1, f2, f3⟩ := fig l hl
  have g1 : (63636 : ℝ) ≤ Scores.ends l := by exact_mod_cast f1
  have g2 : (Scores.ends l : ℝ) ≤ 98377 := by exact_mod_cast f2
  have lo : 2 ^ 112 * max 8 (if l = 0 then 0 else q (l - 1)) ≤ lowEnd q l ∧ lowEnd q l ≤ highEnd q l := by
    unfold lowEnd highEnd
    split_ifs with h0
    · exact ⟨by norm_num, Int.le_floor.2 (by have := dn l hl; push_cast; linarith)⟩
    · have a1 := dn (l - 1) (by omega)
      have a2 : (63636 : ℝ) ≤ Scores.ends (l - 1) := by exact_mod_cast (fig _ (by omega)).1
      have a3 : (Scores.ends (l - 1) : ℝ) + 2 ≤ Scores.ends l := by exact_mod_cast f3 h0
      refine ⟨by rw [max_eq_right (by linarith)]; exact Int.le_ceil _, Int.le_floor.2 ?_⟩
      have := Int.ceil_lt_add_one (2 ^ 112 * q (l - 1))
      linarith [up (l - 1) (by omega), dn l hl]
  have hi : (highEnd q l : ℝ) ≤ 2 ^ 112 * q l := Int.floor_le _
  have w1 := mul_nonneg (sub_nonneg.2 lo.2) h.word.1
  have w2 := mul_le_mul_of_nonneg_left h.word.2.le (sub_nonneg.2 lo.2)
  have b1 : (lowEnd q l : ℝ) ≤ (lowEnd q l + (highEnd q l - lowEnd q l) * w.word / 2 ^ 128 : ℤ) := Int.cast_le.2 (by omega)
  have b2 : ((lowEnd q l + (highEnd q l - lowEnd q l) * w.word / 2 ^ 128 : ℤ) : ℝ) ≤ highEnd q l := Int.cast_le.2 (by omega)
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  exact ⟨by linarith [lo.1], by linarith, by linarith [up l hl]⟩
end Words

theorem accurate_proof : Accurate := by
  intro r P T q w hq hv h room
  obtain ⟨u1, u2⟩ := Words.hat_mem h
  obtain ⟨l1, l2, l3⟩ := Words.rho_mem (r := r) (P := P) (T := T) hq h
  set d := w.draws r P T q
  have l0 : 0 ≤ d.length := le_trans (by norm_num) ((le_max_left _ _).trans l1)
  have nu : ‖d.unit‖ = (2 ^ 80)⁻¹ * ‖real w.hat‖ := by rw [Draws.unit, norm_smul, Real.norm_of_nonneg (by positivity)]; rfl
  have latent : ‖d.g - d.length • T.turn d.unit‖ ≤ 2⁻¹ ^ 60 := by
    have f := (floor_vec (fun t => w.rho P q * T.turned w.hat t) 112).trans root257
    have e1 : (2 ^ 112 : ℝ)⁻¹ • real (fun t => w.rho P q * T.turned w.hat t) = d.length • real (T.turned w.hat) := by
      ext t; show (2 ^ 112 : ℝ)⁻¹ * ((w.rho P q * T.turned w.hat t : ℤ) : ℝ) = w.rho P q / 2 ^ 112 * (T.turned w.hat t : ℝ)
      push_cast; ring
    have e2 : d.g - d.length • T.turn d.unit = (2 ^ 80 : ℝ)⁻¹ • ((real (w.g P T q) - d.length • real (T.turned w.hat)) +
        d.length • (real (T.turned w.hat) - T.turn (real w.hat))) := by
      rw [Draws.unit, map_smul, smul_sub d.length, sub_add_sub_cancel, smul_sub, smul_comm d.length,
        show d.g = (2 ^ 80 : ℝ)⁻¹ • real (w.g P T q) from rfl, show d.hat = w.hat from rfl]
    rw [e1] at f
    rw [e2, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add f ?_)) (by positivity)).trans
      (show _ * (17 + 24.02 * 2570) ≤ _ by norm_num)
    rw [norm_smul, Real.norm_of_nonneg l0]
    exact mul_le_mul l3 (T.turned_near hv w.hat) (norm_nonneg _) (by norm_num)
  rw [abs_le] at u1
  refine ⟨⟨?_, fun t => ?_⟩, latent, ?_, le_trans (sub_le_self _ (by positivity)) l1, l2.trans (le_add_of_nonneg_right (by positivity))⟩
  · rw [nu, abs_le]; norm_num at u1 ⊢; constructor <;> linarith [u1.1, u1.2]
  · show |(2 ^ 80 : ℝ)⁻¹ * w.hat t| ≤ 1
    rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
    exact_mod_cast u2 t
  · have h0 := Scores.Proof.delta_pos
    have g1 : ‖d.g‖ ≤ 25 := by
      have := norm_add_le (d.g - d.length • T.turn d.unit) (d.length • T.turn d.unit)
      rw [sub_add_cancel, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg l0] at this
      have h3 := mul_le_mul l3 (show ‖d.unit‖ ≤ 1.001 by rw [nu]; norm_num at u1 ⊢; linarith [u1.2]) (norm_nonneg _) (by norm_num)
      norm_num at h3 latent ⊢; linarith
    have g2 : |(w.g P T q (Fin.last 256) : ℝ)| ≤ 25 * 2 ^ 80 := by
      have : |(2 ^ 80 : ℝ)⁻¹ * w.g P T q (Fin.last 256)| ≤ 25 := (PiLp.norm_apply_le d.g (Fin.last 256)).trans g1
      rwa [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm] at this
    obtain ⟨N, hN⟩ : ∃ N, N = r.Bt ^ 2 - ∑ k, w.kc P k ^ 2 := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, w.kc P k * w.g P T q k.castSucc := ⟨_, rfl⟩
    have N0 : 0 ≤ N * 2 ^ 128 := by omega
    have eθ : d.theta r P / delta = -(S + √N * w.g P T q (Fin.last 256)) / 2 ^ 94 - r.Bt ^ 2 * delta / 2 ^ 29 := by
      have : ⟪d.padded r P, d.g⟫ = (S + √N * w.g P T q (Fin.last 256)) / 2 ^ 80 := by
        simp only [inner_eq, Fin.sum_univ_castSucc (n := 256), Draws.padded, Fin.snoc_castSucc, Fin.snoc_last, hN, hS]
        push_cast
        rw [add_div, sum_div]
        exact congrArg₂ (· + ·) (sum_congr rfl fun k _ => (mul_left_comm _ _ _).trans (inv_mul_eq_div _ _))
          ((mul_left_comm _ _ _).trans (inv_mul_eq_div _ _))
      rw [Draws.theta, real_inner_smul_left, this, dev_eq]
      unfold varpi; field_simp
    have r1 : |(isqrt (N * 2 ^ 128) : ℝ) - 2 ^ 64 * √N| ≤ 1 := by
      have e : 2 ^ 64 * √(N : ℝ) = √((N * 2 ^ 128 : ℤ) : ℝ) := by
        rw [Int.cast_mul, Real.sqrt_mul' _ (by positivity), mul_comm, show ((2 ^ 128 : ℤ) : ℝ) = (2 ^ 64) ^ 2 by norm_num,
          Real.sqrt_sq (by positivity)]
      have a1 : (isqrt (N * 2 ^ 128) : ℝ) ≤ √((N * 2 ^ 128 : ℤ) : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast isqrt_sq_le N0)
      have a2 : √((N * 2 ^ 128 : ℤ) : ℝ) ≤ isqrt (N * 2 ^ 128) + 1 := Real.sqrt_le_iff.2
        ⟨by exact_mod_cast (by have := isqrt_nonneg (N * 2 ^ 128); omega : 0 ≤ isqrt (N * 2 ^ 128) + 1),
          by exact_mod_cast (lt_isqrt_succ_sq N0).le⟩
      rw [e, abs_le]; constructor <;> linarith
    have r2 := mul_le_mul r1 g2 (abs_nonneg _) zero_le_one
    rw [← abs_mul, sub_mul, abs_le] at r2
    have r3 := abs_sub_round (2 ^ 51 * (r.Bt : ℝ) ^ 2 * delta)
    rw [abs_le] at r3
    have eX : d.X = -((S * 2 ^ 64 + isqrt (N * 2 ^ 128) * w.g P T q (Fin.last 256)) / 2 ^ 78) -
      round (2 ^ 51 * (r.Bt : ℝ) ^ 2 * delta) := by rw [hN, hS, show d.X = w.X r P T q from rfl, Words.X]
    generalize round (2 ^ 51 * (r.Bt : ℝ) ^ 2 * delta) = R, isqrt (N * 2 ^ 128) = I, w.g P T q (Fin.last 256) = G at *
    have x1 : ((2 ^ 78 * d.X : ℤ) : ℝ) ≤ (-(S * 2 ^ 64 + I * G) + 2 ^ 78 - 2 ^ 78 * R : ℤ) := Int.cast_le.2 (by omega)
    have x2 : ((-(S * 2 ^ 64 + I * G) - 2 ^ 78 * R : ℤ) : ℝ) ≤ (2 ^ 78 * d.X : ℤ) := Int.cast_le.2 (by omega)
    push_cast at x1 x2
    rw [eθ, abs_le]
    norm_num at r2 r3 ⊢
    constructor <;> linarith [r2.1, r2.2, r3.1, r3.2]

theorem printed_proof : Printed := fun r P T q w known hr hq hl hv hm hσ h room hk sent =>
  complete_proof r P (w.draws r P T q) T.turn q known hr hq (hm ▸ (matrixNear_proof T hl hv).2)
    (accurate_proof r P T q w hq hv h room) ⟨room, h.u, hσ, h.dither, sent⟩ hk

end Pingo.Squares
