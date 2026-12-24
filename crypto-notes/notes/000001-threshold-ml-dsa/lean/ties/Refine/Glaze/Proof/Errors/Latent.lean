import Refine.Glaze.Statement.Parts.Errors
import Refine.Glaze.Proof.Parts.Latent
import Refine.Glaze.Proof.Parts.Units
import Refine.Glaze.Proof.Pins.Shells
import Refine.Glaze.Proof.KeyCheck.Roots
import Glaze.Proof.KeyCheck
/-! # The errors of latent and score -/
noncomputable section
namespace Refine.Glaze.Errors
open Aeneas Aeneas.Std Rust glaze Classical Matrix Finset
open Fips204 (R)
open Mldsa (intProduct par)
open _root_.Glaze (Elt times value Checked avg)
open _root_.Glaze.Proof
open Rotation (Space vec)
open Nonce (Rest KeyIn Drawn real exactW centres)

theorem entries_le (x : Space) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, |x i| ≤ c) : ‖x‖ ≤ 16.032 * c := by
  have := Rotation.norm_sq_le x (c ^ 2) fun i => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (this.trans ?_)
  nlinarith [sq_nonneg c]
theorem unit_near (a b : Space) (ha : a ≠ 0) (hb : b ≠ 0) : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖a‖ := by
  have pa := norm_pos_iff.2 ha
  have pb := norm_pos_iff.2 hb
  rw [show ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b by rw [smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 pa),
    show ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) by field_simp, abs_div, abs_of_pos (mul_pos pa pb)]
  have := abs_norm_sub_norm_le b a
  rw [norm_sub_rev] at this
  rw [show |‖b‖ - ‖a‖| / (‖a‖ * ‖b‖) * ‖b‖ = |‖b‖ - ‖a‖| / ‖a‖ by field_simp, inv_mul_eq_div, ← add_div]
  gcongr
  linarith
theorem radius_top (s f i) (hs : s < 63) : (Normal.radius s f i : ℝ) / 2 ^ 64 ≤ 23.598 := by
  have a := (shelled s hs f i).2.1
  have b : (nats tables.HIGH.val)[s]! ≤ 24163 := by
    clear a; revert s; unfold tables.HIGH; decide +kernel
  have : Normal.radius s f i ≤ 24163 * 2 ^ 54 + 2 ^ 53 := by omega
  have : (Normal.radius s f i : ℝ) ≤ 24163 * 2 ^ 54 + 2 ^ 53 := by exact_mod_cast this
  rw [div_le_iff₀ (by positivity)]; linarith
variable {z : List ℤ} {r : Rot} {y : Latent}
theorem From.size (h : From z r y) : 6 ≤ ‖held z‖ ∧ ‖held z‖ = √(sq z) / 2 ^ 80 := by
  have e : ‖held z‖ = √(sq z) / 2 ^ 80 := by
    rw [held, norm_smul, ← Rotation.norm_list z h.1, Real.sqrt_sq (norm_nonneg _), Real.norm_of_nonneg (by positivity)]; ring
  have : (6 * 2 ^ 80 : ℝ) ≤ √(sq z) := Real.le_sqrt_of_sq_le (by exact_mod_cast h.2.2.1)
  exact ⟨by rw [e, le_div_iff₀ (by positivity)]; exact this, e⟩
theorem From.range (h : From z r y) : ranges.latent y ∧ 0 ≤ (y.rho : ℝ) / 2 ^ 64 ∧ (y.rho : ℝ) / 2 ^ 64 ≤ 23.598 ∧
    ‖held y.g - ideal r (y.rho / 2 ^ 64) (held z)‖ ≤ 33500 / 2 ^ 80 := by
  obtain ⟨big, sz⟩ := h.size
  obtain ⟨hl, hz, hb, hr, x, s, f, i, ex, rfl⟩ := h
  have l : (Sample.direction z).length = 257 := by rw [direction_eq, List.length_map, hl]
  have q := direction_sq hl (normals_sq hl hz)
  let x' : Fixed := ⟨Sample.direction z, .replicate 257 0, x.j % 32, x.j' % 32⟩
  have hx : ranges.fixed x' := ⟨l, q, List.length_replicate, fun v hv => by rw [(List.mem_replicate.1 hv).2]; norm_num,
    Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩
  have same : Sample.latent x s r f i = Sample.latent x' s r f i := by simp only [Sample.latent, Sample.shell, x', ex, Nat.mod_add_mod]
  rw [same]
  obtain ⟨range, each⟩ := drawsLatent.2 x' s r f i hx hr
  have top := radius_top (Sample.shell x'.j x'.j' s) f i shell_lt
  have r0 : (0 : ℝ) ≤ ((Sample.latent x' s r f i).1.rho : ℝ) / 2 ^ 64 := by have := range.2.1; positivity
  refine ⟨range, r0, top, ?_⟩
  have top : ((Sample.latent x' s r f i).1.rho : ℝ) / 2 ^ 64 ≤ 23.598 := top
  generalize (Sample.latent x' s r f i).1 = y at *
  generalize (y.rho : ℝ) / 2 ^ 64 = ρ at *
  have e1 := entries_le (held y.g - ρ • held (Rotation.apply r (Sample.direction z))) (1 / 2 ^ 81) (by positivity) fun t => by
    have := each t t.isLt
    simp only [held, Rotation.vec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_div_mul_eq_div]
    exact_mod_cast this
  have e2 : ‖held (Rotation.apply r (Sample.direction z)) - Rotation.exact r.vectors r.signs (held (Sample.direction z))‖ ≤ 1410 / 2 ^ 80 := by
    rw [held, held, map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [Rotation.apply_near r (Sample.direction z) hr l]
  have e3 := entries_le (held (Sample.direction z) - ‖held z‖⁻¹ • held z) (1 / 2 ^ 81 + 1 / 2 ^ 114) (by positivity) fun t => by
    have := directs z hl hz hb t t.isLt
    have p : 0 < √(sq z : ℝ) := by rw [sz, le_div_iff₀ (by positivity)] at big; linarith
    rw [sz]
    simp only [held, Rotation.vec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_div_mul_eq_div]
    rw [show (√(sq z : ℝ) / 2 ^ 80)⁻¹ * ((z[t.val]! : ℝ) / 2 ^ 80) = z[t.val]! / √(sq z : ℝ) by field_simp]
    exact_mod_cast this
  rw [← (Rotation.exact r.vectors r.signs).norm_map, map_sub] at e3
  rw [ideal]
  generalize Rotation.exact r.vectors r.signs (‖held z‖⁻¹ • held z) = u at *
  generalize Rotation.exact r.vectors r.signs (held _) = v at *
  generalize held (Rotation.apply _ _) = w at *
  rw [show held y.g - ρ • u = (held y.g - ρ • w) + ρ • ((w - v) + (v - u)) by rw [sub_add_sub_cancel, smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg r0]
  have := mul_le_mul top ((norm_add_le _ _).trans (add_le_add e2 e3)) (norm_nonneg _) (by norm_num)
  norm_num at this e1 ⊢
  linarith
theorem latents : Latents := by
  intro z r y h
  obtain ⟨-, r0, top, near⟩ := h.range
  refine ⟨near, fun rho z' ⟨a, b⟩ => ?_⟩
  have big := h.size.1
  have d := entries_le (z' - held z) _ (by positivity) b
  rw [norm_sub_rev] at d
  have z0 : held z ≠ 0 := fun e => by rw [e, norm_zero] at big; linarith
  have z1 : z' ≠ 0 := fun e => by rw [e, sub_zero] at d; norm_num at d; linarith
  have u := (unit_near _ _ z0 z1).trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left d (by norm_num)) (by norm_num) big)
  have one : ‖Rotation.exact r.vectors r.signs (‖z'‖⁻¹ • z')‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 z1)]
  rw [← (Rotation.exact r.vectors r.signs).norm_map, map_sub] at u
  rw [ideal] at near ⊢
  generalize Rotation.exact r.vectors r.signs (‖held z‖⁻¹ • held z) = v at *
  generalize Rotation.exact r.vectors r.signs (‖z'‖⁻¹ • z') = w at *
  generalize (y.rho : ℝ) / 2 ^ 64 = ρ at *
  constructor
  · rw [show held y.g - rho • w = (held y.g - ρ • v) + (ρ • (v - w) + (ρ - rho) • w) by rw [smul_sub, sub_smul]; abel]
    refine (norm_add_le _ _).trans ((add_le_add near (norm_add_le _ _)).trans ?_)
    rw [norm_smul, norm_smul, one, Real.norm_of_nonneg r0, Real.norm_eq_abs, abs_sub_comm]
    have := mul_le_mul top u (norm_nonneg _) (by norm_num)
    norm_num at this a ⊢
    linarith
  · rw [norm_smul, one, mul_one, Real.norm_eq_abs, abs_le]
    rw [abs_le] at a
    constructor <;> linarith [a.1, a.2]
theorem key_sq {d m : ℕ} (P : Glaze.Party d m) (h : ‖P.kc‖ ^ 2 ≤ P.len ^ 2) : ‖P.key‖ ^ 2 = P.len ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [Glaze.Party.key, Fin.snoc_castSucc, Fin.snoc_last]
  rw [← EuclideanSpace.real_norm_sq_eq, Glaze.Party.pad, Real.sq_sqrt (by linarith)]; ring
theorem scores : Scores := by
  intro n K S inverse b kappa u z r y rho z' hS hi h0 hb hk hl hs h e
  have a := padsAsModel n K S inverse b kappa u y hS hi h0 hb hk hl h.range.1 hs
  have g := ((latents z r y h).2 rho z' e).1
  have S0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have same : (WithLp.toLp 2 fun i : Fin 257 => ((y.g[i.val]! : ℤ) : ℝ) / 2 ^ 80) = held y.g := by
    ext i; simp only [held, Rotation.vec, PiLp.smul_apply, smul_eq_mul, one_div_mul_eq_div]
  erw [same] at a
  set P := K.party fun i => (u[i] : ℤ)
  have len : P.len = b / S := hl
  have kc : ‖P.kc‖ ^ 2 ≤ P.len ^ 2 := by
    have : K.kappa = real kappa S := funext hk
    rw [norm_kc_sq, this, len, show (fun i => ((u[i] : ℤ) : ℝ)) = real u 1 from funext fun i => (div_one _).symm,
      KeyCheck.real_product, KeyCheck.sq_real, mul_one, div_pow]
    gcongr
    exact_mod_cast hs
  have key : ‖P.key‖ ≤ 1 / 4 := by
    have sq : ‖P.key‖ ^ 2 = (b / S) ^ 2 := len ▸ key_sq P kc
    have b1 : (b : ℝ) / S ≤ 1 / 4 := by
      have : (b : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hb.le
      rw [div_le_iff₀ S0]; linarith
    have b0 : (0 : ℝ) ≤ b / S := by positivity
    exact ((pow_left_inj₀ (norm_nonneg _) b0 two_ne_zero).1 sq).trans_le b1
  have d := (abs_real_inner_le_norm P.key (held y.g - ideal r rho z')).trans (mul_le_mul key g (norm_nonneg _) (by norm_num))
  rw [inner_sub_right] at d
  simp only [Glaze.Party.padded] at a ⊢
  rw [abs_le] at a d ⊢
  constructor <;> linarith [a.1, a.2, d.1, d.2]

end Refine.Glaze.Errors
