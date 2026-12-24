import Refine.Glaze.Proof.Listed.Rows
/-! # The check in integers passes the zero rest -/
noncomputable section
namespace Refine.Glaze.Listed
open Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (intProduct)
open KeyCheck (part K3 product_zero)
open Nonce (adjoint get_fin ofFn_get sq_range)

theorem waves_cancel (t : ℕ) (ht : t < 128) (h0 : t ≠ 0) : |∑ z ∈ range 128, cosine t z| ≤ 2 ^ 12 := by
  have sum (θ : ℝ) (n : ℕ) : 2 * Real.sin θ * ∑ z ∈ range n, Real.cos (θ * (2 * z + 1)) = Real.sin (θ * (2 * n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, Nat.cast_succ, show θ * (2 * (n + 1)) = θ * (2 * n + 1) + θ by ring,
        show θ * (2 * n) = θ * (2 * n + 1) - θ by ring, Real.sin_add, Real.sin_sub]
      ring
  have t0 : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero h0
  have t1 : (t : ℝ) < 128 := by exact_mod_cast ht
  have s := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi * t / 256) (by positivity) (by nlinarith [Real.pi_pos])
  have z := sum (Real.pi * t / 256) 128
  rw [show Real.pi * t / 256 * (2 * (128 : ℕ)) = t * Real.pi by push_cast; ring, Real.sin_nat_mul_pi] at z
  have z := (mul_eq_zero.1 z).resolve_left (by positivity)
  have : |((∑ z ∈ range 128, cosine t z : ℤ) : ℝ) - 2 ^ 48 * ∑ z ∈ range 128, Real.cos (Real.pi * t / 256 * (2 * z + 1))| ≤ 128 * 19 := by
    rw [Int.cast_sum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 19 fun z _ => ?_).trans (by simp))
    rw [div_mul_eq_mul_div]; exact cos_err t z
  rw [z, mul_zero, sub_zero] at this
  exact_mod_cast this.trans (by norm_num : (128 * 19 : ℝ) ≤ 2 ^ 12)
theorem wave_zero (z : ℕ) : cosine 0 z = 2 ^ 48 := by rw [cosine, Nat.zero_mul]; decide +kernel
theorem zero_gamma {ρ : Row} {s : ℤ} (h : ρ.In) (hs : 0 < s) :
    (fun t : ℕ => (gamma ρ (.replicate (ρ.l + ρ.k) 0) s)[t]!) = fun _ => 0 := funext fun t => by
  have p (a b) (hb : b ≤ ρ.l + ρ.k) : part (.replicate (ρ.l + ρ.k) 0) a b 0 = 0 := by
    rw [part_zero]
    refine sum_eq_zero fun j hj => ?_
    rw [getElem!_pos _ j (by have := mem_Ico.1 hj; simp; omega), List.getElem_replicate, sq_range]
    exact sum_eq_zero fun e he => by rw [getElem!_pos (0 : R) e (mem_range.1 he)]; simp
  have := h.sizes.1
  by_cases ht : t < 256
  · have a := gamma_le (x := .replicate (ρ.l + ρ.k) 0) h hs t ht
    have b : (gamma ρ (.replicate (ρ.l + ρ.k) 0) s)[0]! = 0 := by
      rw [gamma, ofFn_get _ 0 (by norm_num), Fin.mk_zero', p _ _ (by omega), p _ _ (by omega), p _ _ le_rfl]; simp
    exact abs_nonpos_iff.1 (b ▸ a)
  · exact getElem!_neg _ _ ht
theorem met : Met := by
  intro r d hr D s hs
  obtain ⟨h, -, -, -, -, -, -, hb, hh⟩ := fine_row hr D
  generalize rowOf d = ρ at h hb hh ⊢
  have g0 := zero_gamma h hs
  obtain ⟨-, -, -, -, s0, s1⟩ := h.numbers
  obtain ⟨-, -, t0, t1, -, -⟩ := h.sizes
  have tg (z) : target ρ (fun _ => 0) z = ρ.scale / 2 ^ 20 * 2 ^ 54 / 2 ^ 76 := by
    rw [target, show atRoot (fun _ => 0) z = 0 by simp [atRoot], Int.zero_ediv, zero_mul, show Int.sqrt (max (rounded 0 64) (2 ^ 44) * 2 ^ 64) =
      2 ^ 54 by decide +kernel]
  have c0 : 0 ≤ ρ.scale / 2 ^ 20 * 2 ^ 54 / 2 ^ 76 ∧ ρ.scale / 2 ^ 20 * 2 ^ 54 / 2 ^ 76 ≤ 2 ^ 43 := by omega
  generalize ρ.scale / 2 ^ 20 * 2 ^ 54 / 2 ^ 76 = c at tg c0
  have ct (t) (ht : t < 128) (z : t ≠ 0) : cut ρ (fun _ => 0) t = 0 := by
    have a := waves_cancel t ht z
    have b : |c * ∑ z ∈ range 128, cosine t z| ≤ 2 ^ 43 * 2 ^ 12 := by rw [abs_mul, abs_of_nonneg c0.1]; gcongr; exact c0.2
    simp only [cut, tg, ← mul_sum, if_neg z]
    rw [abs_le] at b
    omega
  have cz : cut ρ (fun _ => 0) 0 = (2 ^ 86 + 128 * (c * 2 ^ 48)) / 2 ^ 87 := by simp [cut, tg, wave_zero]
  have ar (z) : atRoot (cut ρ fun _ => 0) z = 2 ^ 48 * cut ρ (fun _ => 0) 0 := by
    rw [atRoot, sum_eq_zero fun t ht => by have := mem_Ico.1 ht; rw [ct t this.2 (by omega), zero_mul], mul_zero, add_zero]
  have k0 : 0 ≤ lifted ρ (fun _ => 0) 0 ∧ lifted ρ (fun _ => 0) 0 ≤ 2051 := by
    simp only [lifted, if_true, ar, tg, inf'_const, cz]; omega
  have kg (i) (hi : i < 256) : (kappa ρ fun _ => 0)[i]! = if i = 0 then lifted ρ (fun _ => 0) 0 else 0 := by
    have z (t) (ht : t < 128) (z : t ≠ 0) : lifted ρ (fun _ => 0) t = 0 := by rw [lifted, if_neg z, ct t ht z]
    by_cases a : i < 128
    · rw [kappa_get i a]; split
      · rw [‹i = 0›]
      · exact z i a ‹_›
    · rw [if_neg (by omega), kappa, KeyCheck.selfAdjoint, ofFn_get _ i hi, if_neg a]
      split
      · rfl
      · rename_i b
        have b : i ≠ 128 := b
        rw [getElem!_pos _ (256 - i) (by simp; omega), neg_eq_zero]
        simpa only [List.getElem_map, List.getElem_range, lifted] using z (256 - i) (by omega) (by omega)
  generalize lifted ρ (fun _ => 0) 0 = k at k0 kg
  have one (a : R) (v : ℤ) (e : ∀ i < 256, a[i]! = if i = 0 then v else 0) : Glaze.sq a.toList = v ^ 2 := by
    rw [sq_range, sum_eq_single 0 (fun i hi z => by rw [e i (mem_range.1 hi), if_neg z]; rfl) (by simp), e 0 (by norm_num), if_pos rfl]
  have k3 : K3 ρ.toRow (kappa ρ fun _ => 0) := by
    have kk : k ^ 2 ≤ 2051 ^ 2 := pow_le_pow_left₀ k0.1 k0.2 2
    have bb : (2 ^ 14) ^ 2 ≤ ρ.b ^ 2 := pow_le_pow_left₀ (by norm_num) hb 2
    have := mul_le_mul t1 kk (by positivity) (by norm_num)
    rw [K3, one _ k kg, one _ (k ^ 2) fun i hi => by
      rw [Nonce.product_get _ _ i hi, sum_eq_single 0 (fun e he z => by rw [kg e (mem_range.1 he), if_neg z, mul_zero]) (by simp),
        kg 0 (by norm_num), if_pos rfl, Mldsa.shifted, if_pos (Nat.zero_le _), Nat.sub_zero, kg i hi]
      split <;> ring, sub_self, mul_zero]
    exact ⟨by omega, by positivity⟩
  simp only [check, g0]
  rw [if_neg (not_not.2 (by simp only [K4, room]; norm_num; omega)), if_neg (by rw [kg 0 (by norm_num), if_pos rfl, not_lt, abs_le]; omega),
    if_neg (not_not.2 k3)]
  exact ⟨_, rfl⟩

end Refine.Glaze.Listed
