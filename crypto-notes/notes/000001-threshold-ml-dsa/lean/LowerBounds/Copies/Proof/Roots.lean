import LowerBounds.Copies.Statement.Forms
import LowerBounds.Copies.Proof.Nonce
/-! # The difference of two challenges has few roots modulo `q`

The determinant of multiplication by `a` is a nonzero integer. Each root of `a` modulo `q` gives it a factor `q`, and the
inequality of means bounds its square by `‖a‖^512`. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common Matrix Finset

theorem det_cast {S : Type} [CommRing S] (a : Fin 256 → ℤ) :
    (((negacyclic (S := ℤ) a).det : ℤ) : S) = (negacyclic (S := S) a).det := by
  rw [← eq_intCast (Int.castRingHom S), RingHom.map_det]
  congr 1
  ext k e
  simp only [negacyclic, RingHom.mapMatrix_apply, map_apply]
  split_ifs <;> simp

theorem det_sq_le {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) {L : ℝ} (hL : 0 < L)
    (h : ∑ e, ∑ k, M k e ^ 2 ≤ Fintype.card n * L) : M.det ^ 2 ≤ L ^ Fintype.card n := by
  have hP := posSemidef_conjTranspose_mul_self M
  have h1 : M.det ^ 2 = ∏ i, hP.1.eigenvalues i := by
    have := hP.1.det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose] at this
    simpa [sq] using this
  have h2 : ∑ i, hP.1.eigenvalues i = ∑ e, ∑ k, M k e ^ 2 := by
    have := hP.1.trace_eq_sum_eigenvalues
    simpa [trace, mul_apply, sq] using this.symm
  calc M.det ^ 2 ≤ ∏ i, L * Real.exp (hP.1.eigenvalues i / L - 1) := by
        rw [h1]
        refine prod_le_prod₀ (fun i _ => hP.eigenvalues_nonneg i) fun i _ => ?_
        have := Real.add_one_le_exp (hP.1.eigenvalues i / L - 1)
        rw [sub_add_cancel, div_le_iff₀ hL] at this
        linarith
    _ = L ^ Fintype.card n * Real.exp ((∑ i, hP.1.eigenvalues i) / L - Fintype.card n) := by
        rw [prod_mul_distrib, ← Real.exp_sum, sum_sub_distrib, sum_div]; simp
    _ ≤ L ^ Fintype.card n := by
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [h2, sub_nonpos, div_le_iff₀ hL]; exact h

theorem det_negacyclic_sq_le {a : Fin 256 → ℤ} (h : ∑ k, a k ^ 2 ≤ 196) :
    (negacyclic (S := ℤ) a).det ^ 2 ≤ 196 ^ 256 := by
  have h1 := det_sq_le (negacyclic (S := ℝ) a) (L := 196) (by norm_num) (by
    have : ∀ e, ∑ k, negacyclic (S := ℝ) a k e ^ 2 ≤ 196 := fun e => by
      have e1 : ∑ k, negacyclic (S := ℝ) a k e ^ 2 = ∑ k, (a k : ℝ) ^ 2 := by
        rw [← (Equiv.subRight e).sum_comp fun k => (a k : ℝ) ^ 2]
        refine sum_congr rfl fun k _ => ?_
        simp only [negacyclic, Equiv.subRight_apply]
        split_ifs <;> simp
      rw [e1]; exact_mod_cast h
    simpa using sum_le_card_nsmul univ _ _ fun e _ => this e)
  rw [← det_cast, Fintype.card_fin] at h1
  exact_mod_cast h1

/-- Each root modulo the prime `p` gives the determinant a factor `p`. -/
theorem pow_dvd_det {p : ℕ} [hp : Fact p.Prime] {rt : Fin 256 → ZMod p} (hi : Function.Injective rt)
    (hr : ∀ m, rt m ^ 256 = -1) (a : Fin 256 → ℤ) :
    (p : ℤ) ^ #{m | ev (RingHom.id _) (rt m) (fun k => (a k : ZMod p)) = 0} ∣ (negacyclic (S := ℤ) a).det := by
  set Z : Finset (Fin 256) := {m | ev (RingHom.id _) (rt m) (fun k => (a k : ZMod p)) = 0}
  let V : Matrix (Fin 256) (Fin 256) ℤ := vandermonde fun m => ((rt m).val : ℤ)
  have hV : ¬ (p : ℤ) ∣ V.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod p)), RingHom.map_det]
    have : (Int.castRingHom (ZMod p)).mapMatrix V = vandermonde rt := by
      ext m k; simp [V, vandermonde]
    rw [this]
    exact det_vandermonde_ne_zero_iff.2 hi
  have hrow : ∀ m ∈ Z, ∀ e, (p : ℤ) ∣ (V * negacyclic (S := ℤ) a) m e := by
    intro m hm e
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 := ev_mul (RingHom.id (ZMod p)) (hr m) a (Pi.single e 1)
    rw [(mem_filter.1 hm).2, zero_mul] at h1
    rw [← h1, mul_apply, ev, Int.cast_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [V, vandermonde, negacyclic, of_apply, mulVec_single_one, col_apply, RingHom.id_apply]
    split_ifs <;> simp [mul_comm]
  let d : Fin 256 → ℤ := fun m => if m ∈ Z then p else 1
  have hd : V * negacyclic (S := ℤ) a = of fun m e => d m * ((V * negacyclic (S := ℤ) a) m e / d m) := by
    ext m e
    rw [of_apply, Int.mul_ediv_cancel']
    simp only [d]
    split_ifs with h
    · exact hrow m h e
    · exact one_dvd _
  have h2 : (p : ℤ) ^ #Z ∣ V.det * (negacyclic (S := ℤ) a).det := by
    have h3 := det_mul_column d (of fun m e => (V * negacyclic (S := ℤ) a) m e / d m)
    rw [← det_mul, hd]
    refine h3 ▸ ?_
    refine Dvd.dvd.mul_right (dvd_of_eq ?_) _
    simp [d]
  exact (Nat.prime_iff_prime_int.1 hp.out).pow_dvd_of_dvd_mul_left _ hV h2

open Fips204.Ntt in
theorem fewRoots : FewRoots := by
  intro c c' hc h h'
  have h1 := pow_dvd_det rt_injective rt_pow (c - c')
  have h2 : (negacyclic (S := ℤ) (c - c')).det ≠ 0 := fun h0 =>
    det_ne_zero (sub_ne_zero.2 hc) (by rw [← det_cast, h0, Int.cast_zero])
  have h3 := det_negacyclic_sq_le (a := c - c') (by
    refine (sum_le_sum fun k _ => show (c - c') k ^ 2 ≤ 2 * c k ^ 2 + 2 * c' k ^ 2 by
      rw [Pi.sub_apply]; nlinarith [sq_nonneg (c k + c' k)]).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]; omega)
  have e : ∀ m : Fin 256, ev (RingHom.id Fq) (rt m) (fun k => ((c - c') k : Fq)) =
      ∑ k : Fin 256, ((c k - c' k : ℤ) : Fq) * 1753 ^ ((2 * m.val + 1) * k.val) := fun m =>
    sum_congr rfl fun k _ => by rw [rt, ← pow_mul]; rfl
  simp only [e] at h1
  by_contra hk
  have h4 := Int.le_of_dvd (sq_pos_of_ne_zero h2) (pow_dvd_pow_of_dvd ((pow_dvd_pow _ (not_le.1 hk)).trans h1) 2)
  exact absurd (h4.trans h3) (by decide +kernel)
end LowerBounds.Copies
