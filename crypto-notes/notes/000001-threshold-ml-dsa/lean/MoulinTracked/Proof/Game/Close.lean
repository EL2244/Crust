import MoulinTracked.Proof.Game.Data
import MoulinTracked.Proof.Signs.PCloseC
import Moulin.Proof.Renyi.HClose2

open Finset

namespace MoulinTracked.Proof.Closing

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs

lemma rc {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h
lemma rcl {a b : ℚ} (h : a < b) : (a : ℝ) < b := by exact_mod_cast h

lemma Dsh_eq (τ u e : ℚ) : Dsh (τ : ℝ) u e = ((Dq τ u e : ℚ) : ℝ) := by
  unfold Dsh Dq; push_cast; ring

lemma exp_tay4 {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ (tay4 x : ℝ) := by
  have h0' : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have he := H2.Cl.exp_le (x := (x : ℝ)) (by rw [abs_of_nonneg h0']; exact_mod_cast h1)
  rw [abs_of_nonneg h0'] at he
  unfold tay4; push_cast; exact he

namespace Data
variable {m : ℕ} {D : Data m} {K : Consts}

lemma tau_eq (i : ℕ) : ∑ π, ((D.t i π : ℚ) : ℝ) = ((D.tau i : ℚ) : ℝ) := by unfold tau; push_cast; rfl
lemma min_min (i : ℕ) : min (min i D.ns) D.ns = min i D.ns := by omega
lemma t_min (i : ℕ) (π : Fin m) : D.t i π = D.t (min i D.ns) π := by unfold t; rw [min_min]
lemma q_min (i : ℕ) (π : Fin m) : D.q i π = D.q (min i D.ns) π := by unfold q; rw [min_min]
lemma W_min (i : ℕ) : D.W i = D.W (min i D.ns) := by unfold W; rw [min_min]

lemma OK.pos' (h : D.OK K) (i : ℕ) (π : Fin m) : 0 < D.t i π ∧ 1 ≤ D.q i π ∧ 0 < D.N π (D.q i π) := by
  rw [t_min, q_min]; exact h.pos _ (min_le_right _ _) π

lemma OK.t_mono (h : D.OK K) (π : Fin m) : Monotone fun i => D.t i π := by
  refine monotone_nat_of_le_succ fun k => ?_
  by_cases hk : k < D.ns
  · exact (h.mono.1 k hk).1 π
  · rw [t_min k, t_min (k + 1), show min k D.ns = D.ns by omega, show min (k + 1) D.ns = D.ns by omega]

lemma OK.W_mono (h : D.OK K) : Monotone D.W := by
  refine monotone_nat_of_le_succ fun k => ?_
  by_cases hk : k < D.ns
  · exact (h.mono.1 k hk).2
  · rw [W_min k, W_min (k + 1), show min k D.ns = D.ns by omega, show min (k + 1) D.ns = D.ns by omega]

lemma OK.tau_nn (h : D.OK K) (i : ℕ) : (0 : ℝ) ≤ (D.tau i : ℝ) := by
  exact_mod_cast (show (0 : ℚ) ≤ D.tau i from sum_nonneg fun π _ => (h.pos' i π).1.le)

lemma OK.delE_le (h : D.OK K) (i : ℕ) (hi : i ≤ D.ns) :
    delE (D.eb : ℝ) (D.om : ℝ) (fun i => (D.W i : ℝ)) D.th D.q (fun i π => (D.t i π : ℝ))
      (fun i π => (D.N π (D.q i π) : ℝ)) i ≤ (D.del i : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := h.term i hi
  unfold delE
  have e1 := rc h2
  have e2 : ∑ π, (((D.W i : ℝ)) * ((D.om : ℝ)) ^ (2 * D.q i π) + 1) *
      (((D.N π (D.q i π) : ℝ)) / ((D.t i π : ℝ))) ^ (2 * D.q i π) ≤ ∑ π, (D.b i π : ℝ) :=
    sum_le_sum fun π _ => by have := rc (h1 π); push_cast at this; exact this
  have e3 := rc h3
  push_cast at e1 e3
  linarith

lemma z_eq (q : Fin m → ℕ) (t : Fin m → ℚ) :
    zOf (ncOf q fun π => (D.N π (q π) : ℝ)) (D.om : ℝ) (D.eb : ℝ) (fun π => (t π : ℝ)) = ((D.z q t : ℚ) : ℝ) := by
  simp only [zOf, ncOf, z]; push_cast; rfl

lemma Dv_eq (i : ℕ) : Dsh ((D.tau i : ℚ) : ℝ) (D.mu : ℝ) ((D.eta : ℝ) + (K.n : ℝ) * (D.mc : ℝ)) = (D.Dv K i : ℝ) := by
  rw [show ((D.eta : ℝ) + (K.n : ℝ) * (D.mc : ℝ)) = ((D.eta + K.n * D.mc : ℚ) : ℝ) by push_cast; ring, Dsh_eq]
  rfl

lemma D0_eq : Dsh ((D.tau 0 : ℚ) : ℝ) (D.mu : ℝ) 0 = ((Dq (D.tau 0) D.mu 0 : ℚ) : ℝ) := by
  rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by simp, Dsh_eq]

set_option maxHeartbeats 1000000 in
noncomputable def OK.close (h : D.OK K) :
    CloseP (Fin m) K.n D.a2 (K.gb : ℝ) (K.cb : ℝ) (K.r0 : ℝ) K.step (1 + D.s0m : ℝ) (1 + D.sigm : ℝ) (D.eps : ℝ) where
  η1 := D.eta1
  η := D.eta
  μ := D.mu
  ω := D.om
  eb := D.eb
  mc := D.mc
  sW := D.sW
  α3 := D.al3
  Lo := D.Lo
  sr := D.sr
  κ := D.ka
  lam := D.lam
  tc π := D.tc π
  tt π := D.tt π
  ns := D.ns
  t i π := D.t i π
  Wc i := D.W i
  θ := D.th
  q := D.q
  qc := D.qc
  qt := D.qt
  N i π := D.N π (D.q i π)
  Nc π := D.N π (D.qc π)
  Nt π := D.N π (D.qt π)
  NA := D.NA
  xs := D.xs
  gb_nonneg := by exact_mod_cast h.consts.1
  gb_lt := by exact_mod_cast h.consts.2.1
  cb_lt := by exact_mod_cast h.consts.2.2.1
  signs := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -⟩ := h.signs
    simp only [Consts.step]
    obtain ⟨-, -, -, -, -, -, -, b1, -, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h.consts
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption_mod_cast
  q_pos i π := (h.pos' i π).2.1
  N_pos i π := by exact_mod_cast (h.pos' i π).2.2
  qc_pos π := (h.clip π).2.2.1
  Nc_pos π := by exact_mod_cast (h.clip π).2.2.2.2.1
  qt_pos π := (h.clip π).2.2.2.1
  Nt_pos π := by exact_mod_cast (h.clip π).2.2.2.2.2
  hη1 := by
    obtain ⟨a, b, c, d⟩ := h.eta
    have b := rc b; have c := rc c; have d := rc d
    push_cast at b c d
    exact ⟨rc a, b, c, by push_cast; exact d⟩
  hμ := by have := rc h.blk.1; push_cast at this; exact this
  hω := by have := rc h.blk.2.1; push_cast at this; exact this
  heb := by
    have := (exp_tay4 (x := K.n * K.beta) (mul_nonneg (Nat.cast_nonneg _) h.consts.2.2.2.2.2.2.2.1)
      h.consts.2.2.2.2.2.2.2.2.1).trans (rc h.blk.2.2)
    push_cast at this
    exact this
  tc_pos π := by exact_mod_cast (h.clip π).1
  tt_pos π := by exact_mod_cast (h.clip π).2.1
  tc_lt := by have := rcl h.mc.2; push_cast at this; exact this
  hmc := by have := rc h.mc.1; push_cast at this; exact this
  t_pos i π := by exact_mod_cast (h.pos' i π).1
  t_mono π := fun i j hij => rc (h.t_mono π hij)
  W_mono := fun i j hij => rc (h.W_mono hij)
  W_one := by exact_mod_cast h.mono.2.1
  tau_lt := by rw [tau_eq]; have := rcl h.mono.2.2.1; push_cast at this; exact this
  hsW := by have := rc h.mono.2.2.2; push_cast at this; exact this
  hL := by
    obtain ⟨a, b, c⟩ := h.lo
    rw [tau_eq, Dv_eq]
    have c := rc c
    push_cast at c
    exact ⟨by exact_mod_cast a, by exact_mod_cast b, c⟩
  hsr := by
    obtain ⟨a, b⟩ := h.sr
    refine ⟨by exact_mod_cast a, ?_⟩
    rw [tau_eq, Dv_eq, D0_eq]
    have := rc b
    push_cast at this
    exact this
  hα3 := by rw [tau_eq]; have := rc h.a3; push_cast at this ⊢; exact this
  hs0 := by
    have key := rc h.s0
    have eQ : (1 + (D.ka : ℝ)) * ((1 + (D.lam : ℝ)) * (((D.mu : ℝ) + (D.xs : ℝ) + ((D.om : ℝ) * (D.sW : ℝ) + 1) *
        (D.NA : ℝ)) ^ 2 / (1 - ((D.tau 0 : ℚ) : ℝ))) + (1 + 1 / (D.lam : ℝ)) * (D.al3 : ℝ) ^ 2) = ((D.Qa : ℚ) : ℝ) := by
      simp only [Qa]; push_cast; ring
    unfold s0L at key
    push_cast at key
    unfold s0G
    simp only [tau_eq, Dv_eq, D0_eq, z_eq, eQ, Consts.step]
    have d0 := h.delE_le 0 (Nat.zero_le _)
    have dn := mul_le_mul_of_nonneg_left (h.delE_le D.ns le_rfl)
      (show (0 : ℝ) ≤ 1 + 2 * (D.tau D.ns : ℝ) by linarith [h.tau_nn D.ns])
    have ds := sum_le_sum (s := range D.ns) fun i hi => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.delE_le i (mem_range.1 hi).le)
        (show (0 : ℝ) ≤ 1 + (D.tau (i + 1) : ℝ) by linarith [h.tau_nn (i + 1)])) (sq_nonneg (D.Dv K (i + 1) : ℝ)))
      (show (0 : ℝ) ≤ (1 + (D.Dv K (i + 1) : ℝ)) ^ D.a2 from
        pow_nonneg (by exact_mod_cast h.dv (i + 1) (mem_range.1 hi)) _)
    have dn' := mul_le_mul_of_nonneg_left dn (show (0 : ℝ) ≤ D.a2 + 2 by positivity)
    have ds' := mul_le_mul_of_nonneg_left ds (show (0 : ℝ) ≤ (D.a2 + 2) * (D.a2 + 1) / 2 by positivity)
    generalize (1 + (D.Dv K 0 : ℝ)) ^ D.a2 = P0 at key ⊢
    linarith
  hσ := by have := rc h.sig; push_cast at this; exact this
  heps := by
    have key := rc h.eps
    unfold epsL at key
    push_cast at key
    refine le_trans ?_ key
    unfold epsG
    simp only [tau_eq, z_eq, Consts.step]
    have hη : (0 : ℝ) ≤ (D.eta : ℝ) := by exact_mod_cast h.signs.2.2.2.2.2.2.2.2.1
    have hμ0 : (0 : ℝ) ≤ (D.mu : ℝ) := by exact_mod_cast h.signs.2.2.2.2.1.le
    have hτ := h.tau_nn D.ns
    gcongr
    exact h.delE_le D.ns le_rfl

end Data

end MoulinTracked.Proof.Closing
