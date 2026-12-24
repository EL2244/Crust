import Sylvanite.Proof.Math.Protocol.Final
import Sylvanite.Proof.Math.Protocol.Decrypt
/-! The control for the forgers of the client proof: the real verifier refuses false statements. -/
open ENNReal Matrix
namespace Sylvanite.Witness.Cheat
open Params Neg
open _root_.Sylvanite.Comp hiding pure
variable {P : Params}

/-- `u = 0`, and `y` in the constant coefficient of each element of `v`. -/
def spike (P : Params) (y : Fin (2 ^ P.dv)) : P.Ct :=
  ⟨fun _ _ _ => 0, fun _ _ j => if j = 0 then y else 0⟩

theorem phase_le (hN : P.NoWrap) {c : P.KeyCoins} (hK : c.K2) {A : P.MatA} {w : P.ClWit}
    {h : Fin P.e → P.F} {ct : P.Ct} (hs : w.Short ⟨c.pub A, A⟩ h ct) (γ i k) :
    P.L * |coeff (lift ((P.tq • (ct.v γ - (c.S.map P.red)ᵀ *ᵥ ct.u γ)) i)) k|
      ≤ P.CL * P.B + P.L * P.W := by
  rw [lift_phase hN hK hs]
  set K : P.FullKey := ⟨c.pub A, A⟩
  set X := ∑ a, P.tz * c.E a i * lift (w.r γ a) - ∑ a, P.tz * c.S a i * lift (w.e K ct γ a)
    + ∑ b, c.G' i b * lift (w.β γ b)
  have cs := coeff_sum_mul_sq_le
    (Sum.elim (fun a => (P.L : ℤ) • (P.tz * c.E a i))
      (Sum.elim (fun a => -((P.L : ℤ) • (P.tz * c.S a i))) (c.G' i)))
    (Sum.elim (fun a => lift (w.r γ a))
      (Sum.elim (fun a => lift (w.e K ct γ a)) fun b => lift ((P.L : P.Rq) * w.β γ b))) k
  have e1 : (P.L : ℤ) • X = ∑ j, (Sum.elim (fun a => (P.L : ℤ) • (P.tz * c.E a i))
      (Sum.elim (fun a => -((P.L : ℤ) • (P.tz * c.S a i))) (c.G' i))) j *
    (Sum.elim (fun a => lift (w.r γ a))
      (Sum.elim (fun a => lift (w.e K ct γ a)) fun b => lift ((P.L : P.Rq) * w.β γ b))) j := by
    simp only [X, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, lift_L_mul hN hs, smul_add,
      smul_sub, Finset.smul_sum, neg_mul, smul_mul_assoc, mul_smul_comm, Finset.sum_neg_distrib]
    abel
  rw [← e1] at cs
  have h1 : nsqV (Sum.elim (fun a => (P.L : ℤ) • (P.tz * c.E a i))
      (Sum.elim (fun a => -((P.L : ℤ) • (P.tz * c.S a i))) (c.G' i))) ≤ (P.CL : ℤ) ^ 2 := by
    refine le_trans (le_of_eq ?_) (hK i)
    simp only [nsqV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, nsq_neg, nsq_zsmul,
      ← Finset.mul_sum]
    ring
  have h2 : nsqV (Sum.elim (fun a => lift (w.r γ a))
      (Sum.elim (fun a => lift (w.e K ct γ a)) fun b => lift ((P.L : P.Rq) * w.β γ b)))
      ≤ (P.B : ℤ) ^ 2 := by
    have a1 := nsqV_le_nsqq w.r γ
    have a2 := nsqV_le_nsqq (w.e K ct) γ
    have a3 := nsqV_le_nsqq (fun γ i => (P.L : P.Rq) * w.β γ i) γ
    have := nsqq_nonneg w.β; have := nsqq_nonneg (w.e' h)
    simp only [nsqV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at a1 a2 a3 ⊢
    linarith [hs.1]
  have h3 : |(P.L : ℤ) * coeff X k| ≤ P.CL * P.B := by
    refine abs_le.2 (abs_le_of_sq_le_sq' ?_ (by positivity))
    rw [mul_pow (P.CL : ℤ)]
    refine le_trans (by simpa only [map_zsmul, Pi.smul_apply, smul_eq_mul] using cs)
      (mul_le_mul h1 h2 (nsqV_nonneg _) (by positivity))
  have h4 : |coeff (lift (w.wh K ct γ i)) k| ≤ P.W :=
    abs_coeff_le (((nsq_le_nsqV (fun i => lift (w.wh K ct γ i)) i).trans
      (nsqV_le_nsqq _ γ)).trans hs.2) k
  rw [abs_mul, Nat.abs_cast] at h3
  have h7 := abs_add_le (coeff X k) (coeff (lift (w.wh K ct γ i)) k)
  rw [map_add, Pi.add_apply]
  have : (0 : ℤ) ≤ P.L := by positivity
  nlinarith

/-- Under every key that passes (K2), a large spike has no witness. -/
theorem spike_false (hN : P.NoWrap) (hG : 0 < P.G) (hm : 0 < P.m) {y} {a : ℤ} (ha : coeff P.t 0 = a)
    (hy : (P.CL * P.B + P.L * P.W : ℤ) < P.L * |((a : ZMod P.q) * P.decompress P.dv y).valMinAbs|)
    {c : P.KeyCoins} (hK : c.K2) (A h) (w : P.ClWit) : ¬ w.Short ⟨c.pub A, A⟩ h (spike P y) := fun hs => by
  have z : ∀ D, P.decompress D 0 = 0 := fun D => by
    simp [decompress, Nat.div_eq_of_lt (Nat.pow_lt_pow_right one_lt_two D.lt_succ_self)]
  have t0 : coeff P.tz 0 = coeff P.t 0 := by
    have := coeff_slot P.hN (incl P.hN P.t) ⟨0, s_pos P.hN⟩ 0
    rw [slot_incl, if_pos rfl] at this
    exact this.symm
  have u : (spike P y).u ⟨0, hG⟩ = 0 := by
    funext a; simp only [Ct.u, spike, decompressR, z]; exact map_zero _
  have v : (spike P y).v ⟨0, hG⟩ ⟨0, hm⟩ = P.decompress P.dv y • 1 := by
    ext j; simp only [Ct.v, spike, decompressR, coeff_ofCoeff]
    rw [smul_eq, mul_one, coeff_of]
    by_cases e : j = 0 <;> simp [e, z]
  have := phase_le hN hK hs ⟨0, hG⟩ ⟨0, hm⟩ 0
  rw [u, mulVec_zero, sub_zero, Pi.smul_apply, v, smul_eq_mul, mul_smul_comm, mul_one, coeff_lift,
    map_smul, Pi.smul_apply, smul_eq_mul, tq, coeff_map, t0, ha, mul_comm (P.decompress _ _)] at this
  exact absurd hy (not_lt.2 this)

/-- The real verifier accepts a statement without a witness with probability at most `2^-120`, whoever
makes the proof with `2^64` hash calls; and some ciphertext has no witness under any key that passes
(K2). -/
structure ClientSound (S : Suite) : Prop where
  refuses : ∀ key st, (∀ w : S.P.ClWit, ¬ w.Short key st.h st.ct) →
    ∀ G : Comp S.cl.Q S.cl.R (Option S.cl.Proof), G.QBound (2 ^ 64) →
    Pr ((G >>= fun o => o.elim (pure false) (S.cl.verify st key)).run S.cl.ro []) (·.1 = true)
      ≤ 1 / 2 ^ 120
  false : ∃ ct, ∀ c : S.P.KeyCoins, c.K2 → ∀ A h (w : S.P.ClWit), ¬ w.Short ⟨c.pub A, A⟩ h ct

set_option exponentiation.threshold 500 in
theorem refuses {S : Suite} {cp cv ext} (hc : S.cl.Costs cp cv) (hv : cv ≤ 2 ^ 64)
    (hx : S.cl.Extracts S.RelCl ext epsExt) (key st) (hw : ∀ w : S.P.ClWit, ¬ w.Short key st.h st.ct)
    (G : Comp S.cl.Q S.cl.R (Option S.cl.Proof)) (hG : G.QBound (2 ^ 64)) :
    Pr ((G >>= fun o => o.elim (pure false) (S.cl.verify st key)).run S.cl.ro []) (·.1 = true)
      ≤ 1 / 2 ^ 120 := by
  have hq : (G >>= fun o => o.elim (pure false) (S.cl.verify st key)).QBound (2 ^ 65) :=
    Cost.bind' (m := 2 ^ 64) hG (fun o => by
      cases o; exacts [.pure _ _, (hc.verify ..).mono hv]) (by norm_num)
  refine le_trans ?_ ((hx (fun _ => key) _ _ _ hq).trans ?_)
  · refine Privacy.Pr_mono _ fun o ho e => ⟨o.2, List.suffix_rfl, st, ?_⟩
    rw [run_bind] at ho
    obtain ⟨⟨_ | π, L⟩, -, h⟩ := (PMF.mem_support_bind_iff ..).1 ho
    · cases (PMF.mem_support_pure_iff ..).1 h; cases e
    · exact ⟨π, e ▸ evalLog_of_run _ (hc.det ..) L o h, hw _⟩
  · rw [epsExt, ← toReal_le_toReal (by finiteness) (by finiteness),
      toReal_add (by finiteness) (by finiteness)]
    simp; norm_num

end Sylvanite.Witness.Cheat
