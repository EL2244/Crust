import Sylvanite.Spec.Lemmas.Math.Protocol.Decrypt
import Sylvanite.Proof.Math.Ring.Params
/-!
A request with a short witness decrypts, with no failure, to `μ k + γ` in every slot.
-/
open Matrix
namespace Sylvanite
open _root_.Sylvanite.Neg
namespace Params
variable {P : Params}

theorem nsqq_nonneg {ι : Type} [Fintype ι] (v : Fin P.G → ι → P.Rq) : 0 ≤ nsqq v :=
  Finset.sum_nonneg fun _ _ => nsqV_nonneg _

theorem nsqV_le_nsqq {ι : Type} [Fintype ι] (v : Fin P.G → ι → P.Rq) (γ : Fin P.G) :
    nsqV (fun i => lift (v γ i)) ≤ nsqq v :=
  Finset.single_le_sum (f := fun γ => nsqV fun i => lift (v γ i)) (fun _ _ => nsqV_nonneg _)
    (Finset.mem_univ γ)

theorem nsq_zsmul (c : ℤ) (a : P.Rz) : nsq (c • a) = c ^ 2 * nsq a := by
  simp only [nsq, map_zsmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_pow]

theorem red_lift (a : P.Rq) : P.red (lift a) = a := cast_lift a

theorem abs_coeff_le {a : P.Rz} {B : ℕ} (h : nsq a ≤ (B : ℤ) ^ 2) (i) : |coeff a i| ≤ B :=
  abs_le_of_sq_le_sq' ((sq_coeff_le_nsq a i).trans h) (by positivity) |> abs_le.2

theorem slots_eq (a : Fin P.G → Fin P.m → P.Rz) (j : P.Slot) :
    P.slots a j = piSlot (P.slotPos j).2 (a (P.slotPos j).1.1 (P.slotPos j).1.2) := rfl

/-- The slot of `(K β)_i`: each block contributes its key times its slot value. -/
theorem piSlot_K_mulVec (w : P.PkWit) (β : P.Col → P.Rz) (i : Fin P.m) (k : Fin P.s) :
    piSlot k ((w.K *ᵥ β) i) = ∑ b, w.key b * piSlot k (β (b, i)) := by
  have : (w.K *ᵥ β) i = ∑ b, P.incl (w.kt b) * β (b, i) + P.tz * (w.Pv *ᵥ β) i := by
    rw [PkWit.K, add_mulVec, smul_mulVec]
    simp [PkWit.diag, mulVec, dotProduct, Fintype.sum_prod_type]
  rw [this, map_add, piSlot_tz_mul, add_zero, map_sum]
  simp only [piSlot_incl_mul, PkWit.key]

/-- The phase modulo `q`. -/
theorem phase_eq (c : P.KeyCoins) (A : P.MatA) (w : P.ClWit) (ct : P.Ct) (γ : Fin P.G) :
    P.tq • (ct.v γ - (c.S.map P.red)ᵀ *ᵥ ct.u γ) =
      P.tq • ((c.E.map P.red)ᵀ *ᵥ w.r γ) - P.tq • ((c.S.map P.red)ᵀ *ᵥ w.e ⟨c.pub A, A⟩ ct γ)
        + c.G'.map P.red *ᵥ w.β γ + w.wh ⟨c.pub A, A⟩ ct γ := by
  have hG : c.G'.map P.red = P.tq • ((c.E.map P.red)ᵀ * c.Pr.map P.red
      - (c.S.map P.red)ᵀ * c.Pu.map P.red + c.Pv.map P.red) + c.wit.diag.map P.red := by
    ext i j
    simp [KeyCoins.G', PkWit.K, KeyCoins.wit, tq, mul_apply, map_sum]
    ring
  have ht : P.tq • P.tinv • (c.wit.diag.map P.red *ᵥ w.β γ) = c.wit.diag.map P.red *ᵥ w.β γ := by
    rw [smul_smul, tq_mul_tinv, one_smul]
  simp only [hG, ClWit.e, ClWit.wh, KeyCoins.pub, transpose_add, transpose_mul, add_mulVec,
    sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, ← mulVec_mulVec, smul_add, smul_sub, ht]
  abel

section
variable (hN : P.NoWrap) {K : P.FullKey} {w : P.ClWit} {h : Fin P.e → P.F} {ct : P.Ct}
  (hs : w.Short K h ct)
include hN hs

omit hs in
theorem L_pos : 0 < P.L := by
  have := hN.phase
  rcases Nat.eq_zero_or_pos P.L with h | h
  · simp [h] at this
  · exact h

/-- `L β` does not wrap. -/
theorem lift_L_mul (γ i) : lift ((P.L : P.Rq) * w.β γ i) = (P.L : ℤ) • lift (w.β γ i) := by
  refine lift_eq (by simp) fun k => ?_
  have h1 : nsq (lift (w.β γ i)) ≤ (P.B : ℤ) ^ 2 := by
    have := nsq_le_nsqV (fun i => lift (w.β γ i)) i
    have := nsqV_le_nsqq w.β γ
    have := nsqq_nonneg w.r; have := nsqq_nonneg (w.e K ct); have := nsqq_nonneg (w.e' h)
    have := nsqq_nonneg fun γ i => (P.L : P.Rq) * w.β γ i
    linarith [hs.1]
  have h2 := abs_coeff_le h1 k
  have h3 : (2 * P.L * P.B : ℤ) < P.q := by exact_mod_cast hN.scaled
  simp only [map_zsmul, Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
  nlinarith [Nat.cast_nonneg (α := ℤ) P.L]

/-- The tag equation holds over the integers. -/
theorem lift_tag (hh : ∀ b, nsq (P.short (h b)) ≤ P.Fh2) (γ) (b : Fin P.e) (i) :
    lift (w.β γ (b.succ, i)) = P.incl (P.short (h b)) * lift (w.β γ (0, i))
      + P.tz * lift (w.e' h γ (b, i)) := by
  set x := lift (w.β γ (b.succ, i))
  set y := lift (w.β γ (0, i))
  set z := lift (w.e' h γ (b, i))
  set a := P.incl (P.short (h b))
  have hq : P.red (x - (a * y + P.tz * z)) = 0 := by
    have : P.red P.tz * P.tinv = 1 := tq_mul_tinv P
    simp only [x, y, z, map_sub, map_add, map_mul, red_lift, ClWit.e', ← mul_assoc, this]
    simp [a]
  have hxy : nsq x + nsq y ≤ nsqV fun c => lift (w.β γ c) := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun c => nsq (lift (w.β γ c)))
      (Finset.subset_univ {(b.succ, i), (0, i)}) fun _ _ _ => nsq_nonneg _
    rwa [Finset.sum_pair (by simp [Fin.succ_ne_zero])] at this
  have hz : nsq z ≤ nsqq (w.e' h) :=
    (nsq_le_nsqV (fun c => lift (w.e' h γ c)) (b, i)).trans (nsqV_le_nsqq _ γ)
  have hB : nsq x + nsq y + nsq z ≤ (P.B : ℤ) ^ 2 := by
    have := nsqV_le_nsqq w.β γ
    have := nsqq_nonneg w.r; have := nsqq_nonneg (w.e K ct)
    have := nsqq_nonneg fun γ i => (P.L : P.Rq) * w.β γ i
    linarith [hs.1]
  have h0 := lift_eq hq fun k => by
    have cs := coeff_sum_mul_sq_le ![1, -a, -P.tz] ![x, y, z] k
    have e1 : ∑ j, ![1, -a, -P.tz] j * ![x, y, z] j = x - (a * y + P.tz * z) := by
      simp [Fin.sum_univ_three]; ring
    have ha : nsq a ≤ P.Fh2 := by simpa only [a, nsq_incl] using hh b
    have ht : nsq P.tz = nsq P.t := P.nsq_tz
    rw [e1] at cs
    simp only [nsqV, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val_two, head_cons,
      tail_cons, nsq_one, nsq_neg, ht] at cs
    have h4 := hN.tag (Nat.pos_iff_ne_zero.1 b.pos)
    have h5 : (1 + nsq a + nsq P.t) * (nsq x + nsq y + nsq z)
        ≤ (1 + P.Fh2 + nsq P.t) * (P.B : ℤ) ^ 2 := by
      have := nsq_nonneg x; have := nsq_nonneg y; have := nsq_nonneg z; have := nsq_nonneg P.t
      gcongr
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, sq_abs]; linarith
  exact sub_eq_zero.1 (h0.symm.trans lift_zero)

/-- Block `b` of a short witness holds `h_b μ`. -/
theorem piSlot_block (hh : ∀ b, nsq (P.short (h b)) ≤ P.Fh2) (γ) (b : P.Blk) (i k) :
    piSlot k (lift (w.β γ (b, i))) = P.mult h b * piSlot k (lift (w.β γ (0, i))) := by
  induction b using Fin.cases with
  | zero => simp [mult]
  | succ b => rw [lift_tag hN hs hh, map_add, piSlot_tz_mul, piSlot_incl_mul, pi_short]; simp [mult]
end

/-- The phase over the integers. -/
theorem lift_phase (hN : P.NoWrap) {c : P.KeyCoins} (hK : c.K2) {A : P.MatA} {w : P.ClWit}
    {h : Fin P.e → P.F} {ct : P.Ct} (hs : w.Short ⟨c.pub A, A⟩ h ct) (γ i) :
    lift ((P.tq • (ct.v γ - (c.S.map P.red)ᵀ *ᵥ ct.u γ)) i) =
      ∑ a, P.tz * c.E a i * lift (w.r γ a) - ∑ a, P.tz * c.S a i * lift (w.e ⟨c.pub A, A⟩ ct γ a)
        + ∑ b, c.G' i b * lift (w.β γ b) + lift (w.wh ⟨c.pub A, A⟩ ct γ i) := by
  set K : P.FullKey := ⟨c.pub A, A⟩
  refine lift_eq ?_ fun k => ?_
  · rw [phase_eq c A w]
    simp [mulVec, dotProduct, Finset.mul_sum, tq, mul_assoc, K]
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
    refine le_trans (by simpa only [map_zsmul, Pi.smul_apply, smul_eq_mul] using cs) (mul_le_mul h1 h2 (nsqV_nonneg _) (by positivity))
  have h4 : |coeff (lift (w.wh K ct γ i)) k| ≤ P.W :=
    abs_coeff_le (((nsq_le_nsqV (fun i => lift (w.wh K ct γ i)) i).trans
      (nsqV_le_nsqq _ γ)).trans hs.2) k
  have h5 : (2 * (P.CL * P.B + P.L * P.W) : ℤ) < P.L * P.q := by exact_mod_cast hN.phase
  have h6 : (0 : ℤ) < P.L := by exact_mod_cast L_pos hN
  rw [abs_mul, Nat.abs_cast] at h3
  have h7 := abs_add_le (coeff X k) (coeff (lift (w.wh K ct γ i)) k)
  rw [map_add, Pi.add_apply]
  refine lt_of_mul_lt_mul_left ?_ h6.le
  nlinarith

/-- **Decryption without failure.** Under a key that passed (K2), every ciphertext with a short witness decrypts to
`μ k + γ` in every slot, where `k` is the key of the tag value `h`. -/
theorem decrypt_eq (hN : P.NoWrap) {c : P.KeyCoins} (hK : c.K2) {A : P.MatA} {w : P.ClWit}
    {h : Fin P.e → P.F} (hh : ∀ b, nsq (P.short (h b)) ≤ P.Fh2) {ct : P.Ct}
    (hs : w.Short ⟨c.pub A, A⟩ h ct) (j : P.Slot) :
    decrypt c.S ct j = w.mu j * P.tagKey c.k h + w.gamma ⟨c.pub A, A⟩ ct j := by
  simp only [decrypt, ClWit.mu, ClWit.gamma, slots_eq]
  generalize (P.slotPos j).1.1 = γ, (P.slotPos j).1.2 = i, (P.slotPos j).2 = k
  rw [lift_phase hN hK hs]
  have e : ∑ b, c.G' i b * lift (w.β γ b) =
      P.tz * ((c.Eᵀ * c.Pr - c.Sᵀ * c.Pu) *ᵥ fun b => lift (w.β γ b)) i
        + (c.wit.K *ᵥ fun b => lift (w.β γ b)) i := by
    change (c.G' *ᵥ fun b => lift (w.β γ b)) i = _
    simp [KeyCoins.G', add_mulVec, smul_mulVec]
  simp only [e, map_add, map_sub, map_sum, mul_assoc, piSlot_tz_mul, piSlot_K_mulVec, wit_key,
    Finset.sum_const_zero, sub_self, zero_add]
  congr 1
  simp only [tagKey, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [piSlot_block hN hs hh]; ring

end Params
end Sylvanite
