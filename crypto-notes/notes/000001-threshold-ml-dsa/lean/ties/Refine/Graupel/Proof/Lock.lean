import Refine.Graupel.Proof.Matrices
/-! # The lock -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Result ControlFlow
variable (C : Setting)
@[step] theorem lock_share_spec (x : sharing.Weighted) (products : Array graupel_fhe.opening.Ciphertext 5#usize)
    (context : lock.Context) (count : Usize) (S : Finset Party) (ct : Fin 5 → Ciphertext) (a : Attempt) (v' : Fin P4)
    (hx : C.HoldsWeighted x S) (hp : ∀ j : Fin 5, ∀ c ∈ products.val[j.val]?, HoldsHalves x.first c (ct j))
    (ha : context.attempt.val = a.val) (hv : context.v.val = v'.val) (hc : count.val ≤ 64 * 256) :
    @lock.share C.X C.table.ring x products context count ⦃ f => Fractions count.val f.val.val fun π =>
      lockValues C.p S (fun j => C.O (.lockMatrix (dig context.batch) a (fixed 48 context.c_tilde.val) (lockTag j v'))) ct
        (.ofNat _ π) ⦄ := by
  have := usize_big
  unfold lock.share
  have loop : lock.share_loop ⟨0#usize, graupel_fhe.lock.LOCK_KEYS⟩ C.table.ring x products
      (alloc.vec.Vec.with_capacity _ graupel_fhe.lock.LOCK_KEYS) ⦃ v => v.val.length = 5 ∧ ∀ k (h : k < v.val.length),
        Limbs 960 v.val[k].val.val fun n => coefficient (phaseShare C.p S (ct (.ofNat 5 k))) (256 * (n / 16) + n % 16) ⦄ := by
    unfold lock.share_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec Words) => v.val.length = k ∧ ∀ k (h : k < v.val.length),
      Limbs 960 v.val[k].val.val fun n => coefficient (phaseShare C.p S (ct (.ofNat 5 k))) (256 * (n / 16) + n % 16))
      _ _ _ _ (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
    · rintro k it it' v hk en ⟨h1, h2⟩
      have hk' : k.val < 5 := by unfold graupel_fhe.lock.LOCK_KEYS at hk; exact hk
      unfold lock.share_loop.body
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨c, hc'⟩
      step with phase_spec C x c S (ct ⟨k.val, hk'⟩) hx (hp ⟨k.val, hk'⟩ c (by rw [hc']; simp)) as ⟨z, hz⟩
      step with Ring.lock_coefficients_spec C.ring z.val.deref _ (by rw [vec_deref_val]; exact hz) as ⟨w, hw⟩
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, by simp [hv', h1], fun n hn => ?_⟩
      simp only [hv'] at hn ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show n < v.val.length + 1 by simpa using hn) with a | rfl
      · rw [List.getElem_append_left a]; exact h2 n a
      · rw [List.getElem_append_right le_rfl, show Fin.ofNat 5 v.val.length = ⟨k.val, hk'⟩ from Fin.ext (by simp; omega)]
        simpa using hw
    · rintro it it' v en h1
      unfold lock.share_loop.body
      unfold graupel_fhe.lock.LOCK_KEYS at h1
      simp only [en, bind_tc_ok]
      step*
  step with loop as ⟨phases, hl, hph⟩
  unfold graupel_fhe.kernel.ROW
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨rows, hrows⟩
  have hr : rows.val ≤ 64 := by omega
  step with Matrices.matrices_spec C context rows a v' ha hv hr as ⟨all, hall⟩
  step with Matrices.scales_spec as ⟨sc, hsc⟩
  step as ⟨s1, hs1⟩
  set B := fun j => C.O (.lockMatrix (dig context.batch) a (fixed 48 context.c_tilde.val) (lockTag j v'))
  step with Ring.multipliers_spec C.ring all.deref s1 5 (fun r k c => Matrices.sideBySide B r (4 * k + c.val))
    (by rw [vec_deref_val, hall.1]; exact hr) (by decide) (by rw [hs1]; simp) (fun r hr' => by
      rw [vec_deref_val] at hr' ⊢
      obtain ⟨h1, h2⟩ := hall.2 r (hall.1 ▸ hr')
      beta_reduce at h2
      refine ⟨h1, fun k hk c => ⟨(h2 _ (by omega)).1, fun t => ⟨(h2 _ (by omega)).2 t, ?_⟩⟩⟩
      have : _ ≤ 384 := ZMod.natAbs_valMinAbs_le (B (.ofNat 5 ((4 * k + c.val) / 4)) (.ofNat 64 r) (.ofNat 4 (4 * k + c.val)) t)
      rw [Int.abs_eq_natAbs, Matrices.sideBySide]
      omega) as ⟨m, hm⟩
  step with hm phases.deref _ (by rw [vec_deref_val, hl]) (by simpa only [vec_deref_val] using hph) as ⟨lam, hlam⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
  step as ⟨v2, hv2⟩
  rw [vec_deref_val, hall.1] at hlam
  obtain ⟨l1, l2⟩ := hlam
  refine ⟨by simp only [hv2, List.length_take, l1]; omega, fun π hπ => ?_⟩
  have e : v2.val[π]! = lam.val.val[π]! := by rw [hv2]; simp_lists
  rw [e, l2 π (by omega)]
  refine congrArg fraction ?_
  have term : ∀ k : Fin 5, lockDot (fun c i => (s1.val[4 * k.val + c.val]!.val : ZQ) *
      (Matrices.sideBySide B (π / 256) (4 * k.val + c.val) i : ZQ))
      (columnsOf fun n => coefficient (phaseShare C.p S (ct (.ofNat 5 k.val))) (256 * (n / 16) + n % 16)) (.ofNat 256 π) =
      (769 : ZQ) ^ (k.val % 4) * lockProduct (B k) (lockColumns (coefficients (phaseShare C.p S (ct k)))) (.ofNat _ π) := by
    intro k
    have d : (Fin.ofNat (64 * 256) π).divNat = Fin.ofNat 64 (π / 256) := Fin.ext (by simp [Fin.divNat]; omega)
    have d' : (Fin.ofNat (64 * 256) π).modNat = Fin.ofNat 256 π := Fin.ext (by simp [Fin.modNat])
    rw [columnsOf_lock, Fin.ofNat_val_eq_self, lockProduct, d, d', lockDot, lockDot, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    have c4 := c.2
    have k5 := k.2
    simp only [ringMul, mul_sum, hs1, Array.val_to_slice, hsc _ (show 4 * k.val + c.val < 20 by omega), Matrices.sideBySide,
      show (4 * k.val + c.val) / 4 = k.val by omega, Fin.ofNat_val_eq_self,
      show Fin.ofNat 4 (4 * k.val + c.val) = c from Fin.ext (by simp)]
    refine sum_congr rfl fun e _ => ?_
    push_cast
    split <;> ring
  beta_reduce
  rw [sum_range, lockValues]
  refine (sum_congr rfl fun k _ => term k).trans ?_
  rw [Fin.sum_univ_castSucc]
  refine congrArg₂ (· + ·) (sum_congr rfl fun k _ => ?_) (one_mul _)
  rw [Fin.val_castSucc, Nat.mod_eq_of_lt k.2, Nat.cast_ofNat]
end Refine.Graupel
