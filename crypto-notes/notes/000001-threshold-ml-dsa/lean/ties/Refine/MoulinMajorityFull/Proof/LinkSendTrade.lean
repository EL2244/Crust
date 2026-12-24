import Refine.MoulinMajorityFull.Proof.LinkSendWait
open Refine.MoulinMajorityFull.LinkSend
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext]

theorem link.Link.trade_loop2_spec (x : link.Link) (ld : link.received.Received) (count : Usize) (hc : ld.count = ok count)
    (i0 : ℕ) (hok : ∀ k : Usize, k.val < count.val → k.val ≠ i0 → x.test_tags ld k = ok (.Ok (), x))
    (r0 : core.result.Result Unit End) (x0 : link.Link)
    (h0 : ∀ k : Usize, k.val = i0 → k.val < count.val → x.test_tags ld k = ok (r0, x0)) (hr0 : r0 = .Ok () → x0 = x) :
    x.trade_loop2 ld 0#usize ⦃ y => y = if i0 < count.val then
      (match r0 with | .Ok _ => (.Ok ld, x) | .Err e => (.Err e, x0)) else (.Ok ld, x) ⦄ := by
  unfold link.Link.trade_loop2
  refine loop.spec_decr_nat (fun y => count.val - y.2.val)
    (fun y => y.1 = x ∧ y.2.val ≤ count.val ∧ (i0 < y.2.val → r0 = .Ok ())) _ _ _ ?_ ⟨rfl, by simp, by simp⟩
  rintro ⟨x', k⟩ ⟨h1, a1, a2⟩
  dsimp only at h1 a1 a2
  subst h1
  unfold link.Link.trade_loop2.body
  simp only [hc, bind_tc_ok]
  split
  · have hk : k.val < count.val := by scalar_tac
    by_cases hki : k.val = i0
    · have h0' : x'.test_tags ld k ⦃ y => y = (r0, x0) ⦄ := by rw [h0 k hki hk]; exact (spec_ok _).2 rfl
      refine spec_bind h0' ?_
      rintro ⟨r, s1⟩ hy
      simp only [Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      cases r with
      | Ok u =>
        have := hr0 rfl
        subst this
        simp [branch_ok]
        step*
      | Err e =>
        simp [branch_err, residual_err, hki ▸ hk]
    · have hk' : x'.test_tags ld k ⦃ y => y = (.Ok (), x') ⦄ := by rw [hok k hk hki]; exact (spec_ok _).2 rfl
      refine spec_bind hk' ?_
      rintro ⟨r, s1⟩ hy
      simp only [Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      simp [branch_ok]
      step*
      refine ⟨by scalar_tac, fun h => a2 (by scalar_tac), by scalar_tac⟩
  · simp only [spec_ok]
    have hke : k.val = count.val := by scalar_tac
    split_ifs with h
    · have := a2 (by omega)
      subst this
      rfl
    · rfl
end Refine.MoulinMajorityFull
