import Rust.Std.Spec
/-! # Loops on a range of i32 -/
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow

abbrev nextI32 (it : core.ops.range.Range I32) := core.iter.range.IteratorRange.next core.iter.range.StepI32 it
theorem nextI32_some (r : core.ops.range.Range I32) (h : r.start.val < r.end.val) :
    ∃ s : I32, s.val = r.start.val + 1 ∧ nextI32 r = ok (some r.start, ⟨s, r.end⟩) := by
  have h2 : r.start.val + (1#usize : Usize).val ≤ IScalar.max .I32 := by
    have := r.end.hBounds; simp only [IScalar.max, IScalarTy.numBits] at *; scalar_tac
  refine ⟨IScalar.ofIntCore (r.start.val + (1#usize : Usize).val) (by scalar_tac), by simp, ?_⟩
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
    core.cmp.PartialOrdI32, core.clone.CloneI32, liftFun2, liftFun1, bind_tc_ok, core.cmp.impls.PartialOrdI32.lt,
    core.clone.impls.CloneI32.clone, core.iter.range.IScalarStep.forward_checked, dif_pos h2]
  simp [h]
theorem nextI32_none (r : core.ops.range.Range I32) (h : ¬ r.start.val < r.end.val) : nextI32 r = ok (none, r) := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
    core.cmp.PartialOrdI32, core.clone.CloneI32, liftFun2, liftFun1, bind_tc_ok, core.cmp.impls.PartialOrdI32.lt]
  simp [h]
/-- A loop on the range 0..n of i32 with a state. I k s holds before the turn k. -/
theorem signed_loop {σ β : Type} (body : core.ops.range.Range I32 × σ → Result (ControlFlow (core.ops.range.Range I32 × σ) β))
    (n : ℕ) (I : ℕ → σ → Prop) (post : β → Prop) (a b : I32) (s : σ) (ha : a.val = 0) (hb : b.val = n) (h0 : I 0 s)
    (hs : ∀ (k : ℕ) (i : I32) it it' s, i.val = k → k < n → nextI32 it = ok (some i, it') → I k s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (k + 1) s' ⦄)
    (hd : ∀ it it' s, nextI32 it = ok (none, it') → I n s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => ((n : ℤ) - x.1.start.val).toNat)
    (fun x => x.1.end = b ∧ ∃ k : ℕ, k ≤ n ∧ x.1.start.val = (k : ℤ) ∧ I k x.2) _ _ _ ?_ ⟨rfl, 0, by omega, ha, h0⟩
  rintro ⟨it, s⟩ ⟨h1, k, hk, h2, h3⟩
  dsimp only at h1 h2 h3
  by_cases c : it.start.val < it.end.val
  · obtain ⟨s', e1, e⟩ := nextI32_some it c
    rw [h1] at c
    refine spec_mono (hs k _ it _ s h2 (by omega) e h3) ?_
    rintro _ ⟨s'', rfl, h⟩
    exact ⟨⟨h1, k + 1, by omega, by dsimp only; omega, h⟩, by dsimp only; omega⟩
  · have e := nextI32_none it c
    rw [h1] at c
    refine spec_mono (hd it it s e (by rwa [show n = k by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h

end Refine.SeedEngine.Proof
