import Refine.Glaze.Proof.Retry
import Refine.Glaze.Proof.Draw
/-! # Loops on signed and on falling ranges, and shifts -/
noncomputable section
namespace Refine.Glaze.Rotation
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
variable {σ β : Type}

theorem next128 (it : core.ops.range.Range I128) : core.iter.range.IteratorRange.next core.iter.range.StepI128 it
    ⦃ (o : Option I128) (it' : core.ops.range.Range I128) => (if it.start.val < it.end.val then
      o = some it.start ∧ it'.start.val = it.start.val + 1 else o = none ∧ it'.start = it.start) ∧ it'.end = it.end ⦄ := by
  have e1 : core.iter.range.StepI128.partialOrdInst.lt it.start it.end = ok (decide (it.start.val < it.end.val)) := rfl
  have e2 : core.iter.range.StepI128.cloneInst.clone it.start = ok it.start := rfl
  unfold core.iter.range.IteratorRange.next
  rw [e1, e2]
  by_cases h : it.start.val < it.end.val
  · have h1 : it.start.val + 1 ≤ IScalar.max .I128 := by scalar_tac
    simp only [h, decide_true, if_true, bind_tc_ok]
    have key : core.iter.range.IScalarStep.forward_checked it.start 1#usize ⦃ o => ∃ n, o = some n ∧ n.val = it.start.val + 1 ⦄ := by
      unfold core.iter.range.IScalarStep.forward_checked
      rw [dif_pos (by simpa using h1)]
      exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    refine spec_bind key ?_
    rintro _ ⟨n, rfl, hn⟩
    simp [hn]
  · simp [h]
/-- A loop on a..b of i128. -/
theorem loop128 (body : core.ops.range.Range I128 × σ → Result (ControlFlow (core.ops.range.Range I128 × σ) β))
    (I : ℕ → σ → Prop) (post : β → Prop) (a b : I128) (m n : ℕ) (s : σ) (ha : a.val = m) (hb : b.val = n) (hab : m ≤ n) (h0 : I m s)
    (hs : ∀ (i : I128) (k : ℕ) it it' s, i.val = k → m ≤ k → k < n →
      core.iter.range.IteratorRange.next core.iter.range.StepI128 it = ok (some i, it') → I k s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (k + 1) s' ⦄)
    (hd : ∀ it it' s, core.iter.range.IteratorRange.next core.iter.range.StepI128 it = ok (none, it') → I n s →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => ((n : ℤ) - x.1.start.val).toNat)
    (fun x => x.1.end = b ∧ ∃ k : ℕ, x.1.start.val = (k : ℤ) ∧ m ≤ k ∧ k ≤ n ∧ I k x.2) _ _ _ ?_ ⟨rfl, m, ha, le_rfl, hab, h0⟩
  rintro ⟨it, s⟩ ⟨h1, k, h2, h3, h4, h5⟩
  dsimp only at h1 h2 h5
  obtain ⟨⟨o, it'⟩, e, c, c'⟩ := spec_imp_exists (next128 it)
  rw [h1, hb, h2] at c
  split at c
  · rename_i lt
    obtain ⟨rfl, c⟩ := c
    refine spec_mono (hs _ k it it' s h2 h3 (by omega) e h5) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨c'.trans h1, k + 1, by dsimp only; push_cast; omega, by omega, by omega, h⟩, by dsimp only; omega⟩
  · obtain ⟨rfl, c⟩ := c
    obtain rfl : k = n := by omega
    refine spec_mono (hd it it' s e h5) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

abbrev Falling := core.iter.adapters.rev.Rev (core.ops.range.Range Usize)
abbrev nextDown (it : Falling) := core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) it
theorem next_down (it : Falling) : nextDown it ⦃ (o : Option Usize) (it' : Falling) =>
    it'.iter.start = it.iter.start ∧ if it.iter.start.val < it.iter.end.val then
      o = some it'.iter.end ∧ it'.iter.end.val + 1 = it.iter.end.val else o = none ⦄ := by
  obtain ⟨a, b⟩ := it
  simp only [nextDown, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.UScalarStep,
    core.iter.range.UScalarStep.backward_checked, core.cmp.impls.PartialOrdUsize.lt, bind_tc_ok]
  by_cases h : a.val < b.val
  · have one : (1#usize).val ≤ b.val := by simp; omega
    simp only [h, decide_true, if_true, dif_pos one, bind_tc_ok]
    simp; omega
  · simp [h]
/-- A loop on (0..n).rev(). I k holds once the turns from n - 1 down to k are done. -/
theorem down_loop (body : Falling × σ → Result (ControlFlow (Falling × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (n : Usize) (s : σ) (h0 : I n.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < n.val → nextDown it = ok (some i, it') → I (i.val + 1) s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I i.val s' ⦄)
    (hd : ∀ it it' s, nextDown it = ok (none, it') → I 0 s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨⟨0#usize, n⟩⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => x.1.iter.end.val)
    (fun x => x.1.iter.start.val = 0 ∧ x.1.iter.end.val ≤ n.val ∧ I x.1.iter.end.val x.2) _ _ _ ?_ ⟨rfl, le_rfl, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  obtain ⟨⟨o, it'⟩, e, c', c⟩ := spec_imp_exists (next_down it)
  split at c
  · obtain ⟨rfl, c⟩ := c
    refine spec_mono (hs _ it it' s (by omega) e (c ▸ h3)) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨by dsimp only; rw [c', h1], by dsimp only; omega, h⟩, by dsimp only; omega⟩
  · subst c
    refine spec_mono (hd it it' s e (by rwa [show it.iter.end.val = 0 by omega] at h3)) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

theorem bmod_small {x : ℤ} {k : ℕ} (h : |x| < 2 ^ k) : x.bmod (2 ^ (k + 1)) = x := by
  have := abs_lt.1 h
  have e : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * 2 ^ k := by push_cast; ring
  exact Int.bmod_eq_of_le (by rw [e]; omega) (by rw [e]; omega)
theorem shl128 {x : ℤ} {k : ℕ} (h : |x * 2 ^ k| < 2 ^ 127) : (x <<< k).bmod I128.size = x * 2 ^ k := by
  rw [Int.shiftLeft_eq, show I128.size = 2 ^ (127 + 1) by simp [I128.size, I128.numBits]]; exact bmod_small h
theorem shl64 {x : ℤ} {k : ℕ} (h : |x * 2 ^ k| < 2 ^ 63) : (x <<< k).bmod I64.size = x * 2 ^ k := by
  rw [Int.shiftLeft_eq, show I64.size = 2 ^ (63 + 1) by simp [I64.size, I64.numBits]]; exact bmod_small h
theorem shl_eq (x : ℤ) (k : ℕ) : x <<< k = x * 2 ^ k := Int.shiftLeft_eq x k
theorem abs_of_sq {x b : ℤ} (hb : 0 ≤ b) (h : x ^ 2 ≤ b ^ 2) : |x| ≤ b := abs_le_of_sq_le_sq' h hb |> abs_le.2
theorem roundedUp_abs {x b : ℤ} {s : ℕ} (hs : 1 ≤ s) (h : |x| ≤ b * 2 ^ s) : |roundedUp x s| ≤ b := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have p : (0 : ℤ) < 2 ^ k := by positivity
  have := abs_le.1 h
  rw [roundedUp, Nat.add_sub_cancel, abs_le, pow_succ] at *
  constructor
  · rw [Int.le_ediv_iff_mul_le (by omega)]; nlinarith
  · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul (by omega)]; nlinarith

end Refine.Glaze.Rotation
