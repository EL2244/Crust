import Refine.MoulinMajority.Proof.Fold.Base
open Moulin MoulinMajority.Check
/-! # Sums of products with one reduction at their end -/
noncomputable section
namespace Refine.Moulin.Fold
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Refine.Moulin.Check Refine.Moulin.Eng

/-- The words from place o on hold eight sums, each at most k 2^100, with the values g. -/
def SumsAt (l : List U128) (o k : ℕ) (g : ℕ → Fp) : Prop := o + 8 ≤ l.length ∧ ∀ c < 8, l[o + c]!.val ≤ k * 2 ^ 100 ∧ (l[o + c]!.val : Fp) = g c
theorem wrap_add (x y : U128) (h : x.val + y.val < 2 ^ 128) : (core.num.U128.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.U128.wrapping_add_val_eq, Nat.mod_eq_of_lt (by simpa [U128.size, U128.numBits] using h)]
theorem set_get {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (x : α) (h : i < l.length) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  by_cases c : j = i
  · subst c; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), c]
/-- add_scaled adds x y to the first eight sums and leaves the others. -/
theorem add_scaled_spec {sums : Slice U128} {x : K} {y : U64} {s : Kp} {u : Fp} {k : ℕ} {g : ℕ → Fp} (hx : KIs x s) (hy : IsP y u)
    (h : SumsAt sums.val 0 k g) (hk : k < 2 ^ 20) : fold.add_scaled sums x y ⦃ r => r.val.length = sums.val.length ∧
      SumsAt r.val 0 (k + 1) (fun c => g c + part s c * u) ∧ ∀ j, 8 ≤ j → r.val[j]! = sums.val[j]! ⦄ := by
  have hx' := kis_iff.1 hx
  have l8 := h.1
  unfold fold.add_scaled fold.add_scaled_loop
  refine span_loop _ (fun n (p : Slice U128 × K) => p.2 = x ∧ p.1.val.length = sums.val.length ∧ ∀ j, if j < n then
      p.1.val[j]!.val ≤ (k + 1) * 2 ^ 100 ∧ (p.1.val[j]!.val : Fp) = g j + part s j * u else p.1.val[j]! = sums.val[j]!) _ _ _ _
    (by simp) ⟨rfl, rfl, fun j => by simp⟩ ?_ ?_
  · rintro i it it' ⟨a, _⟩ - hi e ⟨rfl, h1, h2⟩
    rw [d_val] at hi
    dsimp only at h1 h2
    simp only [fold.add_scaled_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    step with tab_array _ i hx' as ⟨f, hf⟩
    step with fp_times hf hy as ⟨t, t1, t2⟩
    simp only [Std.lift, bind_tc_ok]
    step as ⟨a', ea⟩
    have old := h.2 i hi
    have := h2 i
    rw [if_neg (by omega), getElem!_pos _ _ (by omega), ← hw] at this
    rw [Nat.zero_add, ← this] at old
    have sum := wrap_add w t (by have := old.1; nlinarith)
    refine ⟨_, rfl, rfl, by simp [ea, h1], fun j => ?_⟩
    dsimp only
    rw [ea, Slice.set_val_eq, set_get _ _ _ _ (by omega)]
    by_cases c : j = i.val
    · subst c; rw [if_pos (by omega), if_pos rfl, sum]
      exact ⟨by have := old.1; nlinarith, by rw [Nat.cast_add, old.2, t2]⟩
    · rw [if_neg c]; have := h2 j; split_ifs at this ⊢ <;> first | exact this | omega
  · rintro it it' ⟨a, _⟩ e ⟨rfl, h1, h2⟩
    rw [d_val] at h2
    simp only [fold.add_scaled_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, ⟨h1 ▸ l8, fun c hc => by simpa [hc] using h2 c⟩, fun j hj => by simpa [show ¬ j < 8 by omega] using h2 j⟩
theorem reduced_spec {sums : Slice U128} {k : ℕ} {v : Kp} (h : SumsAt sums.val 0 k (part v)) (hk : k < 2 ^ 20) :
    fold.reduced sums ⦃ r => KIs r v ⦄ := by
  have l8 := h.1
  unfold fold.reduced fold.reduced_loop
  refine spec_bind (span_loop _ (fun n (a : Array field.Fp 8#usize) => Tab IsP a.val 8 fun c => if c < n then part v c else 0)
    (fun a => Tab IsP a.val 8 (part v)) _ _ _ (by simp) ?_ ?_ ?_) fun a ha => (spec_ok _).2 (kis_iff.2 ha)
  · rw [Array.repeat_val]; exact Tab.replicate fun _ _ => isP_zero
  · intro i it it' a _ hi e ha
    rw [d_val] at hi
    simp only [fold.reduced_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    have old := h.2 i hi
    rw [Nat.zero_add, getElem!_pos _ _ (by omega), ← hw] at old
    step with fp_reduce_sum w (by have := old.1; nlinarith) as ⟨f, hf⟩
    step as ⟨a', ea⟩
    refine ⟨_, rfl, ?_⟩
    rw [ea, Array.set_val_eq]
    exact ha.set (by rw [if_pos (by omega), ← old.2]; exact hf) fun j _ c => by split_ifs <;> first | rfl | omega
  · intro it it' a e ha
    simp only [fold.reduced_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, ha.congr fun j hj => if_pos (d_val ▸ hj)⟩
theorem scaled_sum_spec {x : Slice K} {y : Slice field.Fp} {n : ℕ} {f : ℕ → Kp} {g : ℕ → Fp} (hx : Tab KIs x.val n f)
    (hy : Tab IsP y.val n g) (hn : n < 2 ^ 20) : fold.scaled_sum x y ⦃ r => KIs r (∑ i ∈ range n, g i • f i) ⦄ := by
  have := hx.len
  unfold fold.scaled_sum fold.scaled_sum_loop
  refine spec_bind (span_loop _ (fun k (a : Array U128 8#usize) => SumsAt a.val 0 k (part (∑ i ∈ range k, g i • f i)))
    (fun a => SumsAt a.val 0 n (part (∑ i ∈ range n, g i • f i))) _ _ _ (by simp) ?_ ?_ ?_) fun a ha => ?_
  · refine ⟨by simp, fun c hc => ?_⟩
    rw [Array.repeat_val, List.getElem!_replicate _ (by simpa using hc)]; simp [part_zero]
  · intro i it it' a _ hi e ha
    have hi : i.val < n := by scalar_tac
    simp only [fold.scaled_sum_loop.body, e, Std.lift, Array.to_slice_mut, bind_tc_ok, Std.uncurry_apply_pair]
    step with tab_slice x i hx as ⟨p, hp⟩
    step with tab_slice y i hy as ⟨q, hq⟩
    rw [← Array.val_to_slice] at ha
    refine spec_bind (add_scaled_spec hp hq ha (show i.val < 2 ^ 20 by omega)) fun r ⟨r1, r2, _⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Array.from_slice_val _ _ (by simpa using r1)]
    exact ⟨r2.1, fun c hc => by rw [sum_range_succ, part_add, part_smul, mul_comm (g i.val)]; exact r2.2 c hc⟩
  · intro it it' a e ha
    simp only [fold.scaled_sum_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [this] using ha⟩
  · simp only [Std.lift, bind_tc_ok]
    exact reduced_spec (sums := a.to_slice) (by rwa [Array.val_to_slice]) hn
end Refine.Moulin.Fold
