import Refine.Rime87.Proof.Base
import Rust.Rime.Funs.Wipe
/-! # wipe.rs -/
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime

@[step] theorem wiped_spec {T : Type} (i : zeroize.Zeroize T) (x : T) : wipe.Wiped.new i x ⦃ r => r = x ⦄ := by
  simp [wipe.Wiped.new]

theorem same_loop_spec (a b : Slice U8) (n : Usize) (ha : n.val ≤ a.val.length) (hb : n.val ≤ b.val.length) :
    wipe.same_loop ⟨0#usize, n⟩ a b 0#u8 ⦃ d => d.val = 0 ↔ ∀ j < n.val, a.val[j]! = b.val[j]! ⦄ := by
  unfold wipe.same_loop
  refine index_loop _ (fun k (d : U8) => d.val = 0 ↔ ∀ j < k, a.val[j]! = b.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' d hi e h
    unfold wipe.same_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index a i (by omega)) fun x hx => spec_bind (slice_index b i (by omega)) fun y hy =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, UScalar.val_xor, Nat.or_eq_zero_iff, Nat.xor_eq_zero_iff, h, Nat.forall_lt_succ_right, ← hx, ← hy]
    exact and_congr_right fun _ => ⟨fun e => UScalar.eq_of_val_eq e, fun e => e ▸ rfl⟩
  · intro it it' d e h
    unfold wipe.same_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
@[step] theorem same_spec (a b : Slice U8) : wipe.same a b ⦃ r => r = decide (a.val = b.val) ⦄ := by
  unfold wipe.same
  dsimp only
  split_ifs with h
  · have : a.val.length ≠ b.val.length := by scalar_tac
    exact (spec_ok _).2 (decide_eq_false fun e : a.val = b.val => this (by rw [e])).symm
  · have hl : a.val.length = b.val.length := by scalar_tac
    refine spec_bind (same_loop_spec a b _ (by simp) (by simp [hl])) fun d hd => ?_
    step as ⟨x, hx⟩
    rw [hx, ct.open, spec_ok, decide_eq_decide, UScalar.eq_equiv]
    exact hd.trans ⟨fun h => ext_get hl (by simpa using h), fun h j _ => by rw [h]⟩

@[step] theorem cut_spec (N : Usize) (b : Slice U8) (i : Usize) (h : i.val + N.val ≤ b.val.length) :
    wipe.cut N b i ⦃ r => r.val = (b.val.drop i.val).take N.val ⦄ := by
  unfold wipe.cut
  step as ⟨o, ho⟩
  step as ⟨s, back, hs, hback⟩
  step as ⟨j, hj⟩
  step as ⟨s1, h1, h1'⟩
  step as ⟨s2, h2⟩
  · simp only [Slice.length, hs, ho] at *; simp; omega
  rw [hback, h2, Array.from_slice_val _ _ (by scalar_tac), h1, hj, List.slice]
  simp

@[step] theorem xor_spec (out x : Slice U8) (h : out.val.length ≤ x.val.length) :
    wipe.xor out x ⦃ r => bytes r.val = xorBytes (bytes out.val) (bytes x.val) ⦄ := by
  unfold wipe.xor wipe.xor_loop
  refine spec_mono (fill_list (·.val) _ (fun j (u : U8) => u.val = (out.val[j]!).val ^^^ (x.val[j]!).val) _ _ out (by simp)
    (by simp) ?_ ?_) ?_
  · intro i it it' s _ hi e hl _ h2
    unfold wipe.xor_loop.body
    simp only [e, bind_tc_ok, lift]
    have hi' : i.val < out.val.length := by simpa using hi
    refine spec_bind (slice_index x i (by omega)) fun a ha => spec_bind (slice_index s i (by omega)) fun b hb => ?_
    step as ⟨s', hs'⟩
    exact ⟨_, b ^^^ a, by rw [UScalar.val_xor, hb, ha, h2 _ (.inr le_rfl)], by rw [hs']; simp, rfl⟩
  · intro it it' s e
    unfold wipe.xor_loop.body
    simp [e]
  · rintro r ⟨hl, h1, -⟩
    refine List.ext_getElem (by simp [xorBytes]; omega) fun j h2 h3 => Fin.ext ?_
    have hj : j < out.val.length := by simpa [hl] using h2
    have := h1 j (by simp) (by simpa using hj)
    rw [getElem!_pos _ j (by omega), getElem!_pos _ j hj, getElem!_pos _ j (by omega)] at this
    simp only [xorBytes, bytes, List.getElem_zipWith, List.getElem_map, byte_val, Fin.val_ofNat, ← this]
    exact (Nat.mod_eq_of_lt (byte _).isLt).symm
end Rime.Mldsa87.MaskedForm.Tie
