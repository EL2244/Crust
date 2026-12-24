import Refine.AllLive.Proof.Base
/-! # Holders of secrets, cuts, xor and comparison of byte strings -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix rq ri si vq centre1 norm1 read_spec set_get slice_set_get)
open Refine.Gauss (flat)

@[step] theorem wiped_new_spec {T : Type} (inst : zeroize.Zeroize T) (x : T) : wipe.Wiped.new inst x ⦃ r => r = x ⦄ := by
  simp [wipe.Wiped.new]
/-- The string of n bytes from place a on, read from a list. -/
theorem fixed_part (l : List U8) (a n : ℕ) : fixed n ((l.drop a).take n) = part (bytes l) a n := by
  funext i
  simp [part, Rust.fixed, fix, bytes_take, bytes_drop, List.getD_eq_getElem?_getD, List.getElem?_take]
@[step] theorem cut_spec (N : Usize) (b : Slice U8) (a : Usize) (h : a.val + N.val ≤ b.val.length) :
    wipe.cut N b a ⦃ r => r.val = (b.val.drop a.val).take N.val ∧ fixed N.val r.val = part (bytes b.val) a.val N.val ⦄ := by
  unfold wipe.cut
  step as ⟨o, ho⟩
  step as ⟨s, back, hs, hback⟩
  step as ⟨j, hj⟩
  step as ⟨s1, h1, h1'⟩
  step as ⟨s2, h2⟩
  · simp only [Slice.length, hs, ho] at *; simp; omega
  have e : (back s2).val = (b.val.drop a.val).take N.val := by
    rw [hback, h2, Array.from_slice_val _ _ (by scalar_tac), h1, hj, List.slice]
    simp
  exact ⟨e, by rw [e, fixed_part]⟩
@[step] theorem xor_spec (out x : Slice U8) (h : out.val.length ≤ x.val.length) :
    wipe.xor out x ⦃ r => r.val.length = out.val.length ∧ ∀ a n, a + n ≤ out.val.length →
      part (bytes r.val) a n = Rime.xor (part (bytes out.val) a n) (part (bytes x.val) a n) ⦄ := by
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
    refine ⟨hl, fun a n han => funext fun i => Fin.ext ?_⟩
    have := h1 (a + i.val) (by simp) (by have := i.isLt; simp; omega)
    simp only [Rime.xor, part_apply, bytes_getD, byte_val, this]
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
@[step] theorem same_spec (a b : Slice U8) (h : a.val.length = b.val.length) : wipe.same a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold wipe.same
  refine spec_bind (same_loop_spec a b _ (by simp) (by simp [h])) fun d hd => ?_
  step as ⟨x, hx⟩
  rw [hx, ct.open, spec_ok, decide_eq_true_iff, UScalar.eq_equiv]
  exact hd.trans ⟨fun k => ext_get h (by simpa using k), fun k j _ => by rw [k]⟩
end AllLive.Tie
