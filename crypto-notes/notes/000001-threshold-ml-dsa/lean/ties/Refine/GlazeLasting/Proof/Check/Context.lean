import Refine.GlazeLasting.Proof.Check.Base
/-! # The digest cx -/
noncomputable section
namespace Refine.GlazeLasting.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (F cshake label two)
open Glaze.Argument (After labelled_after)
open MoulinUnaided (Word)

theorem shift16 : (1#usize <<< 16#i32 : Result Usize) ⦃ k => k.val = 2 ^ 16 ⦄ := by
  step as ⟨k, hk⟩
  · cases System.Platform.numBits_eq <;> simp [*]
  · rw [hk, Nat.one_shiftLeft, Nat.mod_eq_of_lt]; simp [Usize.size, Usize.numBits]; cases System.Platform.numBits_eq <;> simp [*]
def term (t : ℕ × F) : Common.Bytes := two t.1 ++ le 6 t.2.val
theorem terms_loop (big : 2 ^ 61 ≤ Usize.max) (n : Usize) {c x} (h : ClaimIs c x) (few : x.terms.length < 2 ^ 20) (b : alloc.vec.Vec U8)
    (hb : b.val.length < 2 ^ 50) (f : Bool) :
    check.context_loop0_loop0 ⟨0#usize, alloc.vec.Vec.len c.terms⟩ n b f c.terms ⦃ r =>
      bytes r.1.val = bytes b.val ++ x.terms.flatMap term ∧ r.1.val.length = b.val.length + 8 * x.terms.length ∧
      (r.2 = true ↔ f = true ∧ ∀ t ∈ x.terms, t.1 < n.val) ⦄ := by
  have hl := h.1.length_eq
  unfold check.context_loop0_loop0
  refine index_loop _ (fun k r => bytes r.1.val = bytes b.val ++ (x.terms.take k).flatMap term ∧ r.1.val.length = b.val.length + 8 * k ∧
    (r.2 = true ↔ f = true ∧ ∀ t ∈ x.terms.take k, t.1 < n.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨y, g⟩ hi e ⟨h1, h2, h3⟩
    have hi' : i.val < c.terms.val.length := by simpa using hi
    have t := rel_get h.1 hi'
    dsimp only at h1 h2 h3
    simp only [check.context_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, vec_at c.terms i hi']
    generalize c.terms.val[i.val] = z at t ⊢
    obtain ⟨p, q⟩ := z
    simp only [MoulinUnaided.fp_value, lift, bind_tc_ok, uncurry_apply_pair] at t ⊢
    step as ⟨y1, e1⟩
    have l1 : y1.val.length = y.val.length + 2 := by rw [e1]; simp
    step as ⟨s, hs, hs'⟩
    step as ⟨y2, e2⟩
    refine ⟨_, rfl, ?_, by simp only [e2, List.length_append]; scalar_tac, ?_⟩
    · rw [take_succ! (by omega), List.flatMap_append, ← List.append_assoc, ← h1, e2, e1, hs, to_slice_val, to_slice_val, bytes_append, bytes_append,
        le_cast16, List.slice_zero_j, le_six, t.1, t.2]
      simp [term]
    · rw [take_succ! (by omega), Bool.and_eq_true, h3, decide_eq_true_eq, UScalar.lt_equiv, t.1]
      simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, and_assoc]
  · rintro it it' ⟨y, g⟩ e ⟨h1, h2, h3⟩
    simp only [check.context_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [vec_len_val, hl, List.take_length] at h1 h2 h3
    exact ⟨h1, h2, h3⟩

theorem claims_loop (big : 2 ^ 61 ≤ Usize.max) (n : Usize) (c : Slice check.Claim) {x} (h : ClaimsAre c.val x) (few : Few x) (f : Bool) :
    check.context_loop0 ⟨0#usize, Slice.len c⟩ c n (alloc.vec.Vec.new U8) f ⦃ r =>
      bytes r.1.val = x.flatMap Claim.code ∧ r.1.val.length < 2 ^ 50 ∧
      (r.2 = true ↔ f = true ∧ ∀ a ∈ x, a.terms.length < 2 ^ 16 ∧ ∀ t ∈ a.terms, t.1 < n.val) ⦄ := by
  have hl := h.length_eq
  have := few.1
  unfold check.context_loop0
  refine index_loop _ (fun k r => bytes r.1.val = (x.take k).flatMap Claim.code ∧ r.1.val.length ≤ 2 ^ 24 * k ∧
    (r.2 = true ↔ f = true ∧ ∀ a ∈ x.take k, a.terms.length < 2 ^ 16 ∧ ∀ t ∈ a.terms, t.1 < n.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨y, g⟩ hi e ⟨h1, h2, h3⟩
    have hi' : i.val < c.val.length := by simpa using hi
    have t := rel_get h hi'
    have small := few.2 x[i.val]! (by rw [getElem!_pos x _ (by omega)]; exact List.getElem_mem _)
    dsimp only at h1 h2 h3
    simp only [check.context_loop0.body, e, bind_tc_ok, uncurry_apply_pair, slice_at c i hi', MoulinUnaided.fp_value, lift]
    refine spec_bind (shift16) fun k hk => ?_
    step as ⟨y1, e1⟩
    have l1 : y1.val.length = y.val.length + 2 := by rw [e1]; simp
    refine spec_bind (terms_loop big n t small y1 (by omega) _) ?_
    rintro ⟨y2, g2⟩ ⟨e2, l2, f2⟩
    dsimp only at e2 l2 f2
    simp only [uncurry_apply_pair]
    step as ⟨s, hs, hs'⟩
    step as ⟨y3, e3⟩
    refine ⟨_, rfl, ?_, by simp only [e3, List.length_append]; scalar_tac, ?_⟩
    · rw [take_succ! (by omega), List.flatMap_append, ← h1, e3, bytes_append, e2, e1, hs, to_slice_val, to_slice_val, bytes_append,
        le_cast16, List.slice_zero_j, le_six, t.2, vec_len_val, t.1.length_eq]
      simp [Claim.code]; rfl
    · rw [take_succ! (by omega), f2, Bool.and_eq_true, h3, decide_eq_true_eq, UScalar.lt_equiv, vec_len_val, t.1.length_eq, hk]
      simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, and_assoc]
      tauto
  · rintro it it' ⟨y, g⟩ e ⟨h1, h2, h3⟩
    simp only [check.context_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [Slice.len_val, Slice.length, hl, List.take_length] at h1 h2 h3
    exact ⟨h1, by dsimp only; omega, h3⟩

theorem context_spec (big : 2 ^ 61 ≤ Usize.max) (vw) (g n : Usize) (c : Slice check.Claim) {x} (h : ClaimsAre c.val x) (few : Few x) :
    check.context vw g c n ⦃ r => r.map (bytes ·.val) = context (bytes vw.val) g.val n.val x ⦄ := by
  have hl := h.length_eq
  unfold check.context
  refine spec_bind (shift16) fun k hk => ?_
  refine spec_bind (claims_loop big n c h few _) ?_
  rintro ⟨y, f⟩ ⟨e, l, hf⟩
  dsimp only at e l hf
  simp only [lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (labelled_after _ "glaze-lasting/check" (by decide) (by decide) (by simp)) fun x0 h0 => ?_
  refine spec_bind (after_string' _ _ h0 (by simp)) fun x1 h1 => ?_
  refine spec_bind (after_string' _ _ h1 (by simp)) fun x2 h2 => ?_
  refine spec_bind (after_string' _ _ h2 (by simp; omega)) fun x3 h3 => ?_
  rw [decide_eq_true_eq, UScalar.lt_equiv, hk, Slice.len_val, Slice.length, hl] at hf
  unfold context
  split
  · next c =>
    rw [if_pos (hf.1 c)]
    refine spec_bind (after_digest _ h3) fun a ha => (spec_ok _).2 ?_
    simp only [Option.map_some, ha, Glaze.digest, Glaze.stream, Glaze.strings, deref_val, e, to_slice_val, Array.make_val, le_cast8]
    simp
  · next c => rw [if_neg fun d => c (hf.2 d)]; simp
end Refine.GlazeLasting.Check
