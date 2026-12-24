import Refine.RimeEarned.Statement.FixedHeld
import Refine.RimeEarned.Proof.FixedSet.Piece
import Refine.RimeEarned.Proof.Pieces.Shares.All
/-! # The digests of a key of a fixed set -/
noncomputable section
namespace Refine.RimeEarned.FixedSet
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
theorem brief_any (C : Computes φ) (g : group.Group) (j key) (r : alloc.vec.Vec U8) (er : g.row.record = ok r) (lr : r.val.length ≤ 2 ^ 10) :
    recover.brief g j key ⦃ (bytes ·.val = φ.H "paired" [bytes g.gid.val, le 2 j.val, bytes key.val, bytes r.val] 32) ⦄ := by
  have := @usize_big
  unfold recover.brief
  simp only [lift, bind_tc_ok, er]
  refine spec_bind (h_spec _ "paired" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨k1, l1⟩ => ?_
  have l1 : f1.input.length = 72 := by rw [l1, l0]; simp
  refine spec_bind (word_spec k1 _ (by omega)) fun f2 ⟨k2, l2⟩ => ?_
  refine spec_bind (part_spec k2 _ (by rw [l2, l1]; simp; omega)) fun f3 ⟨k3, l3⟩ => ?_
  have l3 : f3.input.length ≤ 2 ^ 11 := by rw [l3, l2, l1]; simp
  refine spec_bind (part_spec k3 _ (by simp only [Slice.length, deref_val]; omega)) fun f4 ⟨k4, _⟩ => ?_
  refine spec_mono (secret_spec C k4 _) fun a e => ?_
  simp only [deref_val, Array.val_to_slice] at e
  rw [e]; rfl
theorem held_any (C : Computes φ) (g : group.Group) (j key) (v : Slice (Array I32 256#usize)) (hv : v.length ≤ 2 ^ 11) :
    recover.held g j key v ⦃ (bytes ·.val = φ.H "held" [bytes g.gid.val, le 2 j.val, bytes key.val,
      (List.range (256 * v.length)).flatMap fun p => le 4 (((v.val[p / 256]!).val[p % 256]!).val % 2 ^ 32).toNat] 32) ⦄ := by
  have := @usize_big
  unfold recover.held
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "held" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨k1, l1⟩ => ?_
  have l1 : f1.input.length = 72 := by rw [l1, l0]; simp
  refine spec_bind (word_spec k1 _ (by omega)) fun f2 ⟨k2, l2⟩ => ?_
  refine spec_bind (part_spec k2 _ (by rw [l2, l1]; simp; omega)) fun f3 ⟨k3, l3⟩ => ?_
  have l3 : f3.input.length ≤ 2 ^ 11 := by rw [l3, l2, l1]; simp
  have hv : v.val.length ≤ 2 ^ 11 := hv
  refine spec_bind (Pieces.Sh.words_spec _ (n := v.val.length) ⟨rfl, fun _ _ => rfl⟩ hv) fun w ⟨ew, lw⟩ => ?_
  refine spec_bind (part_spec k3 _ (by simp only [Slice.length, deref_val]; omega)) fun f4 ⟨k4, _⟩ => ?_
  refine spec_mono (secret_spec C k4 _) fun a e => ?_
  simp only [deref_val, Array.val_to_slice] at e
  rw [e, ew]; rfl
theorem same32 (a b : Array U8 32#usize) : wipe.same a.to_slice b.to_slice = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (same_spec a.to_slice b.to_slice)
  rw [e]; congr 1
  exact Bool.eq_iff_iff.2 (h.trans (Iff.trans (show _ ↔ a = b from ⟨fun c => Aeneas.Std.Array.ext _ _ (by simpa using c), fun c => c ▸ rfl⟩) decide_eq_true_iff.symm))
theorem full32 (a : Array U8 32#usize) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
theorem paired_eq {x : recover.Piece} {g j k} (h : recover.brief g j x.key = ok k) : x.paired g j = ok (decide (k = x.short)) := by
  unfold recover.Piece.paired; simp only [h, bind_tc_ok, full32]; exact same32 k x.short
theorem holds_eq {x : recover.Piece} {g j s} (h : recover.held g j x.key x.x.deref = ok s) : x.holds g j = ok (decide (s = x.seal)) := by
  unfold recover.Piece.holds; simp only [h, bind_tc_ok, full32]; exact same32 s x.seal
/-- Under the digests of its own values, a piece on a row of its kind passes both tests. -/
theorem sealed_piece {x : recover.Piece} {g : group.Group} {j} (hk : g.row.kind = .Fixed) (h : recover.brief g j x.key = ok x.short)
    (h' : recover.held g j x.key x.x.deref = ok x.seal) : signer.Signer.sound ⟨g, j, .Fixed x⟩ = ok true ∧
      ∀ set, signer.Signer.form ⟨g, j, .Fixed x⟩ set = (x.parts g >>= fun f => ok (.Ok f)) := by
  refine ⟨?_, fun _ => ?_⟩
  · unfold signer.Signer.sound; simp only [hk, kind_eq, bind_tc_ok, decide_true, if_true, paired_eq h]
  · show x.form g j = _
    unfold recover.Piece.form; simp only [paired_eq h, holds_eq h', bind_tc_ok, decide_true, if_true]
theorem digests_return (C : Computes φ) {g : group.Group} (h : IsRow g.row ρ) (j key) (v : Slice (Array I32 256#usize)) (hv : v.length ≤ 2 ^ 11) :
    (∃ k, recover.brief g j key = ok k) ∧ ∃ s, recover.held g j key v = ok s := by
  obtain ⟨r, er, -, lr⟩ := spec_imp_exists (RimeEarned.record_spec h)
  obtain ⟨k, e, -⟩ := spec_imp_exists (brief_any C g j key r er lr)
  obtain ⟨s, e', -⟩ := spec_imp_exists (held_any C g j key v hv)
  exact ⟨⟨k, e⟩, s, e'⟩
omit [rime_earned.Ext] in
theorem fixed_held : FixedHeld := fun _ C => ⟨fun g j key r er lr => brief_any C g j key r er lr, held_any C, fun x g j k s h h' c => funext fun _ => by
  show x.form g j = _
  unfold recover.Piece.form
  simp only [paired_eq h, holds_eq h', bind_tc_ok, decide_eq_true_eq]
  rcases c with c | c <;> simp [c]⟩
end Refine.RimeEarned.FixedSet
