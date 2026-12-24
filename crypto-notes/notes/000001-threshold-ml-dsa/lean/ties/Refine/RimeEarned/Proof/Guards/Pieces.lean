import Refine.RimeEarned.Proof.Pieces.Shares.All
import Refine.RimeEarned.Statement.Guards
/-! # The test of held on replicated pieces -/
noncomputable section
namespace Refine.RimeEarned.Guards
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Under)
open RimeCappedAny (Parties holding whole)
open Basics
set_option linter.unusedSectionVars false
open rime_earned.pieces Pieces Pieces.Sh Signed
variable [rime_earned.Ext] {φ : Fns}
theorem pieces_refuse (x : shares.Shares) (g : group.Group) (j set k) (h : shares.Shares.impl.held x g x.kept.deref = ok k)
    (hk : k ≠ x.seal) : shares.Shares.form x g j set = ok (.Err .Nobody) := by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (same_spec (Array.to_slice k) (Array.to_slice x.seal))
  unfold shares.Shares.form shares.Shares.holds
  simp only [h, bind_tc_ok, index_full, e]
  rw [if_neg fun c : b = true => hk (Aeneas.Std.Array.ext _ _ (by simpa using hb.1 c)), ite_self]
theorem pieces_named (x : shares.Shares) (g : group.Group) (j set) (h : j ≠ x.i) : shares.Shares.form x g j set = ok (.Err .Nobody) := by
  unfold shares.Shares.form
  rw [if_pos (by simpa using h)]
theorem wide_le (u : Usize) : bytes (core.num.U64.to_le_bytes (UScalar.cast .U64 u)).val = le 8 u.val := by
  rw [u64_to_le]; congr 1; simp
theorem lists_bytes (sx : shares.Shares) (h : sx.places.val.length = sx.sets.val.length) (hl : sx.sets.val.length ≤ 2 ^ 16) :
    shares.Shares.lists sx ⦃ r => r.val.length ≤ 2 ^ 21 ∧ bytes r.val = le 8 sx.held.val ++ (List.range sx.sets.length).flatMap
      fun a => le 8 (sx.sets.val[a]!).val ++ le 8 (sx.places.val[a]!).val ⦄ := by
  have := @usize_big
  unfold shares.Shares.lists shares.Shares.lists_loop
  simp only [lift, bind_tc_ok]
  step as ⟨out, ho⟩
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => y.val.length = 8 + 16 * k ∧ bytes y.val = le 8 sx.held.val ++ (List.range k).flatMap
    fun a => le 8 (sx.sets.val[a]!).val ++ le 8 (sx.places.val[a]!).val) _ _ _ _ (by simp)
    ⟨by simp [ho], by rw [ho, Array.val_to_slice, wide_le]; simp⟩ ?_ ?_
  · rintro a it it' y ha e ⟨ly, hy⟩
    have ha : a.val < sx.sets.val.length := by simpa using ha
    simp only [shares.Shares.lists_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (vec_read _ a ha) fun u hu => spec_bind (extend_spec _ _ (by simp; omega)) fun y1 h1 => ?_
    refine spec_bind (vec_read _ a (by omega)) fun u' hu' => spec_bind (extend_spec _ _ (by simp [h1]; omega)) fun y2 h2 => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp [h2, h1]; omega, ?_⟩
    rw [h2, h1, bytes_append, bytes_append, hy, Array.val_to_slice, Array.val_to_slice, wide_le, u64_to_le, hu, hu', List.range_succ,
      List.flatMap_append, List.flatMap_singleton]
    simp only [List.append_assoc]
  · rintro it it' y e ⟨ly, hy⟩
    simp only [shares.Shares.lists_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp at ly; omega, by simpa using hy⟩
theorem pieces_read (C : Computes φ) (sx : shares.Shares) (g : group.Group) (kept : Slice SignedPoly) (r : alloc.vec.Vec U8)
    (h : sx.places.val.length = sx.sets.val.length) (hl : sx.sets.val.length ≤ 2 ^ 16) (hp : sx.pairs.val.length ≤ 2 ^ 10)
    (hs : sx.seeds.val.length ≤ 2 ^ 21) (hk : kept.val.length ≤ 2 ^ 11) (er : g.row.record = ok r) (lr : r.val.length ≤ 2 ^ 10) :
    shares.Shares.impl.held sx g kept ⦃ (bytes ·.val = φ.H "held" (piecesHeld sx (bytes g.gid.val) kept.val (bytes r.val)) 32) ⦄ := by
  have := @usize_big
  unfold shares.Shares.impl.held
  simp only [lift, bind_tc_ok, index_full, er]
  refine spec_bind (h_spec _ "held" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨k1, l1⟩ => ?_
  have l1 : f1.input.length = 72 := by rw [l1, l0]; simp
  refine spec_bind (word_spec k1 _ (by omega)) fun f2 ⟨k2, l2⟩ => ?_
  refine spec_bind (part_spec k2 _ (by rw [l2, l1]; simp; omega)) fun f3 ⟨k3, l3⟩ => ?_
  have l3 : f3.input.length = 154 := by rw [l3, l2, l1]; simp
  refine spec_bind (part_spec k3 _ (by rw [l3]; simp; omega)) fun f4 ⟨k4, l4⟩ => ?_
  have l4 : f4.input.length = 194 := by rw [l4, l3]; simp
  refine spec_bind (part_spec k4 _ (by rw [l4]; simp [Slice.length]; omega)) fun f5 ⟨k5, l5⟩ => ?_
  have l5 : f5.input.length ≤ 2 ^ 11 := by rw [l5, l4]; simp [Slice.length]; omega
  refine spec_bind (part_spec k5 _ (by simp only [Slice.length, deref_val]; omega)) fun f6 ⟨k6, l6⟩ => ?_
  have l6 : f6.input.length ≤ 2 ^ 22 := by rw [l6]; simp only [Slice.length, deref_val]; omega
  refine spec_bind (words_spec _ (n := kept.val.length) ⟨rfl, fun _ _ => rfl⟩ hk) fun w ⟨ew, lw⟩ => ?_
  refine spec_bind (part_spec k6 _ (by simp only [Slice.length, deref_val]; omega)) fun f7 ⟨k7, l7⟩ => ?_
  have l7 : f7.input.length ≤ 2 ^ 23 := by rw [l7]; simp only [Slice.length, deref_val]; omega
  refine spec_bind (lists_bytes sx h hl) fun v ⟨lv, ev⟩ =>
    spec_bind (part_spec k7 _ (by simp only [Slice.length, deref_val]; omega)) fun f8 ⟨k8, l8⟩ => ?_
  have l8 : f8.input.length ≤ 2 ^ 24 := by rw [l8]; simp only [Slice.length, deref_val]; omega
  refine spec_bind (part_spec k8 _ (by simp only [Slice.length, deref_val]; omega)) fun f9 ⟨k9, _⟩ => ?_
  refine spec_mono (secret_spec C k9 _) fun a e => ?_
  simp only [deref_val, Array.val_to_slice] at e ew
  rw [e, ew, ev]; rfl
end Refine.RimeEarned.Guards
