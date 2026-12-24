import Refine.ChainLocked.Proof.Base
import Refine.Freshet.Proof.Table.Terms
/-! # wire.rs: the head of a piece -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Freshet (max_eq be_length u32_to_be u64_to_be)
open Refine.Freshet.Spec (be numberAt)
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Spec (cut)
open Refine.Maps prepare
open Refine.Freshet (put_array be_mod number_spec numberAt_lt)
open Refine.RangeKeys (srange sto sfrom bytes_cut bytes_get cut_length)

theorem piece_eq : wire.PIECE = ok 32768#usize := by
  unfold wire.PIECE
  exact Refine.RangeKeys.eq_ok (by step as ⟨r, h⟩; exact UScalar.eq_of_val_eq (by simpa using h))
theorem head_val : wire.HEAD = 27#usize := by unfold wire.HEAD; rfl
theorem max_message : wire.MAX_MESSAGE ⦃ r => r.val = 32795 ⦄ := by
  unfold wire.MAX_MESSAGE
  rw [piece_eq, head_val, bind_tc_ok]
  step as ⟨r, h⟩
  simpa using h
theorem headOf_inj {a b : wire.Head} : headOf a = headOf b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  simp only [headOf, Head.mk.injEq, bytes_inj] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [Std.Array.ext _ _ h1, UScalar.eq_of_val_eq h2, UScalar.eq_of_val_eq h3, UScalar.eq_of_val_eq h4, UScalar.eq_of_val_eq h5]
theorem head_eq_spec (a b : wire.Head) : wire.Head.Insts.CoreCmpPartialEqHead.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  unfold wire.Head.Insts.CoreCmpPartialEqHead.eq
  simp only [array_eq]
  split_ifs <;> simp_all

theorem piece_length (h : Head) (ht : h.term.length = 8) (body : Bytes) (a : ℕ) :
    (h.piece body a).length = 27 + min 32768 (body.length - a) := by
  simp [Head.piece, ht]; omega
theorem piece_spec (hw : Wide) (h : wire.Head) (body : Slice U8) (a : Usize) (hb : Small body.val) (ha : a.val ≤ body.val.length) :
    h.piece body a ⦃ r => ownedOf r = (headOf h).piece (bytesOf body) a.val ⦄ := by
  have w := max_eq hw
  unfold Small at hb
  unfold wire.Head.piece
  simp only [lift, bind_tc_ok, piece_eq, to_vec_eq]
  have l0 : (⟨h.term.to_slice⟩ : alloc.vec.Vec U8).val.length = 8 := by simp
  refine spec_bind (put_array _ _ (by rw [l0]; simp; omega)) fun o1 ⟨h1, l1⟩ => ?_
  rw [l0] at l1
  step with put_array as ⟨o2, h2, l2⟩
  step with put_array as ⟨o3, h3, l3⟩
  step with put_array as ⟨o4, h4, l4⟩
  step as ⟨e, he⟩
  step as ⟨m, hm⟩
  have hm' : m.val = a.val + min 32768 (body.val.length - a.val) := by scalar_tac
  step as ⟨s, hs, ls⟩
  rw [Refine.RangeKeys.slice_eq_cut, show m.val - a.val = min 32768 (body.val.length - a.val) by omega] at hs
  step as ⟨r, hr⟩
  have c1 : (UScalar.cast .U32 body.len).val = body.val.length % 256 ^ 4 := by simp
  have c2 : (UScalar.cast .U32 a).val = a.val % 256 ^ 4 := by simp
  have hc : cut body.val a.val (min 32768 (body.val.length - a.val)) = cut body.val a.val 32768 := by
    simp [Refine.RangeKeys.Spec.cut, List.take_eq_take_iff]
  rw [ownedOf, hr, bytes_append, h4, h3, h2, h1, u64_to_be, u32_to_be, u32_to_be, c1, c2, be_mod, be_mod, hs, hc, bytes_cut]
  simp [Head.piece, headOf, le_one]

theorem read_spec (hw : Wide) (m : Slice U8) : wire.Head.read m ⦃ r => r.map pieceOf = readPiece (bytesOf m) ⦄ := by
  have w := max_eq hw
  unfold wire.Head.read
  simp only [head_val, piece_eq, lift, bind_tc_ok]
  split
  · have : m.val.length < 27 := by scalar_tac
    simp [readPiece]; omega
  have hl : 27 ≤ m.val.length := by scalar_tac
  simp only [Array.to_slice_mut]
  step as ⟨s1, hs1, ls1⟩
  step as ⟨s2, hs2⟩
  step as ⟨b1, hb1⟩
  step as ⟨b2, hb2⟩
  step as ⟨b3, hb3⟩
  step as ⟨e, he⟩
  step as ⟨t, ht⟩
  step as ⟨p, hp⟩
  step as ⟨d, hd, ld⟩
  have bt := numberAt_lt (bytes m.val) 19 4
  have bp := numberAt_lt (bytes m.val) 23 4
  have ct : (UScalar.cast .Usize t).val = numberAt (bytes m.val) 19 4 := by rw [← ht] at bt ⊢; scalar_tac
  have cp : (UScalar.cast .Usize p).val = numberAt (bytes m.val) 23 4 := by rw [← hp] at bp ⊢; scalar_tac
  generalize UScalar.cast .Usize t = total at ct
  generalize UScalar.cast .Usize p = place at cp
  have ht8 : ((Array.repeat 8#usize 0#u8).from_slice s2).val = m.val.take 8 := by
    rw [Array.from_slice_val _ _ (by rw [hs2]; simpa using ls1), hs2, hs1]; simp [List.slice]
  have e0 : readPiece (bytesOf m) = if Piece.Whole ⟨headOf ⟨(Array.repeat 8#usize 0#u8).from_slice s2, e, b1, b2, b3⟩, total.val, place.val,
      bytesOf d⟩ then some (pieceOf (⟨(Array.repeat 8#usize 0#u8).from_slice s2, e, b1, b2, b3⟩, total, place, d)) else none := by
    simp only [readPiece, pieceOf, headOf, bytesOf, ht8, hd, he, ct, cp, bytes_take, bytes_drop, bytes_get, byte_val, hb1, hb2, hb3,
      bytes_length, hl, true_and]
  rw [e0]
  simp only [Piece.Whole, bytes_length]
  step as ⟨r, hr⟩
  have dv : r = 0#usize ↔ 32768 ∣ place.val := by rw [Nat.dvd_iff_mod_eq_zero, ← hr]; scalar_tac
  split
  · have o := Usize.checked_sub_bv_spec total place
    cases hc : Usize.checked_sub total place with
    | none =>
      rw [hc] at o
      simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok, Option.map_none]
      rw [if_neg (by omega)]
    | some v =>
      rw [hc] at o
      simp only [branch_some, bind_tc_ok]
      step as ⟨k, hk⟩
      have hk' : k.val = min (total.val - place.val) 32768 := by scalar_tac
      have e1 : d.len = k ↔ d.val.length = min (total.val - place.val) 32768 := by rw [← hk']; scalar_tac
      have e2 : place < total ↔ place.val < total.val := by scalar_tac
      have e3 : place = 0#usize ↔ place.val = 0 := by scalar_tac
      have := dv.1 ‹_›
      by_cases c1 : d.len = k
      · rw [if_pos c1]
        by_cases c2 : place < total
        · rw [if_pos c2, bind_tc_ok, if_pos rfl, spec_ok, if_pos ⟨this, .inl (e2.1 c2), e1.1 c1⟩]; rfl
        · rw [if_neg c2, bind_tc_ok]
          by_cases c3 : place = 0#usize
          · rw [if_pos (decide_eq_true c3), spec_ok, if_pos ⟨this, .inr (e3.1 c3), e1.1 c1⟩]; rfl
          · rw [if_neg (by simpa using c3), spec_ok, if_neg fun c => c.2.1.elim (fun x => c2 (e2.2 x)) fun x => c3 (e3.2 x)]; rfl
      · rw [if_neg c1, bind_tc_ok, if_neg (by simp), spec_ok, if_neg fun c => c1 (e1.2 c.2.2)]; rfl
  · rw [spec_ok, if_neg (fun c => ‹¬ _› (dv.2 c.1))]; rfl

end Refine.ChainLocked
