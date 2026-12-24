-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Oracle
import Refine.Aggregate.Proof.Check.MathOpen
import Rust.Std.SpecIter
import Rust.FlatVerifyRegistered.Funs.Statement
/-! # Bytes as words -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate Refine.Aggregate.Oracle Refine.Flat aggregate_flat_verify_registered
open Common (Bytes)
open Aggregate.Reader (wordsOf)

theorem word_of (a : Array U8 8#usize) (b : Bytes) (i : ℕ) (h : 8 * i < b.length)
    (e : bytes a.val = (b.drop (8 * i)).take 8) : wd (core.num.U64.from_le_bytes a) = (wordsOf b).getD i 0 := by
  have z : (0 : Word) = BitVec.toFin (0 : BitVec 64) := rfl
  rw [wordsOf, z, List.getD_map, chunks8_getD i _ h, leWord_number]
  apply Fin.ext
  show (core.num.U64.from_le_bytes a).val = (BitVec.ofNat 64 _).toNat
  rw [← e, show bytes a.val = Rust.bytes a.val from rfl, BitVec.toNat_ofNat, ← Rust.u64_from_le,
    Nat.mod_eq_of_lt (by scalar_tac)]

theorem put_eights_spec (out : alloc.vec.Vec U64) (c : Slice (Array U8 8#usize)) (h : out.length + c.length ≤ Usize.max) :
    statement.put_eights out c ⦃ r => wds r.val = wds out.val ++ c.val.map fun a => wd (core.num.U64.from_le_bytes a) ⦄ := by
  unfold statement.put_eights statement.put_eights_loop
  refine Rust.range_loop _ c.val.length (fun i s =>
    wds s.val = wds out.val ++ (c.val.take i).map fun a => wd (core.num.U64.from_le_bytes a)) _ _ _ (by simp) (by simp)
    (by simp) ?_ ?_
  · intro i it it' s hi e hI
    have hl := congrArg List.length hI
    simp only [List.length_append, wds_length, List.length_map, List.length_take] at hl
    simp only [statement.put_eights_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    simp only [lift, bind_tc_ok]
    step as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv, wds_append, hI, List.take_succ_eq_append_getElem hi, List.map_append, List.append_assoc, ha]
    rfl
  · intro it s e hI
    simp only [statement.put_eights_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩

theorem put_words_spec (out : alloc.vec.Vec U64) (b : Slice U8) (h8 : 8 ∣ b.length) (h : out.length + b.length / 8 ≤ Usize.max) :
    statement.put_words out b ⦃ r => wds r.val = wds out.val ++ wordsOf (bytes b.val) ⦄ := by
  obtain ⟨c, rest, e, hc⟩ := Rust.as_chunks_spec 8#usize (by decide) b
  replace hc : c.val.map (·.val) = (List.range (b.val.length / 8)).map fun j => (b.val.drop (8 * j)).take 8 := hc
  have lc : c.val.length = b.val.length / 8 := by simpa using congrArg List.length hc
  have h8 : 8 ∣ b.val.length := h8
  unfold statement.put_words
  simp only [e, bind_tc_ok]
  refine spec_mono (put_eights_spec out c (by simp only [Slice.length] at h ⊢; omega)) fun r hr => ?_
  rw [hr]
  congr 1
  have lw := Refine.Aggregate.Math.Check.length_wordsOf (bytes b.val)
  rw [bytes_length] at lw
  refine List.ext_getElem (by rw [List.length_map, lw]; omega) fun i h1 h2 => ?_
  have hi : i < c.val.length := by simpa using h1
  have := congrArg (·[i]?) hc
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range (hi.trans_eq lc), Option.map_some,
    Option.some.injEq] at this
  rw [List.getElem_map, ← List.getD_eq_getElem _ 0 h2]
  refine word_of _ _ i (by rw [bytes_length]; omega) ?_
  rw [this]
  simp [bytes, List.map_take, List.map_drop]

theorem formatted_spec (ctx text : Slice U8) (h : ctx.length ≤ 255 → ctx.length + text.length + 2 ≤ Usize.max) :
    statement.formatted ctx text ⦃ r => r.map (fun v => bytes v.val) =
      if ctx.length ≤ 255 then some (0 :: .ofNat _ ctx.length :: (bytes ctx.val ++ bytes text.val)) else none ⦄ := by
  simp only [Slice.length] at h ⊢
  unfold statement.formatted
  dsimp only
  split
  · rw [if_neg (by scalar_tac)]
    exact (spec_ok _).2 rfl
  · have hc : ctx.val.length ≤ 255 := by scalar_tac
    replace h := h hc
    rw [if_pos hc]
    step as ⟨v, hv⟩
    simp only [lift, bind_tc_ok]
    have lv : v.val.length = 1 := by simp [hv]
    step as ⟨v1, h1⟩
    have l1 : v1.val.length = 2 := by simp [h1, lv]
    step with Rust.extend_spec as ⟨v2, h2⟩
    have l2 : v2.val.length = 2 + ctx.val.length := by simp [h2, l1]
    step with Rust.extend_spec as ⟨v3, h3⟩
    rw [Option.map_some, h3, h2, h1, hv]
    have e : byte (UScalar.cast .U8 ctx.len) = Fin.ofNat 256 ctx.val.length := by
      apply Fin.ext
      show (UScalar.cast .U8 ctx.len).val = ctx.val.length % 256
      rw [UScalar.cast_val_eq]
      simp
    simp [bytes, e]
    rfl

end Refine.FlatRegistered.Code
