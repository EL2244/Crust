import Refine.SeedEngine.Proof.Tree.Base
import Refine.SeedEngine.Proof.Hash
import SeedEngine.Proof.TreeList
import SeedEngine.Proof.TreeOrders
/-! # The chain of coins -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

theorem label_link : Label "seed-engine/link" := by unfold Label text; decide
theorem cast_byte (x : Usize) : bytes [UScalar.cast .U8 x] = le 1 x.val := by
  rw [bytes_cons, bytes_nil, ← le_one]
  simp only [le, List.range_one, List.map_cons, List.map_nil, pow_zero, Nat.div_one, UScalar.cast_val_eq]
  congr 1
  exact Fin.ext (by simp [UScalarTy.numBits])
theorem le_two_mod (x : ℕ) : le 2 (x % 2 ^ 16) = le 2 x := by
  simp only [le, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil]
  congr 2
  · exact Fin.ext (by simp)
  · exact Fin.ext (by simp; omega)
theorem wipe_part (v : alloc.vec.Vec U8) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := by
  have all : ∀ l : List U8, ∃ m, zeroize.each (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize l = ok m := fun l => by
    induction l with
    | nil => exact ⟨_, rfl⟩
    | cons x l ih =>
      obtain ⟨m, e⟩ := ih
      rw [zeroize.each, e]
      exact ⟨_, by simp [zeroize.Zeroize.Blanket.zeroize]; rfl⟩
  obtain ⟨m, e⟩ := all v.val
  simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e, bind_tc_ok, spec_ok]
theorem next_spec {c g p listed i} (h : Chained c g p listed i) (hi : i < Usize.max) (part : Slice k.K) (h2 : 2 ≤ part.val.length)
    (e : listed i = (elK part.val[0]!, elK part.val[1]!)) :
    link.tree.Coins.next c part ⦃ z c' => elK z = linkCoin g p listed i ∧ Chained c' g p listed (i + 1) ⦄ := by
  obtain ⟨hg, ho, hp, hh, hr⟩ := h
  have big := @usize_big
  unfold link.tree.Coins.next
  simp only [hr, if_true]
  step as ⟨k1, hk1⟩
  step with encodeK_spec k1 (alloc.vec.Vec.with_capacity U8 64#usize) (by simp; omega) as ⟨p2, hp2⟩
  step as ⟨k2, hk2⟩
  have l2 : p2.val.length = 32 := by simpa [kBytes] using congrArg List.length hp2
  step with encodeK_spec k2 p2 (by omega) as ⟨p3, hp3⟩
  step as ⟨j, hj⟩
  simp only [lift, bind_tc_ok]
  step with oracle_spec _ _ label_link as ⟨s6, hs6⟩
  replace hs6 : Mldsa.Gives s6 (linkTape g p i (linkDigest g p listed i) (listed i)) 0 := by
    convert hs6 using 2
    have e2 : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 j)).val = le 2 (i + 1) := by
      rw [u16_to_le, UScalar.cast_val_eq, hj, hp]; exact le_two_mod _
    have e1 := cast_byte c.owner
    have e3 : bytes p3.val = kBytes (listed i).1 ++ kBytes (listed i).2 := by
      simp only [hp3, hp2, e, hk1, hk2, getElem!_pos part.val 0 (by omega), getElem!_pos part.val 1 (by omega)]
      simp
    rw [linkTape, ← e3, ← e2, ← hh, ← ho, ← e1, ← hg]
    simp [joined, Rust.parts]
  simp only [Array.to_slice_mut]
  step with Refine.Mldsa.squeeze_spec _ _ hs6 as ⟨s8, s9, l9, b9, g8⟩
  step with wipe_part p3
  step with drawK_spec _ g8 as ⟨z, s10, hz, g10⟩
  have l : c.h.to_slice.val.length = 64 := by simp
  rw [l] at l9 b9 hz
  refine ⟨hz, hg, ho, by rw [← hp]; exact hj, ?_, rfl⟩
  rw [linkDigest, ← b9]
  simp [Array.from_slice, l9]
theorem advance_spec (c : k.K) (part : Slice k.K) (u s : k.K) (h2 : 2 ≤ part.val.length) : link.tree.advance c part u s ⦃ r =>
    elK r = elK c + (elK u + elK s) * elK part.val[0]! + (elK u + elK s ^ 2) * elK part.val[1]! ⦄ := by
  unfold link.tree.advance
  step*
  simp only [*, getElem!_pos part.val 0 (by omega), getElem!_pos part.val 1 (by omega)]
  ring
theorem list_spec {c g p listed i} (h : Chained c g p listed i) (hi : i < Usize.max) (part : Array k.K 2#usize) (masks : Slice k.K)
    (x : k.K) (u : Option k.K) (h2 : 2 ≤ masks.val.length)
    (e : listed i = (elK part.val[0]! + elK masks.val[0]!, elK part.val[1]! + elK masks.val[1]!)) :
    link.tree.Coins.list c part masks x u ⦃ r c' => r.1 = part ∧ elK r.2 = linkCoin g p listed i ∧ Chained c' g p listed (i + 1) ⦄ := by
  unfold link.tree.Coins.list
  have lp : part.val.length = 2 := part.property
  step as ⟨k1, h1⟩
  step as ⟨k2, h2'⟩
  step as ⟨k3, h3⟩
  step as ⟨k4, h4⟩
  step as ⟨k5, h5⟩
  step as ⟨k6, h6⟩
  simp only [lift, bind_tc_ok]
  have ha : (Array.make 2#usize [k3, k6]).val = [k3, k6] := rfl
  step with next_spec h hi (Array.make 2#usize [k3, k6]).to_slice (by simp [ha]) (by
    simp only [e, to_slice_val, ha, getElem!_pos part.val 0 (by omega), getElem!_pos part.val 1 (by omega),
      getElem!_pos masks.val 0 (by omega), getElem!_pos masks.val 1 (by omega)]
    simp [*]) as ⟨z, c', hz, hc⟩
  exact ⟨hz, hc⟩
/-- The digests and coins read earlier parts alone. -/
theorem linkDigest_congr {g p} {l l' : ℕ → K × K} {i : ℕ} (h : ∀ j < i, l j = l' j) : linkDigest g p l i = linkDigest g p l' i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [linkDigest, linkDigest, ih fun j hj => h j (by omega), h i (by omega)]
theorem linkCoin_congr {g p} {l l' : ℕ → K × K} {i : ℕ} (h : ∀ j ≤ i, l j = l' j) : linkCoin g p l i = linkCoin g p l' i := by
  rw [linkCoin, linkCoin, linkDigest_congr fun j hj => h j (le_of_lt hj), h i le_rfl]
theorem chained_congr {c g p} {l l' : ℕ → K × K} {i : ℕ} (h : Chained c g p l i) (e : ∀ j < i, l j = l' j) : Chained c g p l' i :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans (linkDigest_congr e), h.2.2.2.2⟩
theorem coins_holds : Coins :=
  ⟨fun g owner listed => by simp [link.tree.Coins.new, Chained, linkDigest], fun _ _ _ _ _ part h hi h2 e => next_spec h hi part h2 e⟩

end Refine.SeedEngine.Proof
