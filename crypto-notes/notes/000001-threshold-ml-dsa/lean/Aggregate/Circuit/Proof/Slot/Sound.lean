import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Proof.Slot.Helpers
import Aggregate.Circuit.Statement.SlotMeaning

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Ring

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8

theorem sw26 (m : List Octet) : sw m 26 = if 71 < m.length then ones else 0 := by
  unfold sw selWords
  simp only
  rw [List.getD_append_right _ _ _ _ (by simp)]
  have e : ∀ a : ℕ, min 26 (a + (26 - a)) = 26 := fun a => by omega
  simp [e]

theorem row0_sel (m : List Octet) (z : ℕ → W) (h : ∀ x ∈ row0 m, x.Ok z) : z selW = sw m 26 := by
  have := (push_ok [] (kc 0) (kc 0) (wd selW ^^^ kc (sw m 26)) ones z).1 h
  obtain ⟨-, h2⟩ := this
  simp only [eval_kc, eval_xor, eval_wd, and_ones, BitVec.zero_and] at h2
  have := congrArg (· ^^^ sw m 26) h2
  simpa using this.symm

theorem sel_rows (z : ℕ → W) (h : ∀ x ∈ selAnds, x.Ok z) :
    (∀ l < 25, z (tselW l) = z (st l tXof) ^^^ (z selW &&& (z (st l tXof) ^^^ z (st l tMu)))) ∧
    (∀ l < 8, z (xmuW l) = z (st l tMu) ^^^ (z selW &&& (z (st l tMu) ^^^ z (st l tU)))) ∧
    (z selW &&& (z (sL.dW 15) ^^^ (0x7f#64 <<< 56))) &&& (0x7f#64 <<< 56) = 0 := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, ?_⟩
  · have hx := h _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩)))
    rw [pushW_ok] at hx
    simp only [eval_xor, eval_wd, and_ones] at hx
    rw [hx]; simp [← BitVec.xor_assoc]
  · have hx := h _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩)))
    rw [pushW_ok] at hx
    simp only [eval_xor, eval_wd, and_ones] at hx
    rw [hx]; simp [← BitVec.xor_assoc]
  · have hx := h _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
    rw [pushW_ok] at hx
    simp only [eval_xor, eval_wd, eval_kc] at hx
    exact hx.trans BitVec.zero_and

theorem pick0 (a b : W) : a ^^^ ((0 : W) &&& (a ^^^ b)) = a := by simp
theorem pick1 (a b : W) : a ^^^ (ones &&& (a ^^^ b)) = b := by
  rw [ones_eq, show (0xffffffffffffffff#64 : W) = BitVec.allOnes 64 from rfl, BitVec.allOnes_and, ← BitVec.xor_assoc,
    BitVec.xor_self, BitVec.zero_xor]

section Glue
variable (z : ℕ → W)

theorem eval_gcin (g : ℕ) : (gcin g).eval z = gCin (z (mw g)) (z (cw g)) := by
  simp only [gcin, gCx, gMx, gxh, eval_xor, eval_rot, eval_mask, eval_wd, eval_kc, r1, rm2, rm3, gCin, gXH]

theorem eval_gJx (g : ℕ) : (gJx g).eval z = gJ (z (jw g)) := by
  simp only [gJx, eval_xor, eval_wd, eval_kc, gJ, ones_eq]

theorem row1W_ok (g : ℕ) : (row1W g).Ok z ↔ Row1 (z (jw g)) (z (mw g)) (z (cw g)) := by
  rw [row1W, pushW_ok]
  simp only [eval_xor, eval_rot, eval_mask, eval_wd, eval_kc, eval_gcin, eval_gJx, gxx, gMx, gCx, r1, r2,
    and_ones, Row1, row1And, gX]

theorem row2W_ok (p : ℕ) : (row2W p).Ok z ↔
    Row2 (z (jw (2 * p))) (z (mw (2 * p))) (z (cw (2 * p))) (z (jw (2 * p + 1))) (z (mw (2 * p + 1))) (z (cw (2 * p + 1))) := by
  rw [row2W, pushW_ok]
  simp only [eval_xor, eval_rot, eval_mask, eval_wd, eval_kc, eval_gJx, gAx, gBx, gxx, gMx, gCx, r2, rm1, rm2,
    and_ones, Row2, row2And, gA, gB, gX]
  constructor <;> intro h <;> rw [h] <;> rfl

theorem eval_w1x (g : ℕ) : (w1x g).eval z = laneT z g := by
  simp only [w1x, eval_xor, eval_rot, eval_mask, eval_wd, eval_kc, eval_gcin, eval_gJx, gxh, gCx, rm1, rm2,
    rm3, gW1, gXH, laneT]

theorem glueAnds_ok : (∀ x ∈ glueAnds, x.Ok z) → GlueT z := by
  simp only [glueAnds, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
    forall_exists_index, and_imp]
  intro h
  refine ⟨fun g hg => ?_, fun p hp => (row2W_ok z p).1 (h _ p hp (Or.inr (Or.inr rfl)))⟩
  rcases Nat.even_or_odd g with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · have := (row1W_ok z (2 * p)).1 (h _ p (by omega) (Or.inl (by rw [two_mul])))
    rwa [two_mul] at this
  · exact (row1W_ok z (2 * p + 1)).1 (h _ p (by omega) (Or.inr (Or.inl rfl)))

end Glue

theorem u2_length : u2.length = 7 := by
  unfold u2; exact length_sponge _ _ _ _ (by simp)
theorem u3_length : u3.length = 1 := by
  unfold u3; exact length_sponge _ _ _ _ (by simp)

theorem slot_ct (z : ℕ → W) (hu2 : ∀ u ∈ u2, u.Ok tl z) :
    Shake.shake256 (bytesToBits (muB z ++ w1B z)) 48 = ctB z := by
  have lmu : (muB z).length = 8 * 8 := wbytes_length _ _ _
  have lw1 : (w1B z).length = 8 * 96 := by rw [w1B, lanesBytes_length]
  have hlen : (muB z ++ w1B z).length = 832 := by rw [List.length_append, lmu, lw1]
  unfold u2 at hu2
  have := sponge_shake tl 2 ((List.range 8).map (fun l => wd (xmuW l)) ++ (List.range 96).map w1x) (muB z ++ w1B z) z
    (by rw [List.length_append, List.length_map, List.length_range, List.length_map, List.length_range, hlen])
    (fun k hk i hi _ => by
      refine congrArg (fun v => BitVec.getLsbD v i) ?_
      by_cases hk8 : k < 8
      · rw [getD_words z _ 8 _ k hk8, Shake.laneOf_append _ _ lmu k, if_pos hk8]; rfl
      · rw [getD_rest z _ 8 _ k (by omega), Shake.laneOf_append _ _ lmu k, if_neg hk8]
        have hk' : k - 8 < 96 := by
          rw [List.length_append, List.length_map, List.length_range, List.length_map, List.length_range] at hk
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk', Option.map_some,
          Option.getD_some, eval_w1x, w1B, Shake.laneOf_lanesBytes _ hk'])
    (by rw [hlen]; exact hu2) (show 48 ≤ 136 by norm_num)
  rw [this, show (48 : ℕ) = 8 * 6 from rfl, Shake.lanesBytes_take _ (by norm_num), ctB, wbytes]
  refine Shake.lanesBytes_congr fun l _ => ?_
  rw [Shake.nBlocks, hlen]
  rfl

theorem slot_absorb (z : ℕ → W) (hu3 : ∀ u ∈ u3, u.Ok tl z) :
    state tl z tXof = Shake.absorbLanes (Shake.padLanes (ctB z)) := by
  have lct : (ctB z).length = 48 := by rw [ctB, wbytes_length]
  unfold u3 at hu3
  have := sponge_state tl 9 ((List.range 6).map fun l => wd (st l tCt)) (ctB z) z
    (by rw [List.length_map, List.length_range, lct]) (fun k hk i hi _ => by
      refine congrArg (fun v => BitVec.getLsbD v i) ?_
      rw [List.length_map, List.length_range] at hk
      exact lanes_of_words z _ 6 k hk)
    (by rw [lct]; exact hu3)
  rw [← this, Shake.nBlocks, lct]
  rfl

end Aggregate.Circuit.Rounds.Circ.Slot
