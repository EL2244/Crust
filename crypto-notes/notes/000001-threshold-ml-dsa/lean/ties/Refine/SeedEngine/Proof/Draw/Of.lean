import Refine.SeedEngine.Proof.Draw.Base
/-! # Planes of words and lists of residues as vectors -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

theorem wipe_spec {Z : Type} (inst : zeroize.Zeroize Z) (hf : ∀ x, ∃ y, inst.zeroize x = ok y) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := Refine.Mldsa.each_returns inst.zeroize hf v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]
/-- Lane j of the planes, each of w words. -/
def laneIn (m planes w : ℕ) (l : List U64) (j : ℕ) : K := ∑ c ∈ Finset.range planes, bitK (bit l (64 * (c * w) + j)) * zeta m ^ c
theorem bit_plane (l : List U64) (a j : ℕ) : bit l (64 * a + j) = (l[a + j / 64]!).val.testBit (j % 64) := by
  rw [bit_eq, Nat.mul_add_div (by norm_num), Nat.mul_add_mod]

/-- The loop clears the bits past the last lane in the last word of each plane. -/
theorem clear_spec (count planes w : Usize) (all : alloc.vec.Vec U64) (hw : w.val = (count.val + 63) / 64) (h0 : count.val % 64 ≠ 0)
    (hl : all.val.length = planes.val * w.val) :
    draw.of_words_loop0 ⟨0#usize, planes⟩ count all w ⦃ a => a.val.length = planes.val * w.val ∧ ∀ c < planes.val, ∀ j < 64 * w.val,
      bit a.val (64 * (c * w.val) + j) = (decide (j < count.val) && bit all.val (64 * (c * w.val) + j)) ⦄ := by
  unfold draw.of_words_loop0
  have big := all.property
  refine index_loop _ (fun n (a : alloc.vec.Vec U64) => a.val.length = planes.val * w.val ∧ ∀ c < planes.val, ∀ j < 64 * w.val,
      bit a.val (64 * (c * w.val) + j) = ((decide (j < count.val) || decide (n ≤ c)) && bit all.val (64 * (c * w.val) + j)))
    _ _ _ _ (by simp) ⟨hl, by simp⟩ ?_ ?_
  · rintro c it it' a hc e ⟨l, p⟩
    have hcw : (c.val + 1) * w.val ≤ planes.val * w.val := Nat.mul_le_mul_right _ hc
    have e1 : (c.val + 1) * w.val = c.val * w.val + w.val := by ring
    have hp : planes.val ≤ Usize.max := by scalar_tac
    simp only [draw.of_words_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    have h1 : i1.val = 2 ^ (count.val % 64) := by
      rw [h1, hi, Nat.one_shiftLeft]
      exact Nat.mod_eq_of_lt (by rw [U64.size, U64.numBits]; exact Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ (by norm_num)))
    have : 0 < i1.val := by rw [h1]; positivity
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, back, h6, hb⟩
    step as ⟨i7, h7⟩
    refine ⟨_, rfl, by simp [hb, l], fun d hd j hj => ?_⟩
    have e5 : i5.val = c.val * w.val + (w.val - 1) := by rw [h5, h4, h3]; omega
    have hd' : (d + 1) * w.val ≤ planes.val * w.val := Nat.mul_le_mul_right _ hd
    rw [Nat.add_mul, one_mul] at hd'
    have pd := p d hd j hj
    rw [bit_plane] at pd
    rw [hb, bit_plane, alloc.vec.Vec.set_val_eq]
    by_cases x : d * w.val + j / 64 = i5.val
    · have hdc : d = c.val := by
        rcases Nat.lt_trichotomy d c.val with y | y | y
        · have := Nat.mul_le_mul_right w.val (Nat.succ_le_of_lt y); rw [Nat.succ_mul] at this; omega
        · exact y
        · have := Nat.mul_le_mul_right w.val (Nat.succ_le_of_lt y); rw [Nat.succ_mul] at this; omega
      subst hdc
      have e6 : i6 = a.val[c.val * w.val + j / 64]! := by rw [h6, x, getElem!_pos]
      rw [x, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some, h7, UScalar.val_and, Nat.testBit_and, h2, h1,
        Nat.testBit_two_pow_sub_one, e6, pd]
      have : j % 64 < count.val % 64 ↔ j < count.val := by omega
      simp [this, Bool.and_comm]
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm x), ← List.getElem!_eq_getElem?_getD, pd]
      by_cases y : d = c.val
      · subst y
        have : j < count.val := by omega
        simp [this]
      · congr 2; exact decide_eq_decide.2 (by omega)
  · rintro it it' a e ⟨l, p⟩
    simp only [draw.of_words_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l, fun c hc j hj => ?_⟩
    rw [p c hc j hj]
    simp [show ¬ planes.val ≤ c by omega]

theorem of_bits_spec {m} (z : Array k.K 8#usize) (count planes : Usize) (all : alloc.vec.Vec U64) (h1 : 1 ≤ planes.val)
    (hl : all.val.length = planes.val * ((count.val + 63) / 64)) :
    draw.of_words z .Bit count all planes ⦃ d => IsVec m planes.val .Bit count.val d
      (.k ((List.range count.val).map (laneIn m planes.val ((count.val + 63) / 64) all.val))) ⦄ := by
  unfold draw.of_words
  step as ⟨w, hw⟩
  have hw : w.val = (count.val + 63) / 64 := by rw [hw, vec_len_val, hl, Nat.mul_div_cancel_left _ h1]
  simp only [ringEq_eq, bind_tc_ok, decide_true, if_true, core.num.Usize.is_multiple_of, UScalar.is_multiple_of]
  split
  · rename_i h
    have h : count.val % 64 = 0 := by simpa using h
    exact (spec_ok _).2 ⟨rfl, hl, fun c _ i h1 h2 => by omega, rfl⟩
  · rename_i h
    have h : count.val % 64 ≠ 0 := by simpa using h
    refine spec_bind (clear_spec count planes w all hw h (hw ▸ hl)) fun a ⟨l, p⟩ => ?_
    rw [hw] at l p
    refine (spec_ok _).2 ⟨rfl, l, fun c hc i h1 h2 => ?_, List.map_congr_left fun i hi => Finset.sum_congr rfl fun c hc => ?_⟩
    · rw [p c hc i h2]; simp [show ¬ i < count.val by omega]
    · have hi : i < count.val := by simpa using hi
      rw [p c (by simpa using hc) i (by omega)]; simp [hi]

theorem of_k_spec {m} (hm : Degree m) (z : Array k.K 8#usize) (hz : ArePowers m z) (count planes : Usize) (all : alloc.vec.Vec U64)
    (h1 : 1 ≤ planes.val) (hp : planes.val ≤ m) (hl : all.val.length = planes.val * (4 * count.val)) (n : ℕ) :
    draw.of_words z .K count all planes ⦃ d => IsVec m n .K count.val d
      (.k ((List.range count.val).map fun i => ∑ a ∈ Finset.range 256, gen ^ a * laneIn m planes.val (4 * count.val) all.val (256 * i + a))) ⦄ := by
  unfold draw.of_words
  step as ⟨w, hw⟩
  have hw : w.val = 4 * count.val := by rw [hw, vec_len_val, hl, Nat.mul_div_cancel_left _ h1]
  simp only [ringEq_eq, bind_tc_ok, reduceCtorEq, decide_false, Bool.false_eq_true, if_false]
  have big : w.val ≤ Usize.max := by scalar_tac
  have loop : draw.of_words_loop1 ⟨0#usize, count⟩ z all planes w (alloc.vec.Vec.with_capacity k.K count) ⦃ out => elsK out.val =
      (List.range count.val).map fun i => ∑ a ∈ Finset.range 256, gen ^ a * laneIn m planes.val (4 * count.val) all.val (256 * i + a) ⦄ := by
    unfold draw.of_words_loop1
    refine index_loop _ (fun n (out : alloc.vec.Vec k.K) => elsK out.val =
      (List.range n).map fun i => ∑ a ∈ Finset.range 256, gen ^ a * laneIn m planes.val (4 * count.val) all.val (256 * i + a))
      _ _ _ _ (by simp) (by simp [elsK]) ?_ ?_
    · intro i it it' out hi e p
      have lo : out.val.length = i.val := by simpa [elsK] using congrArg List.length p
      simp only [draw.of_words_loop1.body, e, bind_tc_ok]
      step as ⟨j, hj⟩
      refine spec_bind (pack_spec z planes _ w j hm hz h1 hp (by simp [hl, hw]) (by omega)) fun y hy => ?_
      step as ⟨o, ho⟩
      refine ⟨_, rfl, ?_⟩
      rw [ho, List.range_succ, List.map_append, ← p, elsK, List.map_append, List.map_singleton, List.map_singleton, hy, Finset.filter_true_of_mem
        fun a ha => by have := Finset.mem_range.1 ha; omega]
      simp only [hj, hw, deref_val, laneIn, bitK, elsK, show 64 * (4 * i.val) = 256 * i.val by ring]
    · intro it it' out e p
      simp only [draw.of_words_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, p⟩
  refine spec_bind loop fun out p => ?_
  refine spec_bind (wipe_spec _ Refine.Mldsa.u64_returns all) fun _ _ => ?_
  exact (spec_ok _).2 ⟨rfl, by simpa [elsK] using congrArg List.length p, p⟩

theorem of_q_spec (count : Usize) (all : alloc.vec.Vec U32) : draw.of_residues .Residue count all = ok (.Residues all) := by
  simp [draw.of_residues, ringEq_eq]

theorem of_f_spec (count : Usize) (all : alloc.vec.Vec U32) (hl : all.val.length = 11 * count.val) :
    draw.of_residues .F count all ⦃ d => ∃ out, d = .F out ∧ out.val.length = count.val ∧
      ∀ i < count.val, ∀ c < 11, (out.val[i]!).val[c]! = all.val[11 * i + c]! ⦄ := by
  unfold draw.of_residues
  simp only [ringEq_eq, bind_tc_ok, reduceCtorEq, decide_false, Bool.false_eq_true, if_false]
  refine spec_bind (fromElem_spec _ fq.F.ZERO rfl count) fun v hv => ?_
  have big := all.property
  have loop : draw.of_residues_loop ⟨0#usize, count⟩ all v ⦃ out => out.val.length = count.val ∧
      ∀ i < count.val, ∀ c < 11, (out.val[i]!).val[c]! = all.val[11 * i + c]! ⦄ := by
    unfold draw.of_residues_loop
    refine index_loop _ (fun n (out : alloc.vec.Vec fq.F) => out.val.length = count.val ∧
      ∀ i < n, ∀ c < 11, (out.val[i]!).val[c]! = all.val[11 * i + c]!) _ _ _ _ (by simp) ⟨by simp [hv], by simp⟩ ?_ ?_
    · rintro i it it' out hi e ⟨l, p⟩
      have hd := Residue.degree_val
      simp only [draw.of_residues_loop.body, e, bind_tc_ok]
      step as ⟨f, back, hf, hb⟩
      step as ⟨s, back1, hs, hb1⟩
      step as ⟨i1, h1⟩
      step as ⟨s1, g1, g2⟩
      rw [hd] at h1
      have l1 : s1.val.length = 11 * count.val - 11 * i.val := by rw [g1, List.length_drop, hl, h1]
      have : fq.DEGREE.val ≤ s1.length := by rw [hd]; show 11 ≤ s1.val.length; omega
      step as ⟨s2, g3, g4⟩
      have l2 : s2.val.length = 11 := g4.trans hd
      have : s.length = s2.length := by show s.val.length = s2.val.length; rw [hs, l2]; exact f.property
      step as ⟨s3, g5⟩
      refine ⟨_, rfl, by simp [hb, l], fun j hj c hc => ?_⟩
      rw [hb, alloc.vec.Vec.set_val_eq]
      by_cases x : j = i.val
      · subst x
        have : (back1 s3).val = s2.val := by rw [hb1, g5]; exact Array.from_slice_val _ _ l2
        rw [List.getElem!_eq_getElem?_getD (l := out.val.set _ _), List.getElem?_set_self (by omega), Option.getD_some, this, g3, hd,
          List.getElem!_slice _ _ _ _ (by omega), g1, h1]
        simp [List.getElem!_eq_getElem?_getD]
      · rw [List.getElem!_eq_getElem?_getD (l := out.val.set _ _), List.getElem?_set_ne (Ne.symm x), ← List.getElem!_eq_getElem?_getD]
        exact p j (by omega) c hc
    · rintro it it' out e p
      simp only [draw.of_residues_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, p⟩
  refine spec_bind loop fun out p => ?_
  refine spec_bind (wipe_spec _ Refine.Mldsa.u32_returns all) fun _ _ => ?_
  exact (spec_ok _).2 ⟨_, rfl, p⟩

end Refine.SeedEngine.Batch.Proof.Draw
