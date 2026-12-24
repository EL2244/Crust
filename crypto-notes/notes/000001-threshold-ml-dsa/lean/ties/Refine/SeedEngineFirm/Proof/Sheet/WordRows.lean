import Refine.SeedEngineFirm.Proof.Sheet.Word
/-! # The call on the word of a tally -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Book IsRows IsBook overTwo)
open seed_engine.firm.account.sheet (Sheet)
open Refine.SeedEngine.Batch.Proof.Relay (branch_ok branch_err passed_on)

theorem low_bits {U n : ℕ} : U >>> n = 0 ↔ U < 2 ^ n := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]; simp
theorem mem_lt {U n j : ℕ} (hU : U < 2 ^ n) (h : U.testBit j) : j < n := by
  by_contra c
  rw [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  cases h
theorem mem_members {U j : ℕ} : j ∈ members U ↔ j < 32 ∧ U.testBit j := by simp [SeedEngine.members]
theorem wordRows_of (H : Wholes) (C : WordCalls) : WordRows := by
  intro W X aes hX s p keys rid g round U rings ring claim v h ⟨ht, r1, r2⟩ hk hc t i title row
  obtain ⟨e1, e2, -⟩ := h.fixed
  have n31 := ht.2.2.1
  have := umax W
  have stop {c : Prop} [Decidable c] {Q : _ → _ → Prop} (hc : ¬ c) : (ok (.Err .Order, s) : Result (core.result.Result Unit Abort × Sheet)) ⦃ r s' =>
    if c then Q r s' else r = .Err .Order ∧ s' = s ⦄ := (spec_ok _).2 (by simp [hc])
  unfold firm.account.sheet.Sheet.word
  dsimp only
  refine spec_bind (Pₘ := fun x => x.1 = s.terms ∧ x.2.1 = s.terms ∧ (x.2.2 = true ↔ p.j ∈ members U.val ∧ U.val < 2 ^ t.n.val ∧ rings.val.length ≤ 3)) ?_ ?_
  · rw [mem_members, ← e2]
    split
    · step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      have e := bit_one ha hb
      split
      · step as ⟨c, hc⟩
        have on : U.val.testBit s.j.val := by cases q : U.val.testBit s.j.val <;> simp_all
        have e' : c = 0#u32 ↔ U.val < 2 ^ t.n.val := by rw [← low_bits, show t.n = s.terms.n by rw [e1], ← hc]; simp [nums]
        split <;> simp_all [nums]
      · have off : ¬ U.val.testBit s.j.val := fun q => by simp_all [nums]
        simp [off]
    · simp_all [nums]
  rintro ⟨_, _, good⟩ ⟨rfl, rfl, hg⟩
  dsimp only at hg
  refine spec_bind (listed_spec (e1 ▸ ht) rings ring good) ?_
  rintro ⟨asks, wanted, a, g1⟩ ⟨l1, l2, l3, l4⟩
  simp only [uncurry_apply_pair]
  split
  swap
  · exact stop (by tauto)
  obtain ⟨c0, c1, c2⟩ := l1.1 ‹_›
  obtain ⟨c3, c4, c5⟩ := hg.1 c0
  have l4 : a.val = i := l4 ‹_›
  split
  · exact stop fun c => by have := List.idxOf_lt_length_of_mem c.2.2.2.2.2.1; scalar_tac
  have c6 : ring ∈ rings.val := by by_contra c; have := List.idxOf_eq_length c; scalar_tac
  have li : i < rings.val.length := List.idxOf_lt_length_of_mem c6
  refine spec_bind (count_members_spec U) fun n hn => ?_
  simp only [lift, bind_tc_ok]
  have f15 : s.terms.f.val ≤ 15 := by have := ht.2.1; rw [e1]; omega
  step as ⟨k, hk'⟩
  rw [e1] at hk'
  split
  · exact stop fun c => by have := c.2.2.1; scalar_tac
  have c7 : 2 * t.f.val < (members U.val).card := by scalar_tac
  refine spec_bind (fits_spec h keys) fun b hb => ?_
  split
  swap
  · exact stop (by tauto)
  simp only [if_pos (show p.j ∈ members U.val ∧ U.val < 2 ^ t.n.val ∧ 2 * t.f.val < (members U.val).card ∧ rings.val.length ≤ 3 ∧ rings.val.Nodup ∧
    ring ∈ rings.val ∧ (∀ a ∈ rings.val, a ∈ five) ∧ p.owner = ownerOf keys from ⟨c3, c4, c7, c5, c1, c6, c2, hb.1 ‹_›⟩)]
  have l : s.named.val.length = p.named.length := by rw [← h.fixed.2.2.2, bytes_length]
  refine spec_bind (add_bytes W _ _ (by simp; omega)) fun v0 ⟨a0, b0⟩ => spec_bind (add_bytes W _ _ (by simp at b0 ⊢; omega)) fun v1 ⟨a1, b1⟩ => ?_
  refine spec_bind (add_bytes W _ _ (by simp at b0 b1 ⊢; omega)) fun v2 ⟨a2, b2⟩ => spec_bind (add_bytes W _ _ (by simp at b0 b1 b2 ⊢; omega)) fun v3 ⟨a3, b3⟩ => ?_
  refine spec_bind (add_bytes W _ _ (by simp at b0 b1 b2 b3 ⊢; omega)) fun v4 ⟨a4, b4⟩ => ?_
  refine spec_bind (put_marks_spec W rings v4 (by simp at b0 b1 b2 b3 b4; omega)) fun v5 a5 => ?_
  have hv : IsSheet { s with named := v5 } (p.note title) := noted h (by
    rw [a5, a4, a3, a2, a1, a0, four_bytes, to_slice_val, to_slice_val, to_slice_val, to_slice_val, u32_to_le]
    simp only [title, List.append_assoc, ← l4, ← byte_cast, show rings.val.length = rings.len.val by simp]; rfl)
  have cm := five_commits (c2 _ c6)
  have fin (d x) (hd : AreRows (degreeOf t) ring 1 d x) : firm.account.sheet.Sheet.add { s with named := v5 } ring 1#usize d ⦃ r s' =>
      Added p title (plainRows ring x p.book) r s' ⦄ := add_spec W 1#usize H hv ht hd (show entries p.book + _ < _ by simp; omega)
  have bad : (ok (.Err .Order, { s with named := v5 }) : Result (core.result.Result Unit Abort × Sheet)) ⦃ r s' => Added p title none r s' ⦄ :=
    (spec_ok _).2 ⟨rfl, hv⟩
  unfold firm.account.sheet.Sheet.word_row
  rcases keys with _ | k <;> rcases claim with _ | d <;> simp only [row, Option.bind_some, Option.bind_none, bind_tc_ok, branch_err, passed_on,
    uncurry_apply_pair]
  · exact bad
  · obtain ⟨n1, n2⟩ := negated_spec W cm (hc d rfl)
    simp only [bind_assoc]
    refine spec_bind (len_spec d) fun n hn => ?_
    rw [if_pos (by scalar_tac)]
    simp only [bind_assoc]
    rw [← bind_assoc]
    refine spec_bind n1 fun r hr => ?_
    simp only [bind_tc_ok, branch_ok]
    exact fin r _ hr
  · obtain ⟨k1, k2⟩ := hk k rfl
    have hj : s.j.val < t.n.val := mem_lt c4 (e2 ▸ (mem_members.1 c3).2)
    rw [e1] at l2
    simp only [bind_assoc]
    refine spec_bind ((C W).1 rid g round) fun lb hl => spec_bind (((C W).2 X aes hX k lb U asks.deref wanted.deref k1 ⟨k2 ▸ c4, ?_, ?_⟩ (by omega)
      (by simp [l2, l3])).1 s.j (k2 ▸ hj)) fun all ⟨w1, w2⟩ => ?_
    · rw [deref_val, l2, List.map_map]
      refine ((List.sum_le_card_nsmul _ 264 fun x hx => ?_).trans_lt (by simp [cap]; omega))
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      have := count_le ht r
      simp only [Function.comp, askFor, word_val (show wordCount (degreeOf p.terms) r 1 < 2 ^ 32 by omega)]; omega
    · intro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (by rwa [deref_val, l2] at hq)
      have := ht.2.2.2.2.1
      refine ⟨(ask_whole ht (five_commits (c2 r hr))).2, ?_⟩
      simp only [askSpan, askFor, word_val (show 0 < 2 ^ 32 by norm_num), word_val (show 1 < 2 ^ 32 by norm_num), k2]
      exact ⟨le_rfl, this, c7⟩
    simp only [deref_val, l2, l3, List.length_map, k2] at w1 w2
    have w := w2 i (by omega)
    have q := ask_whole ht cm
    have gi : rings.val[i] = ring := List.getElem_idxOf li
    rw [getElem!_pos _ i (by simpa), getElem!_pos _ i (by simpa), List.getElem_map, List.getElem_map, gi, if_pos ⟨by simp, by
      have := count_le ht ring; rw [askFor, word_val (by omega)]; exact this.2⟩] at w
    refine spec_bind (lend all a (by omega)) fun ⟨d, back⟩ ⟨hd, _⟩ => ?_
    simp only [core.mem.replace, uncurry_apply_pair, bind_assoc]
    replace hj : s.j.val < s.terms.n.val := e1 ▸ hj
    replace c4 : U.val < 2 ^ s.terms.n.val := e1 ▸ c4
    rw [← e1] at ht w q
    rw [hl, e2, show all.val[i] = d by rw [hd]; simp only [l4]] at w
    refine whole_weighed W H ht cm (d := d) (v := wordOf aes k _ U.val _ i p.j) combine_two.1 (fun h l e => ?_) (by rw [← congrArg Prod.fst q.1, ← congrArg Prod.snd q.1]; exact w) U s.j c4 hj fun r r1 r2 => ?_
    · obtain ⟨n, e', rfl⟩ := combine_two.2 h l e
      unfold askRing unitRing at e'
      split at e' <;> rcases e' with e' | e' <;> cases e'; simp
    · simp only [bind_tc_ok, branch_ok]
      simp only [e1, e2] at r1 r2
      exact fin r _ (rows_of cm.check r1 r2)
  · exact bad

end Refine.SeedEngineFirm.Proof.Sheet
