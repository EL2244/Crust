import Refine.MoulinMajorityFull.Proof.PackedProgNamedBase
import Refine.MoulinMajorityFull.Proof.PackedProgSendBase
open MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {c : packed.program.Packed}

theorem testBit_or_pow' (b k j : ℕ) : (b ||| 2 ^ k).testBit j = (b.testBit j || decide (k = j)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]
theorem or_val64 (x y : U64) : (x ||| y).val = x.val ||| y.val := by
  show (x ||| y).bv.toNat = x.bv.toNat ||| y.bv.toNat
  rw [UScalar.bv_or, BitVec.toNat_or]
theorem and_pow_eq_zero' (b k : ℕ) (h : b.testBit k = false) : b &&& 2 ^ k = 0 :=
  Nat.eq_of_testBit_eq fun j => by
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases e : k = j
    · subst e; simp [h]
    · simp [e]

theorem getD_set_eq' {α : Type} (l : List α) (k : ℕ) (a d : α) (hk : k < l.length) : (l.set k a).getD k d = a := by
  simp [List.getD_eq_getElem?_getD, hk]
theorem getD_set_ne' {α : Type} (l : List α) (k j : ℕ) (a d : α) (h : j ≠ k) : (l.set k a).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, Ne.symm h]

theorem serve_once_spec (hL : LayoutIs c.layout t) (hR : Room t) (covers : Slice U32)
    (hlen : c.served.val.length = (Packed.width t * (mixing t + tied t) + 63) / 64)
    (hc : ∀ x ∈ covers.val, x.val < Packed.width t * (mixing t + tied t))
    (hn : (covers.val.map (·.val)).Nodup) (hfree : ∀ x ∈ covers.val, servedBit c x.val = false) :
    c.serve_once covers ⦃ c' => c' = { c with served := c'.served } ∧ c'.served.val.length = c.served.val.length ∧
      ∀ x, servedBit c' x = (servedBit c x || decide (x ∈ covers.val.map (·.val))) ⦄ := by
  have ub : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
  have hR1 := hR.1
  have hR2 := hR.2.2.2.2
  simp only [coverCount] at hR1
  have hcast : ∀ u : U32, (UScalar.cast UScalarTy.Usize u).val = u.val := fun u => by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
    have hb : u.val < 2 ^ 32 := by scalar_tac
    exact lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by
      simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with e | e <;> omega))
  unfold packed.program.Packed.serve_once packed.program.Packed.serve_once_loop
  refine Loop.range_loop _ covers.val.length (fun j s => ∃ v, s = { c with served := v } ∧
      v.val.length = c.served.val.length ∧
      ∀ x, servedBit s x = (servedBit c x || decide (x ∈ (covers.val.take j).map (·.val)))) _ _ _
    (by simp) (Nat.zero_le _) ⟨c.served, rfl, rfl, fun x => by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨v, rfl, hl, hb⟩
    dsimp only
    simp only [packed.program.Packed.serve_once_loop.body, e, bind_tc_ok]
    unfold packed.program.Layout.first_zero
    have hmem : covers.val[i.val] ∈ covers.val := List.getElem_mem hi
    have hcx := hc _ hmem
    have hnot : covers.val[i.val].val ∉ List.take i.val (covers.val.map (·.val)) := by
      intro hm
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hm
      simp only [List.length_take, List.length_map] at hj
      simp only [List.getElem_take, List.getElem_map] at hjx
      have hji := (List.Nodup.getElem_inj_iff hn (i := j) (j := i.val) (hi := by simp; omega) (hj := by simp; omega)).1
        (by simpa using hjx)
      omega
    have hfree' : servedBit { c with served := v } covers.val[i.val].val = false := by
      rw [hb, hfree _ hmem, Bool.false_or, decide_eq_false_iff_not, List.map_take]; exact hnot
    step*
    · rw [hL.mixing, hL.tied]; omega
    · rw [x_post, hL.width, hL.mixing, hL.tied]; omega
    · show number.val < i2.val
      rw [i2_post, x_post, hL.width, hL.mixing, hL.tied, number_post, hcast, i1_post]; exact hcx
    · have hn1 : number.val = covers.val[i.val].val := by rw [number_post, hcast, i1_post]
      have hk : i3.val < 64 := by rw [i3_post]; omega
      have hbit : bit.val = 2 ^ (number.val % 64) := by
        rw [bit_post, Nat.one_shiftLeft, i3_post]
        exact Nat.mod_eq_of_lt (by have : 2 ^ (number.val % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega); simpa [U64.size, UScalar.size, U64.numBits, UScalarTy.numBits] using this)
      have hw2 : word.val < v.val.length := by
        rw [hl, hlen, word_post, hn1]; omega
      have hsb : (v.val.getD (number.val / 64) 0#u64).val.testBit (number.val % 64) = false := by
        have := hfree'; simp only [servedBit] at this; rw [hn1]; exact this
      have hbef : i4.val.testBit (number.val % 64) = false := by
        rw [i4_post]
        have e1 : (v.val.getD (number.val / 64) 0#u64) = v.val[word.val] := by
          rw [← word_post, List.getD_eq_getElem _ _ hw2]
        rw [← e1]; exact hsb
      apply UScalar.eq_of_val_eq
      rw [i5_post, and_val64, hbit, and_pow_eq_zero' _ _ hbef]; rfl
    · have hn1 : number.val = covers.val[i.val].val := by rw [number_post, hcast, i1_post]
      have hk : i3.val < 64 := by rw [i3_post]; omega
      have hbit : bit.val = 2 ^ (number.val % 64) := by
        rw [bit_post, Nat.one_shiftLeft, i3_post]
        exact Nat.mod_eq_of_lt (by have : 2 ^ (number.val % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega); simpa [U64.size, UScalar.size, U64.numBits, UScalarTy.numBits] using this)
      have hw2 : word.val < v.val.length := by
        rw [hl, hlen, word_post, hn1]; omega
      have hwv : word.val = number.val / 64 := word_post
      refine ⟨_, rfl, index_mut_back i7, rfl, ?_, fun x => ?_⟩
      · simp [index_mut_back_post, hl]
      · have hset : (index_mut_back i7).val = v.val.set word.val i7 := by simp [index_mut_back_post]
        have hold := hb x
        simp only [servedBit] at hold ⊢
        rw [hset]
        have htake : (covers.val.take (i.val + 1)).map (·.val) = (covers.val.take i.val).map (·.val) ++ [number.val] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.map_singleton, hn1]
        rw [htake]
        simp only [List.mem_append, List.mem_singleton]
        by_cases ew : x / 64 = word.val
        · rw [ew, getD_set_eq' _ _ _ _ hw2, i7_post, or_val64, i6_post, hbit, testBit_or_pow']
          rw [ew, List.getD_eq_getElem _ _ hw2] at hold
          rw [hold]
          by_cases hxn : x = number.val
          · subst hxn; simp
          · have hm : number.val % 64 ≠ x % 64 := fun e' => hxn (by
              have := Nat.div_add_mod x 64; have := Nat.div_add_mod number.val 64; omega)
            simp [hxn, hm]
        · have hxn : x ≠ number.val := fun e' => ew (by rw [e', hwv])
          rw [getD_set_ne' _ _ _ _ _ ew, hold]
          simp [hxn]
  · rintro it s e ⟨v, rfl, hl, hI⟩
    dsimp only
    simp only [packed.program.Packed.serve_once_loop.body, e, bind_tc_ok]
    simp only [List.take_length] at hI
    exact ⟨_, rfl, rfl, hl, hI⟩
end Refine.MoulinMajorityFull.Packed
