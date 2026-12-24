import Refine.MoulinMajorityFull.Proof.CircuitPath
import Refine.MoulinMajorityFull.Proof.ProgramBase
import Refine.MoulinMajorityFull.Proof.ProgramVecCalls
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Claim
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull Refine.MoulinMajorityFull.Prog
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

theorem Is.with_used (h : Is c m) (u : alloc.vec.Vec U64) (U : Finset ℕ) (hl : u.val.length = c.used.val.length)
    (hU : ∀ w ∈ U, w < m.one) (hb : ∀ w < m.one, (u.val.getD (w / 64) 0#u64).val.testBit (w % 64) = decide (w ∈ U)) :
    Is { c with used := u } { m with used := U } :=
  { h with used := ⟨hl.trans h.used.1, hU, hb⟩ }

theorem wire_lt_spec (a b : Wire) :
    core.cmp.PartialOrd.lt.trait_default program.Wire.Insts.CoreCmpPartialOrdWire a b ⦃ r => r = decide (a.val < b.val) ⦄ := by
  simp only [core.cmp.PartialOrd.lt.trait_default, core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.lt_body,
    program.Wire.Insts.CoreCmpPartialOrdWire.partial_cmp,
    program.Wire.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU32.cmp, bind_tc_ok, spec_ok]
  simp [Nat.compare_eq_lt]

theorem and_pow_eq_zero (b k : ℕ) (h : b.testBit k = false) : b &&& 2 ^ k = 0 :=
  Nat.eq_of_testBit_eq fun j => by
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases e : k = j
    · subst e; simp [h]
    · simp [e]
theorem testBit_or_pow (b k j : ℕ) : (b ||| 2 ^ k).testBit j = (b.testBit j || decide (k = j)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]
theorem mask_cast (mask : U32) : (UScalar.cast UScalarTy.Usize mask).val = mask.val := by
  have hb : mask.val < 2 ^ 32 := by scalar_tac
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  exact lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by
    simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with e | e <;> omega))
theorem getD_set_eq {α : Type} (l : List α) (k : ℕ) (a d : α) (hk : k < l.length) : (l.set k a).getD k d = a := by
  simp [List.getD_eq_getElem?_getD, hk]
theorem getD_set_ne {α : Type} (l : List α) (k j : ℕ) (a d : α) (h : j ≠ k) : (l.set k a).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, Ne.symm h]
theorem or_val (x y : U64) : (x ||| y).val = x.val ||| y.val := by
  show (x ||| y).bv.toNat = x.bv.toNat ||| y.bv.toNat
  rw [UScalar.bv_or, BitVec.toNat_or]
theorem and_val (x y : U64) : (x &&& y).val = x.val &&& y.val := by
  show (x &&& y).bv.toNat = x.bv.toNat &&& y.bv.toNat
  rw [UScalar.bv_and, BitVec.toNat_and]

theorem use_once_spec (h : Is c m) {masks : program.Wires} {vm : Wv} (hm : IsW c masks vm) (hd : m.Made vm)
    (hu : ∀ i < vm.len, vm.get m.lists i < m.one ∧ vm.get m.lists i ∉ m.used)
    (hn : ∀ i < vm.len, ∀ j < vm.len, vm.get m.lists i = vm.get m.lists j → i = j) :
    c.use_once masks ⦃ c' => Is c' (m.spend vm) ∧ ∃ u, c' = { c with used := u } ⦄ := by
  unfold program.Program.use_once program.Program.use_once_loop
  step with Vec.Wires.len_spec hm as ⟨n, hn'⟩
  refine Loop.range_loop _ vm.len (fun i s => ∃ u, s = { c with used := u } ∧
    Is s { m with used := m.used ∪ (range i).image (vm.get m.lists) }) _ _ _ (by simp [hn']) (by simp) ⟨c.used, rfl, ?_⟩ ?_ ?_
  · simpa using h
  · rintro i it it' s hi e ⟨u, rfl, hs⟩
    simp only [program.Program.use_once_loop.body, e, bind_tc_ok]
    have hmw : IsW { c with used := u } masks vm := hm
    step with Vec.at_spec hs hmw hd i hi as ⟨mask, hmask⟩
    have hl : u.val.length = (m.one + 63) / 64 := hs.used.1
    have hm1 : mask.val < m.one := hmask ▸ (hu i hi).1
    have hnot : mask.val ∉ m.used ∪ (range i.val).image (vm.get m.lists) := by
      rw [Finset.mem_union, Finset.mem_image, not_or]
      refine ⟨hmask ▸ (hu i hi).2, fun ⟨j, hj, e⟩ => ?_⟩
      have hj' := Finset.mem_range.1 hj
      have := hn j (by omega) i hi (e.trans hmask)
      omega
    step*
    step with Vec.one_spec hs as ⟨w, hw⟩
    step with wire_lt_spec mask w as ⟨b, hb⟩
    step*
    · have hw' : w.val = m.one := hw
      rw [hb, decide_eq_true_eq, hw']; exact hm1
    · have h2 : word.val = mask.val / 64 := by rw [word_post, i2_post, mask_cast]
      have hk : i1.val < 64 := by rw [i1_post]; omega
      have hbit : bit.val = 2 ^ (mask.val % 64) := by
        rw [bit_post, Nat.one_shiftLeft, i1_post]
        exact Nat.mod_eq_of_lt (by have : 2 ^ (mask.val % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega); simpa [U64.size, UScalar.size, U64.numBits, UScalarTy.numBits] using this)
      have hbits := hs.used.2.2 mask.val hm1
      have hbef : before.val.testBit (mask.val % 64) = false := by
        have hw2 : word.val < u.val.length := by rw [h2, hl]; omega
        rw [before_post, ← h2, ← List.getD_eq_getElem _ 0#u64] at *
        rw [hbits]; simpa using hnot
      apply UScalar.eq_of_val_eq
      rw [i5_post, and_val, hbit, and_pow_eq_zero _ _ hbef]; rfl
    · rw [index_mut_back_post]
      refine ⟨_, rfl, u.set word i4, rfl, ?_⟩
      have h2 : word.val = mask.val / 64 := by rw [word_post, i2_post, mask_cast]
      have hk : i1.val < 64 := by rw [i1_post]; omega
      have hbit : bit.val = 2 ^ (mask.val % 64) := by
        rw [bit_post, Nat.one_shiftLeft, i1_post]
        exact Nat.mod_eq_of_lt (by have : 2 ^ (mask.val % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega); simpa [U64.size, UScalar.size, U64.numBits, UScalarTy.numBits] using this)
      have hw2 : word.val < u.val.length := by rw [h2, hl]; omega
      have e1 : (range (i.val + 1)).image (vm.get m.lists) = insert mask.val ((range i.val).image (vm.get m.lists)) := by
        rw [Finset.range_add_one, Finset.image_insert, hmask]
      have hset : (u.set word i4).val = u.val.set word.val i4 := by simp
      refine Is.with_used hs (u.set word i4) _ (by rw [hset, List.length_set]) (fun w hw => ?_) (fun w hw => ?_)
      · rw [e1, Finset.union_insert, Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · exact hm1
        · exact hs.used.2.1 w hw
      · have hold := hs.used.2.2 w hw
        rw [hset, e1, Finset.union_insert]
        have hold' : (u.val.getD (w / 64) 0#u64).val.testBit (w % 64) = decide (w ∈ m.used ∪ (range i.val).image (vm.get m.lists)) := hold
        by_cases ew : w / 64 = word.val
        · rw [ew, getD_set_eq _ _ _ _ hw2, i4_post, or_val, hbit, testBit_or_pow]
          rw [ew, List.getD_eq_getElem _ _ hw2, ← before_post] at hold'
          rw [hold']
          by_cases hwm : w = mask.val
          · subst hwm; simp
          · have : mask.val % 64 ≠ w % 64 := fun e => hwm (by have := Nat.div_add_mod w 64; have := Nat.div_add_mod mask.val 64; omega)
            simp [Finset.mem_insert, hwm, this]
        · rw [getD_set_ne _ _ _ _ _ ew, hold']
          have hwm : w ≠ mask.val := fun e => ew (by rw [e, h2])
          simp [Finset.mem_insert, hwm]
  · rintro it s e ⟨u, rfl, hs⟩
    simp only [program.Program.use_once_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hs, u, rfl⟩
end Refine.MoulinMajorityFull.Prog.Claim
