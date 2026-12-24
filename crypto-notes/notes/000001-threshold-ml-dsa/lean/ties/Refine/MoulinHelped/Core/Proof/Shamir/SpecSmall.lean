import Refine.MoulinCore.Proof.Encode.Loop
import Refine.MoulinHelped.Core.Statement.Readings.Shamir
/-! # groups, numbers, powers and lagrange -/
noncomputable section
namespace Refine.Helped
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core Finset
open Refine.Moulin.Turns (span_loop)
open Rust (nextOf)
variable [X : moulin_core.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

omit X in
/-- groups counts the groups of degree + 1 values. -/
@[step] theorem points_groups_spec (count degree : Usize) (hd : degree.val + 1 ≤ Usize.max) :
    shamir.groups count degree ⦃ r => r.val = groupsN count.val degree.val ⦄ := by
  unfold shamir.groups
  step as ⟨size, hs⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  split
  · rename_i h0
    step as ⟨z, hz⟩
    have h0' : count.val % (degree.val + 1) = 0 := by rw [← hs, ← hi1, h0]; rfl
    rw [hz, hi, hs]; simp [groupsN, h0']
  · rename_i h0
    have h0' : count.val % (degree.val + 1) ≠ 0 := by rw [← hs, ← hi1]; intro e; exact h0 (by scalar_tac)
    have hd2 : 2 ≤ degree.val + 1 := by
      by_contra h
      have e : degree.val + 1 = 1 := by omega
      rw [e] at h0'; exact h0' (Nat.mod_one _)
    have hc0 : 0 < count.val := by
      by_contra h
      have e : count.val = 0 := by omega
      rw [e] at h0'; simp at h0'
    have h1 : count.val / (degree.val + 1) ≤ count.val / 2 := Nat.div_le_div_left hd2 (by norm_num)
    have h2 : count.val / 2 < count.val := Nat.div_lt_self hc0 (by norm_num)
    have h3 : count.val ≤ Usize.max := by scalar_tac
    have hmax : i.val < Usize.max := by rw [hi, hs]; omega
    step as ⟨z, hz⟩
    rw [hz, hi, hs]; simp [groupsN, h0']

omit X in
/-- numbers reads indices as field elements. -/
@[step] theorem points_numbers_spec (L : Laws I m) (parties : Slice U8) :
    shamir.numbers I parties ⦃ r => Goods L r.val ∧ r.val.map L.val = numL (parties.val.map (·.val)) ⦄ := by
  unfold shamir.numbers shamir.numbers_loop
  refine span_loop _ (fun p (r : alloc.vec.Vec F) => r.val.length = p ∧ Goods L r.val ∧
    r.val.map L.val = numL ((parties.val.take p).map (·.val))) _ _ _ _ (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], by simp [Goods, alloc.vec.Vec.with_capacity], by simp [numL, alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · intro i it it' r hi en I0
    simp only [shamir.numbers_loop.body, en, bind_tc_ok]
    have hl : i.val < parties.val.length := by simpa using hi
    step as ⟨s, hs⟩
    step as ⟨s', hs'⟩
    step with L.small s' as ⟨t, ht, et⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp [er, I0.1]
    · intro x hx
      rw [er, List.mem_append] at hx
      rcases hx with hx | hx
      · exact I0.2.1 x hx
      · simp at hx; exact hx ▸ ht
    · rw [er, List.map_append, I0.2.2, List.take_add_one, List.map_append, numL, numL, List.map_append]
      have hb : (((parties.val)[i.val].val : ℤ)).bmod 18446744073709551616 = ((parties.val)[i.val].val : ℤ) := by
        have : (parties.val)[i.val].val < 256 := by scalar_tac
        simp only [Int.bmod]; split <;> omega
      simp [List.getElem?_eq_getElem hl, et, hs', hs, hb]
  · intro it it' r en I0
    simp only [shamir.numbers_loop.body, en, bind_tc_ok]
    have e : parties.val.take (Slice.len parties).val = parties.val := List.take_of_length_le (by simp)
    exact (spec_ok _).2 ⟨_, rfl, I0.2.1, by rw [I0.2.2, e]⟩

omit X in
/-- powers gives 1, x, x^2 and so on. -/
@[step] theorem points_powers_spec (L : Laws I m) (x : F) (hx : L.good x) (count : Usize) :
    shamir.powers I x count ⦃ r => Goods L r.val ∧ r.val.map L.val = powL (L.val x) count.val ⦄ := by
  unfold shamir.powers shamir.powers_loop
  obtain ⟨one, eo1, h1, e1⟩ := spec_imp_exists L.one
  simp only [eo1, bind_tc_ok]
  refine span_loop _ (fun p (s : alloc.vec.Vec F × F) => s.1.val.length = p ∧ Goods L s.1.val ∧
    s.1.val.map L.val = powL (L.val x) p ∧ L.good s.2 ∧ L.val s.2 = L.val x ^ p) _ _ _ (_, one) (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp [Goods, alloc.vec.Vec.with_capacity],
      by simp [powL, alloc.vec.Vec.with_capacity], h1, by simp [e1]⟩ ?_ ?_
  · intro i it it' s hi en I0
    obtain ⟨out, power⟩ := s
    simp only at I0
    simp only [shamir.powers_loop.body, en, bind_tc_ok]
    have hl : out.val.length < Usize.max := by have := I0.1; scalar_tac
    step as ⟨out', eo⟩
    step with L.mul power x I0.2.2.2.1 hx as ⟨p', hp', ep'⟩
    refine ⟨_, rfl, ?_, ?_, ?_, hp', ?_⟩
    · simp [eo, I0.1]
    · intro y hy
      rw [eo, List.mem_append] at hy
      rcases hy with hy | hy
      · exact I0.2.1 y hy
      · simp at hy; exact hy ▸ I0.2.2.2.1
    · rw [eo, List.map_append, I0.2.2.1]
      simp [powL, List.range_succ, I0.2.2.2.2]
    · rw [ep', I0.2.2.2.2, pow_succ]
  · intro it it' s en I0
    obtain ⟨out, power⟩ := s
    simp only [shamir.powers_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I0.2.1, I0.2.2.1⟩

omit X in
@[step] theorem points_weight_spec (L : Laws I m) (ps : Slice F) (hp : Goods L ps.val) (a x : F) (ha : L.good a) (hx : L.good x) :
    shamir.weight I ps a x ⦃ r => L.good r ∧ L.val r = wtL (ps.val.map L.val) (L.val a) (L.val x) ⦄ := by
  unfold shamir.weight shamir.weight_loop
  obtain ⟨one, eo1, h1, e1⟩ := spec_imp_exists L.one
  simp only [eo1, bind_tc_ok]
  have hbl := span_loop (fun (iter1, above1, below1) => shamir.weight_loop.body I ps a x iter1 above1 below1)
    (fun p (s : F × F) => L.good s.1 ∧ L.good s.2 ∧
      L.val s.1 = ((((ps.val.map L.val).take p).filter (· ≠ L.val a)).map (L.val x - ·)).prod ∧
      L.val s.2 = ((((ps.val.map L.val).take p).filter (· ≠ L.val a)).map (L.val a - ·)).prod)
    (fun (s : F × F) => L.good s.1 ∧ L.good s.2 ∧
      L.val s.1 = (((ps.val.map L.val).filter (· ≠ L.val a)).map (L.val x - ·)).prod ∧
      L.val s.2 = (((ps.val.map L.val).filter (· ≠ L.val a)).map (L.val a - ·)).prod)
    0#usize (Slice.len ps) (one, one) (by simp) ⟨h1, h1, by simp [e1], by simp [e1]⟩ ?_ ?_
  · step with hbl as ⟨ab, be, h_ab, h_be, e_ab, e_be⟩
    step with L.inv be h_be as ⟨t, ht, e_t⟩
    step with L.mul ab t h_ab ht as ⟨w, hw, ew⟩
    exact ⟨hw, by rw [ew, e_t, e_ab, e_be]; rfl⟩
  · intro i it it' s hi en I0
    obtain ⟨above, below⟩ := s
    simp only at I0
    simp only [shamir.weight_loop.body, en, bind_tc_ok]
    have hl : i.val < ps.val.length := by simpa using hi
    step as ⟨b, hb⟩
    have gb : L.good b := hp b (by rw [hb]; exact List.getElem_mem _)
    step with L.ne b a as ⟨c, hc⟩
    have et : (ps.val.map L.val).take (i.val + 1) = (ps.val.map L.val).take i.val ++ [L.val b] := by
      rw [List.take_add_one]; simp [List.getElem?_eq_getElem hl, hb]
    split
    · rename_i hct
      have hne : L.val b ≠ L.val a := fun e => (hc.1 hct) (L.inj gb ha e)
      step with L.sub x b hx gb as ⟨t, ht, e_t⟩
      step with L.mul above t I0.1 ht as ⟨ab, hab, eab⟩
      step with L.sub a b ha gb as ⟨t1, ht1, e_t1⟩
      step with L.mul below t1 I0.2.1 ht1 as ⟨be, hbe, ebe⟩
      refine ⟨_, rfl, hab, hbe, ?_, ?_⟩
      · rw [eab, I0.2.2.1, e_t, et, List.filter_append]; simp [hne]
      · rw [ebe, I0.2.2.2, e_t1, et, List.filter_append]; simp [hne]
    · rename_i hct
      have heq : L.val b = L.val a := by
        by_contra h; exact hct (hc.2 fun e => h (e ▸ rfl))
      refine ⟨_, rfl, I0.1, I0.2.1, ?_, ?_⟩
      · rw [I0.2.2.1, et, List.filter_append]; simp [heq]
      · rw [I0.2.2.2, et, List.filter_append]; simp [heq]
  · intro it it' s en I0
    obtain ⟨above, below⟩ := s
    simp only at I0
    simp only [shamir.weight_loop.body, en, bind_tc_ok]
    have e : (ps.val.map L.val).take (Slice.len ps).val = ps.val.map L.val := List.take_of_length_le (by simp)
    rw [e] at I0
    exact (spec_ok _).2 ⟨_, rfl, I0⟩

omit X in
/-- lagrange gives the weights at x of the points. -/
@[step] theorem points_lagrange_spec (L : Laws I m) (ps : Slice F) (hp : Goods L ps.val) (x : F) (hx : L.good x) :
    shamir.lagrange I ps x ⦃ r => Goods L r.val ∧ r.val.map L.val = lagrL (ps.val.map L.val) (L.val x) ⦄ := by
  unfold shamir.lagrange shamir.lagrange_loop
  refine span_loop _ (fun p (r : alloc.vec.Vec F) => r.val.length = p ∧ Goods L r.val ∧
    r.val.map L.val = ((ps.val.map L.val).take p).map fun a => wtL (ps.val.map L.val) a (L.val x)) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp [Goods, alloc.vec.Vec.with_capacity],
      by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · intro i it it' r hi en I0
    simp only [shamir.lagrange_loop.body, en, bind_tc_ok]
    have hl : i.val < ps.val.length := by simpa using hi
    step as ⟨t, htv⟩
    have gt : L.good t := hp t (by rw [htv]; exact List.getElem_mem _)
    step with points_weight_spec L ps hp t x gt hx as ⟨w, hw, ew⟩
    have hlen : r.val.length < Usize.max := by have := I0.1; scalar_tac
    step as ⟨r', er⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp [er, I0.1]
    · intro y hy
      rw [er, List.mem_append] at hy
      rcases hy with hy | hy
      · exact I0.2.1 y hy
      · simp at hy; exact hy ▸ hw
    · rw [er, List.map_append, I0.2.2, List.take_add_one]
      simp [List.getElem?_eq_getElem hl, htv, ew]
  · intro it it' r en I0
    simp only [shamir.lagrange_loop.body, en, bind_tc_ok]
    have e : (ps.val.map L.val).take (Slice.len ps).val = ps.val.map L.val := List.take_of_length_le (by simp)
    rw [e] at I0
    exact (spec_ok _).2 ⟨_, rfl, I0.2.1, I0.2.2⟩

end Refine.Helped
