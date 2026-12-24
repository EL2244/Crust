import NistP.Small.Aeneas.Inverse.Facts
/-! # new_modulus -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp NistP.Inversion Inverse
set_option exponentiation.threshold 700

theorem Inverse.slots_spec (s : Slice U64) (all : Std.Array Nine 4#usize) (hs : 40 ≤ s.length) : modulus.new_modulus_loop1 ⟨0#usize, 4#usize⟩ s all ⦃ y =>
    y.length = s.length ∧ (∀ j < 4, ∀ l < 9, y.val[10 * j + l]? = all.val[j]!.val[l]?) ∧ ∀ i, i % 10 = 9 ∨ 40 ≤ i → y.val[i]? = s.val[i]? ⦄ := by
  have ten : machine.SLOT.val = 10 := by simp [machine.SLOT]
  refine range_spec _ (fun k (y : Slice U64) => y.length = s.length ∧ (∀ j < k, ∀ l < 9, y.val[10 * j + l]? = all.val[j]!.val[l]?) ∧ ∀ i, i % 10 = 9 ∨ 10 * k ≤ i → y.val[i]? = s.val[i]?)
    _ 4 (fun it y e le ⟨l, a, b⟩ => ?_) _ s rfl rfl ⟨rfl, nofun, fun _ _ => rfl⟩
  unfold modulus.new_modulus_loop1.body
  by_cases c : it.start.val < it.end.val
  swap
  · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho⟩
    subst ho; rw [show it.start.val = 4 by omega] at a b; exact (spec_ok _).2 ⟨l, a, b⟩
  step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, h1, h2⟩
  subst ho
  step as ⟨p, hp⟩; step as ⟨w, hw⟩; step as ⟨t, ht⟩
  have l9 : t.val.length = 9 := by simp [ht]
  step as ⟨y', hy⟩
  have ly : 40 ≤ y.val.length := by scalar_tac
  have lp : p.val = 10 * it.start.val := by rw [hp, ten]
  have out (i) (h : i < p.val ∨ p.val + 9 ≤ i) : y'.val[i]? = y.val[i]? := by
    rw [hy]; rcases h with h | h
    · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]; congr 1; simp; omega
  refine ⟨by omega, h1, h2, by simp [hy]; scalar_tac, fun j hj k hk => ?_, fun i hi => (out i (by omega)).trans (b i (by omega))⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
  · exact (out _ (by omega)).trans (a j h k hk)
  · rw [hy, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega), ht, hw, getElem!_pos _ _ (by scalar_tac)]
    rw [List.length_take, show 10 * it.start.val + k - min p.val y.val.length = k by omega]; simp

@[step] theorem new_modulus_spec (s : Slice U64) (m : Nine) (scale count : Usize) (hs : 40 ≤ s.length) (h : ∃ passes, (num m.val, scale.val, count.val, passes) ∈ moduli) :
    modulus.new_modulus s m scale count ⦃ r => r.length = s.length ∧ Slots (num m.val) scale.val count.val (nl r.val) ∧ ∀ i, i ∈ [19, 29] ∨ 39 ≤ i → r.val[i]? = s.val[i]? ⦄ := by
  obtain ⟨_, mem⟩ := h
  obtain ⟨hp, ⟨n2, n9, -, odd, sm, big⟩, -, neg, wd⟩ := good mem
  have sc : scale.val ≤ 575 := by simp only [moduli, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem; omega
  have ten : machine.SLOT.val = 10 := by simp [machine.SLOT]
  have := hp.one_lt
  unfold modulus.new_modulus
  step*
  refine spec_bind (times_spec _ (fun s : U64 => s.bv) (newton inv.bv) (fun r s => ?_) 5 _ inv rfl rfl) fun inv1 e1 => ?_
  · unfold modulus.new_modulus_loop0.body
    step*
    all_goals simp_all [newton]
  step*
  step with update_spec as ⟨ng, z, keep, U⟩
  step*
  step with slots_spec as ⟨y, ly, cells, rest⟩
  step*
  have l40 : 40 ≤ y.val.length := by scalar_tac
  have slot (j) (hj : j < 4) : ((nl r.val).drop (10 * j)).take 9 = nl ([m, negated, ng, a2][j]).val := by
    refine List.ext_getElem? fun l => ?_
    by_cases hl : l < 9
    · rw [List.getElem?_take_of_lt hl, List.getElem?_drop, nl, nl, List.getElem?_map, List.getElem?_map, r_post, Slice.set_val_eq, List.getElem?_set_ne (by simp; omega), cells j hj l hl]
      simp [hj]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [nl]; omega)]
  have lt : num m.val < 2 ^ (60 * count.val) := by rw [show count.val = count.val - 1 + 1 by omega, Nat.mul_succ, Nat.pow_add]; omega
  have sm' : 32 * (num m.val : ℤ) < 2 ^ (60 * (count.val - 1)) * 2 ^ 60 := by exact_mod_cast sm
  have N := (U ⟨-2 ^ 60, 0, 0, 0⟩ (num m.val) 0 0 (by simp only [wl, Array.make_val, List.map, i1_post1, i_post1]; decide) (by simp [Mat.RowsLe])
    ((plain_limbs n9 lt).congr fun l _ => by rw [sv_plain, negated_post]) ((has_zero _).congr fun l hl => sv_repeat _ l (by omega)) (by rw [abs_le]; omega) (by simp) nofun).1.exact (z := -num m.val) (by simp)
  refine ⟨by simp [r_post, ly], ⟨?_, ?_, (slot 1 (by omega)).trans negated_post, (slot 2 (by omega)).trans ?_, (slot 3 (by omega)).trans (by simp [a2_post, a1_post, i2_post])⟩, fun i hi => ?_⟩
  · refine (slot 0 (by omega)).trans (List.ext_getElem (by simp [nl]) fun l h1 h2 => Nat.eq_of_testBit_eq fun k => ?_)
    have l9 : l < 9 := by simpa using h2
    simp only [nl, List.getElem_map, List.getElem_range, List.getElem_cons_zero, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, testBit_num]
    by_cases c : k < 64
    · rw [show (k + 64 * l) / 64 = l by omega, show (k + 64 * l) % 64 = k by omega, getElem!_pos _ _ (by simpa using l9)]; simp [c]
    · rw [high _ (by omega)]; simp [c]
  · have low : num m.val % 2 ^ 64 = inv.val := Nat.eq_of_testBit_eq fun k => by
      rw [Nat.testBit_mod_two_pow, testBit_num, inv_post]
      by_cases c : k < 64
      · rw [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]; simp [c]
      · rw [high _ (k := k) (by omega)]; simp [c]
    have := newton_odd (m := inv.bv) (by simp only [U64.bv_toNat]; omega)
    rw [← e1] at this
    rw [show (nl r.val).getD 9 0 = i3.val by simp [nl, r_post, show 9 < y.val.length by omega]]
    have a : (2 : ℤ) ^ 64 ∣ i3.val + inv1.val := by have := inv1.hBounds; simp only [UScalarTy.numBits] at this; omega
    have b : (2 : ℤ) ^ 64 ∣ num m.val - inv.val := by omega
    have : (2 : ℤ) ^ 64 ∣ (i3.val * num m.val + 1 : ℕ) := by
      convert ((a.mul_right (num m.val)).sub (b.mul_left inv1.val)).sub this using 1
      simp only [U64.bv_toNat]; push_cast; ring
    omega
  · refine List.ext_getElem (by simp [nl]) fun l h1 h2 => ?_
    have l9 : l < 9 := by simpa using h2
    have e : ∀ {L : List ℕ} (h : l < L.length), L[l] = L.getD l 0 := fun h => by simp [h]
    rw [e, e]
    show (nl ng.val).getD l 0 = (Inverse.negated _ _).getD l 0
    by_cases c : l < count.val
    · have := N.unique neg l c
      rw [sv_plain, plain, plain, BitVec.toInt_inj] at this
      have := congrArg BitVec.toNat this
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wd l l9).1, Nat.mod_eq_of_lt (by simp [nl, l9]; scalar_tac)] at this
    · have := keep l (by omega)
      rw [(wd l l9).2 (by omega), ← negated_post]; simp [nl, l9] at this ⊢; rw [this]
  · rw [r_post, Slice.set_val_eq, List.getElem?_set_ne (by simp at hi ⊢; omega), rest i (by simp at hi; omega)]

end NistP.Small.Aeneas
