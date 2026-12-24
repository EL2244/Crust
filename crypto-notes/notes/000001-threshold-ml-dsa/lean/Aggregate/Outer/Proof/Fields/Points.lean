import Aggregate.Outer.Statement.Fields

open Polynomial

namespace Aggregate.Iop.Fields

open Aggregate.Circuit (K64 xK fK fKn fK_ne_zero fK_natDegree ev ev_eq_sum ev_xK ev_fKn ev_xor ev_mulm mulm card_K64)

theorem word_eq_ev {w : ℕ} (hw : w < 2 ^ 64) : word w = ev xK w := (ev_eq_sum xK 64 w hw).symm

theorem β_apply (z : Fin 64) : β z = xK ^ (z : ℕ) := by
  simp [β, xK, PowerBasis.coe_basis]

theorem word_eq_sum (w : ℕ) :
    word w = ∑ z : Fin 64, (if w.testBit z then (1 : ZMod 2) else 0) • β z := by
  rw [word, Finset.sum_range]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [β_apply]
  split_ifs <;> simp

theorem bit_word (w : ℕ) (z : Fin 64) : bit β (word w) z = if w.testBit z then 1 else 0 := by
  rw [bit, word_eq_sum, ← β.equivFun_symm_apply, ← β.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem word_injOn : Set.InjOn word (Set.Iio (2 ^ 64)) := by
  intro v hv w hw h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · have := bit_word v ⟨i, hi⟩
    rw [h, bit_word] at this
    simp only at this
    cases hv' : v.testBit i <;> cases hw' : w.testBit i <;> simp_all
  · have h64 : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv h64),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hw h64)]

theorem word_bijOn : Set.BijOn word (Set.Iio (2 ^ 64)) Set.univ := by
  refine ⟨fun _ _ => trivial, word_injOn, ?_⟩
  have hfin : (word '' Set.Iio (2 ^ 64)).ncard = (Set.univ : Set K).ncard := by
    rw [word_injOn.ncard_image, Set.ncard_univ, card_K64, Set.ncard_Iio_nat]
  have := Set.eq_of_subset_of_ncard_le (Set.subset_univ (word '' Set.Iio (2 ^ 64))) hfin.ge
  exact this.ge

theorem words : WordsStmt :=
  ⟨by rw [← ev_fKn, ev_xK], card_K64, inferInstance, β_apply, word_bijOn, bit_word⟩

def stepW (w : ℕ) : ℕ := mulm fKn 64 w w ^^^ w

def chainW : ℕ → ℕ → List ℕ
  | 0, w => [w]
  | n + 1, w => w :: chainW n (stepW w)

theorem chainW_getD : ∀ (n w j : ℕ), j ≤ n → (chainW n w).getD j 0 = stepW^[j] w
  | 0, w, j, h => by obtain rfl : j = 0 := by omega
                     simp [chainW]
  | n + 1, w, 0, _ => by simp [chainW]
  | n + 1, w, j + 1, h => by
    rw [chainW, List.getD_cons_succ, chainW_getD n _ j (by omega), Function.iterate_succ_apply]

theorem chain_facts : (chainW 63 0x9dc338f8399031b4).all (· < 2 ^ 64) = true ∧
    ((chainW 63 0x9dc338f8399031b4).take 63).all (fun w => !w.testBit 0) = true ∧
    (chainW 63 0x9dc338f8399031b4).getD 63 0 = 1 ∧
    (chainW 63 0x9dc338f8399031b4).getD 62 0 = 0x19c9369f278adc02 ∧
    (chainW 63 0x9dc338f8399031b4).getD 55 0 = 0x4087b8cbb37a32ec ∧
    (chainW 63 0x9dc338f8399031b4).length = 64 := by decide +kernel

theorem iter_lt {j : ℕ} (hj : j ≤ 63) : stepW^[j] 0x9dc338f8399031b4 < 2 ^ 64 := by
  rw [← chainW_getD 63 _ j hj]
  have hl : j < (chainW 63 0x9dc338f8399031b4).length := by rw [chain_facts.2.2.2.2.2]; omega
  rw [List.getD_eq_getElem _ _ hl]
  simpa using List.all_eq_true.1 chain_facts.1 _ (List.getElem_mem hl)

theorem iter_word : ∀ j ≤ 63, (fun z : K => z ^ 2 + z)^[j] (word 0x9dc338f8399031b4) =
    word (stepW^[j] 0x9dc338f8399031b4)
  | 0, _ => rfl
  | j + 1, h => by
    have h1 := iter_lt h
    rw [Function.iterate_succ_apply'] at h1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iter_word j (by omega),
      word_eq_ev h1, word_eq_ev (iter_lt (by omega)), stepW, ev_xor,
      ev_mulm _ _ _ ev_xK _ _ (iter_lt (by omega)), pow_two]

theorem cb_eq (i : ℕ) : cb i = word ((chainW 63 0x9dc338f8399031b4).getD (63 - i) 0) := by
  rw [cb, iter_word _ (by omega), chainW_getD _ _ _ (by omega)]

theorem cb_zero : cb 0 = 1 := by
  rw [cb_eq, Nat.sub_zero, chain_facts.2.2.1, word_eq_ev (by norm_num), Circuit.ev_one]

theorem cb_succ {i : ℕ} (hi : i < 63) : cb (i + 1) ^ 2 + cb (i + 1) = cb i := by
  rw [cb, cb, show 63 - i = (63 - (i + 1)) + 1 by omega, Function.iterate_succ_apply']

theorem cb_bit {i : ℕ} (h1 : 1 ≤ i) : bit β (cb i) 0 = 0 := by
  rw [cb_eq, bit_word]
  have hl : 63 - i < ((chainW 63 0x9dc338f8399031b4).take 63).length := by
    rw [List.length_take, chain_facts.2.2.2.2.2]; omega
  have hl' : 63 - i < (chainW 63 0x9dc338f8399031b4).length := by
    rw [chain_facts.2.2.2.2.2]; omega
  have := List.all_eq_true.1 chain_facts.2.1 _ (List.getElem_mem hl)
  rw [List.getElem_take] at this
  rw [List.getD_eq_getElem _ _ hl']
  simpa using this

theorem cm_step {x : ℕ} (hx : x < 2 ^ 64) : cm x ^ 2 + cm x = cm (x >>> 1) := by
  have h1 : cm x ^ 2 + cm x =
      ∑ i ∈ Finset.range 64, if x.testBit i then cb i ^ 2 + cb i else 0 := by
    rw [cm, CharTwo.sum_sq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have htop : (x >>> 1).testBit 63 = false := by
    rw [Nat.testBit_shiftRight]; exact Nat.testBit_lt_two_pow hx
  rw [h1, Finset.sum_range_succ', cb_zero, one_pow, CharTwo.add_self_eq_zero, ite_self, add_zero,
    cm, Finset.sum_range_succ (n := 63), htop]
  simp only [Bool.false_eq_true, if_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.testBit_shiftRight, add_comm 1 i, cb_succ (Finset.mem_range.1 hi)]

theorem cm_xor (x y : ℕ) : cm (x ^^^ y) = cm x + cm y := by
  rw [cm, cm, cm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> simp [CharTwo.add_self_eq_zero]

theorem cm_one : cm 1 = 1 := by
  rw [cm, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
  · simp [cb_zero]
  · intro i _
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero.not.2 (by omega) |> if_neg]

theorem cm_eq_zero : ∀ x < 2 ^ 64, cm x = 0 → x = 0 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx h
    by_contra h0
    have hlt : x >>> 1 < x := by rw [Nat.shiftRight_one]; omega
    have h2 := ih _ hlt (hlt.trans hx) (by rw [← cm_step hx, h]; simp)
    rw [Nat.shiftRight_one] at h2
    obtain rfl : x = 1 := by omega
    rw [cm_one] at h
    exact one_ne_zero h

theorem cm_injOn : Set.InjOn cm (Set.Iio (2 ^ 64)) := by
  intro x hx y hy h
  have := cm_eq_zero (x ^^^ y) (Nat.xor_lt_two_pow hx hy)
    (by rw [cm_xor, h, CharTwo.add_self_eq_zero])
  exact Nat.xor_eq_zero_iff.1 this

theorem sb_cm {x : ℕ} (hx : x < 2 ^ 64) : ∀ j, sb (cm x) j = cm (x >>> j)
  | 0 => rfl
  | j + 1 => by
    rw [sb, sb_cm hx j, cm_step (lt_of_le_of_lt (Nat.shiftRight_le _ _) hx),
      ← Nat.shiftRight_add]

theorem points : PointsStmt :=
  ⟨cb_zero, by rw [cb_eq, chain_facts.2.2.2.1], by rw [cb_eq, chain_facts.2.2.2.2.1],
    fun _ h _ => cb_bit h, cm_injOn, fun _ hx => sb_cm hx⟩

theorem cm_injOn_rows : Set.InjOn cm (Set.Iio (2 ^ 27)) :=
  cm_injOn.mono (Set.Iio_subset_Iio (by norm_num))

end Aggregate.Iop.Fields
