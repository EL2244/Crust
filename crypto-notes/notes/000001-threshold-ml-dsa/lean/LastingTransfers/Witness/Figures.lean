import LastingTransfers.Proof.Figures
/-! # Witnesses and controls for the figures: a guess of the joined key, and the value of most weight -/
noncomputable section
namespace LastingTransfers.Witness
open Classical Common Finset Proof.Figures
open scoped ENNReal

namespace Figures
instance primeQ : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩

/-- The unit vectors of `F_q^c`. -/
def units (c : ℕ) (i : Fin c) : Fin c → Fq := Pi.single i 1
/-- Three digits for each coordinate, of 256, 256 and 128 values. -/
abbrev Wider (c : ℕ) (t : Fin (c * 3)) : Type := Fin ((if t.modNat = 2 then 127 else 255) + 1)
/-- The sets of digits of six coordinates: the residues below 256, 256 and 127. -/
def sets (t : Fin (6 * 3)) : Finset Fq := (range (if t.modNat = 2 then 127 else 256)).image Nat.cast
/-- The vector with 1 on the one block and zero masks. -/
def one : Unit ⊕ Fin 7 → Fq := Sum.elim (fun _ => 1) fun _ => 0
/-- All weights are 1. -/
def ones : Fin 7 → Unit → Fq := fun _ _ => 1
/-- Trees of the identity with zero tags, whose column is zero on `A` and `one` elsewhere. -/
def split (A : Fin (6 * 3) → Prop) (t : Fin (6 * 3)) : Tree Fq Fq Fq Unit 7 := ⟨.id, if A t then 0 else one, 0⟩

theorem card_sets (t) : (sets t).card = if t.modNat = 2 then 127 else 256 := by
  rw [sets, card_image_of_injOn, card_range]
  intro a ha b hb h
  have ha : a < q := by rw [mem_coe, mem_range] at ha; unfold q; split_ifs at ha <;> omega
  have hb : b < q := by rw [mem_coe, mem_range] at hb; unfold q; split_ifs at hb <;> omega
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
theorem zero_mem (t) : (0 : Fq) ∈ sets t := mem_image.2 ⟨0, by rw [mem_range]; split_ifs <;> norm_num, Nat.cast_zero⟩
instance (t) : Nonempty (sets t) := ⟨⟨0, zero_mem t⟩⟩
theorem one_ne : one ≠ 0 := fun h => one_ne_zero (congrFun h (.inl ()))
theorem comb_one (r) : comb ones one r = 1 := by simp [comb, one, ones]
theorem comb_zero (r) : comb ones (0 : Unit ⊕ Fin 7 → Fq) r = 0 := by simp [comb]
theorem encodes (A t z) : (split A t).Encodes z ↔ (if A t then 0 else one) = z := funext_iff.symm
theorem encodes_one (A t) : (split A t).Encodes one ↔ ¬ A t := by
  rw [encodes]; split_ifs with h <;> simp [h, one_ne.symm]
theorem encodes_zero (A t) : (split A t).Encodes 0 ↔ A t := by
  rw [encodes]; split_ifs with h <;> simp [h, one_ne]
theorem gap (A t r) : (split A t).gap ones (comb ones one) r = if A t then 1 else 0 := by
  by_cases h : A t <;> simp [Tree.gap, split, h, comb_one, comb_zero]
theorem fits (A t) : (split A t).Fits ones (comb ones one) ↔ ¬ A t := by
  rw [Tree.fits_iff]; by_cases h : A t <;> simp [gap, h]
theorem passes (A t d) : (split A t).Passes ones (comb ones one) 0 d ↔ (A t → d = 0) := by
  rw [Tree.passes_iff]
  have : ∀ r, comb ones (split A t).M r = 0 := comb_zero
  by_cases h : A t <;> simp [gap, h, this]
theorem binds (A) : Binds (split A) ones one := by
  refine ⟨fun t => by rw [fits, encodes_one], fun τ d h t p => ?_⟩
  rw [Tree.tagOn, Tree.key]
  by_cases hA : A t
  · rw [← (split A t).eq_digit ones _ _ (by rw [fits]; exact not_not.2 hA) (h t), sub_smul]; abel
  · rw [(encodes_one A t).2 hA p]; simp
theorem chance_card {α : Type} [Fintype α] [Nonempty α] {E : α → Prop} (J : Finset α) (h : ∀ a, E a ↔ a ∈ J) :
    chance (unif α) E = J.card / (Fintype.card α : ℝ≥0∞) := by
  rw [chance_unif, show filter E univ = J from Finset.ext fun a => by rw [mem_filter, h]; simp]
theorem share_passes (A) :
    share {d : Key fun t => sets t | ∀ t, (split A t).Passes ones (comb ones one) 0 (d t)} =
      (weight sets (split A) one : ℕ) / ∏ t, ((sets t).card : ℝ≥0∞) := by
  let J : (t : Fin (6 * 3)) → Finset (sets t) := fun t => if A t then {⟨0, zero_mem t⟩} else univ
  have c : (Fintype.piFinset J).card = weight sets (split A) one := by
    rw [Fintype.card_piFinset, weight, prod_filter]
    exact prod_congr rfl fun t _ => by by_cases h : A t <;> simp [J, h, encodes_one]
  rw [share, chance_card (Fintype.piFinset J), card_key, c]
  intro d
  simp only [Set.mem_ofPred_eq, passes, Fintype.mem_piFinset]
  exact forall_congr' fun t => by by_cases h : A t <;> simp [J, h, Subtype.ext_iff]
theorem prod_sets : ∏ t, ((sets t).card : ℝ≥0∞) = (256 * 256 * 127) ^ 6 := by
  rw [← prod_sizes]
  exact prod_congr rfl fun t _ => by rw [card_sets]; split_ifs <;> simp
theorem lt_inv {N a : ℕ} (h : N < 2 ^ a) : (2 : ℝ≥0∞) ^ (-(a : ℝ)) < 1 / N := by
  rw [ENNReal.rpow_neg, one_div, ENNReal.inv_lt_inv, ENNReal.rpow_natCast]
  exact_mod_cast h
end Figures
open Figures

/-- The unit vectors meet the premise of `Guess`, and a guess of a key in use holds with chance exactly
`(256 · 256 · 127)^-c`. This is above `2^-138` for six coordinates and above `2^-207` for nine. -/
theorem guess_met : ∀ c : ℕ, LinearIndependent Fq (units c) ∧ ∀ d : Key (Digit c),
    share {d' | joined (units c) d' = joined (units c) d} = 1 / (256 * 256 * 127) ^ c ∧
    (c = 6 → 2 ^ (-138 : ℝ) < share {d' | joined (units c) d' = joined (units c) d}) ∧
    (c = 9 → 2 ^ (-207 : ℝ) < share {d' | joined (units c) d' = joined (units c) d}) := by
  intro c
  have hb : LinearIndependent Fq (units c) := Pi.linearIndependent_single_one (Fin c) Fq
  refine ⟨hb, fun d => ?_⟩
  have h : share {d' | joined (units c) d' = joined (units c) d} = 1 / (256 * 256 * 127) ^ c := by
    rw [share, chance_card {d}, card_digits, card_singleton, Nat.cast_one]
    intro d'
    simp [(joined_injective hb).eq_iff]
  refine ⟨h, fun hc => ?_, fun hc => ?_⟩ <;> subst hc <;> rw [h]
  · exact_mod_cast lt_inv (N := (256 * 256 * 127) ^ 6) (a := 138) (by norm_num)
  · exact_mod_cast lt_inv (N := (256 * 256 * 127) ^ 9) (a := 207) (by norm_num)

/-- Control: with 256, 256 and 128 values for a coordinate the same sum is not one to one, since
`1 + 224 · 256 + 127 · 65536 = q`. -/
theorem widerDigit : ∀ (E : Type) [AddCommGroup E] [Module Fq E] (c : ℕ) (b : Fin c → E), 1 ≤ c →
    ¬ Function.Injective fun d : Key (Wider c) => ∑ t, ((d t).val : Fq) • ((256 : Fq) ^ t.modNat.val • b t.divNat) := by
  intro E _ _ c b hc h
  let d : Key (Wider c) := fun t => ⟨![1, 224, 127] t.modNat, by generalize t.modNat = j; revert j; decide⟩
  have e : d = fun _ => 0 := h (by
    show ∑ t, ((d t).val : Fq) • _ = ∑ t, (((0 : Wider c t).val : ℕ) : Fq) • _
    rw [sum_digits b fun t => (d t).val]
    simp only [d, modNat_pair, Fin.val_zero, Nat.cast_zero, zero_smul, sum_const_zero]
    refine sum_eq_zero fun i _ => ?_
    rw [show ((![1, 224, 127] 0 + 256 * ![1, 224, 127] 1 + 65536 * ![1, 224, 127] 2 : ℕ)) = q from rfl, ZMod.natCast_self, zero_smul])
  have := congrArg Fin.val (congrFun e (finProdFinEquiv (⟨0, hc⟩, 0)))
  simp [d, modNat_pair] at this

/-- At `F_q`, seven rows and the 18 digits of six coordinates, with half of the columns on each of two vectors, the premises of
`Heaviest` hold and its bound is met. -/
theorem heaviest_met : ∃ (T : Fin (6 * 3) → Tree Fq Fq Fq Unit 7) (S : Fin (6 * 3) → Finset Fq) (_ : ∀ t, Nonempty (S t))
    (v₀ v : Unit ⊕ Fin 7 → Fq) (ω : Fin 7 → Unit → Fq) (τ : Fin (6 * 3) → Fin 7 → Fq),
    (∀ t, (S t).card = if t.modNat = 2 then 127 else 256) ∧ (∀ t, (T t).e = .id) ∧ (∀ z, weight S T z ≤ weight S T v₀) ∧
    v ≠ v₀ ∧ Binds T ω v ∧
    share {d : Key fun t => S t | ∀ t, (T t).Passes ω (comb ω v) (τ t) (d t)} ^ 2 = 1 / ∏ t, ((S t).card : ℝ≥0∞) := by
  let A : Fin (6 * 3) → Prop := fun t => t.val < 9
  have low : ∏ t with A t, (sets t).card = 8323072 ^ 3 := by
    simp only [card_sets, prod_filter, A]; decide +kernel
  have high : ∏ t with ¬ A t, (sets t).card = 8323072 ^ 3 := by
    simp only [card_sets, prod_filter, A]; decide +kernel
  have w0 : weight sets (split A) 0 = 8323072 ^ 3 := by
    rw [weight, ← low]; exact prod_congr (filter_congr fun t _ => encodes_zero A t) fun _ _ => rfl
  have w1 : weight sets (split A) one = 8323072 ^ 3 := by
    rw [weight, ← high]; exact prod_congr (filter_congr fun t _ => encodes_one A t) fun _ _ => rfl
  refine ⟨split A, sets, inferInstance, 0, one, ones, 0, card_sets, fun _ => rfl, fun z => ?_, one_ne, binds A, ?_⟩
  · by_cases h0 : z = 0
    · rw [h0]
    by_cases h1 : z = one
    · rw [h1, w0, w1]
    rw [w0, weight, filter_eq_empty_iff.2, prod_empty]
    · norm_num
    · intro t _ h
      rw [encodes] at h
      split_ifs at h
      exacts [h0 h.symm, h1 h.symm]
  · refine (congrArg (· ^ 2) (share_passes A)).trans ?_
    rw [prod_sets, w1]
    have e : ((256 : ℝ≥0∞) * 256 * 127) ^ 6 = ((8323072 ^ 3 : ℕ) : ℝ≥0∞) * (8323072 ^ 3 : ℕ) := by norm_num
    have h0 : ((8323072 ^ 3 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by norm_num)
    have ht : ((8323072 ^ 3 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [e]
    generalize ((8323072 ^ 3 : ℕ) : ℝ≥0∞) = a at h0 ht
    show (a / (a * a)) ^ 2 = _
    rw [div_eq_mul_inv, one_div, ENNReal.mul_inv (.inl h0) (.inl ht), ← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul, pow_two]

/-- Control: if `v₀` need not have most weight, all columns may stand on another vector, and then all keys pass. -/
theorem notHeaviest : ∃ (T : Fin (6 * 3) → Tree Fq Fq Fq Unit 7) (S : Fin (6 * 3) → Finset Fq) (_ : ∀ t, Nonempty (S t))
    (v₀ v : Unit ⊕ Fin 7 → Fq) (ω : Fin 7 → Unit → Fq) (τ : Fin (6 * 3) → Fin 7 → Fq),
    (∀ t, (S t).card = if t.modNat = 2 then 127 else 256) ∧ (∀ t, (T t).e = .id) ∧ v ≠ v₀ ∧ Binds T ω v ∧
    share {d : Key fun t => S t | ∀ t, (T t).Passes ω (comb ω v) (τ t) (d t)} = 1 ∧ 1 / ∏ t, ((S t).card : ℝ≥0∞) < 1 := by
  refine ⟨split fun _ => False, sets, inferInstance, 0, one, ones, 0, card_sets, fun _ => rfl, one_ne, binds _,
    chance_true _ fun d t => (passes _ t _).2 False.elim, ?_⟩
  rw [prod_sets, one_div, ENNReal.inv_lt_one]
  norm_num

/-- At the digits of six and of nine coordinates the bound of `Heaviest` is at most the square of `2^-68.9` and of `2^-103.4`. -/
theorem roots : ∀ (K : Type) (c : ℕ) (S : Fin (c * 3) → Finset K), (∀ t, (S t).card = if t.modNat = 2 then 127 else 256) →
    (c = 6 → 1 / ∏ t, ((S t).card : ℝ≥0∞) ≤ (2 ^ (-68.9 : ℝ)) ^ 2) ∧
    (c = 9 → 1 / ∏ t, ((S t).card : ℝ≥0∞) ≤ (2 ^ (-103.4 : ℝ)) ^ 2) := by
  intro K c S h
  have e : ∏ t, ((S t).card : ℝ≥0∞) = (256 * 256 * 127) ^ c := by
    rw [← prod_sizes]
    exact prod_congr rfl fun t _ => by rw [h]; split_ifs <;> simp
  rw [e]
  refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> subst hc <;> rw [← ENNReal.rpow_natCast (2 ^ _) 2, ← ENNReal.rpow_mul]
  · exact six.trans (ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
  · exact nine.trans (ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))

end LastingTransfers.Witness
