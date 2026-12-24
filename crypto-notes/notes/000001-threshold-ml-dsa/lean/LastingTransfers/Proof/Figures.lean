import LastingTransfers.Proof.Basic
/-! # Sums of tags, a guess of the joined key, and the value of most weight -/
noncomputable section
namespace LastingTransfers.Proof
open Classical Common Finset
open scoped ENNReal

theorem sums : Sums := by
  intro F E B _ _ _ _ m s T x g d
  refine ⟨fun hx p => ?_, fun ω τ he hb hp p => ?_⟩ <;> rw [smul_sum, ← sum_add_distrib] <;> refine sum_congr rfl fun t _ => ?_
  · rw [Tree.key, hx t, smul_eq_mul, sub_smul, mul_smul, sub_add_cancel]
  · rw [hb.2 τ d hp t p, he t, add_smul, smul_assoc]; rfl

namespace Figures
theorem divNat_pair {c : ℕ} (i : Fin c) (j : Fin 3) : (finProdFinEquiv (i, j)).divNat = i :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))
theorem modNat_pair {c : ℕ} (i : Fin c) (j : Fin 3) : (finProdFinEquiv (i, j)).modNat = j :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))

/-- The sum over digits, coordinate by coordinate. -/
theorem sum_digits {E : Type} [AddCommGroup E] [Module Fq E] {c : ℕ} (b : Fin c → E) (f : Fin (c * 3) → ℕ) :
    ∑ t, (f t : Fq) • ((256 : Fq) ^ t.modNat.val • b t.divNat) =
      ∑ i, ((f (finProdFinEquiv (i, 0)) + 256 * f (finProdFinEquiv (i, 1)) + 65536 * f (finProdFinEquiv (i, 2)) : ℕ) : Fq) • b i := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [divNat_pair, modNat_pair, Fin.sum_univ_three, smul_smul, ← add_smul]
  congr 1
  push_cast
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

theorem prod_sizes {M : Type} [CommMonoid M] (c : ℕ) (a a' : M) :
    ∏ t : Fin (c * 3), (if t.modNat = 2 then a' else a) = (a * a * a') ^ c := by
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp only [modNat_pair, Fin.prod_univ_three]
  simp

theorem card_digits (c : ℕ) : (Fintype.card (Key (Digit c)) : ℝ≥0∞) = (256 * 256 * 127) ^ c := by
  have : Fintype.card (Key (Digit c)) = (256 * 256 * 127) ^ c := by
    rw [Fintype.card_pi, ← prod_sizes]
    exact prod_congr rfl fun t _ => by rw [Fintype.card_fin]; split_ifs <;> rfl
  rw [this, Nat.cast_pow]; norm_num

theorem joined_injective {E : Type} [AddCommGroup E] [Module Fq E] {c : ℕ} {b : Fin c → E} (hb : LinearIndependent Fq b) :
    Function.Injective (joined b) := by
  intro d d' h
  rw [joined, joined, sum_digits b fun t => (d t).val, sum_digits b fun t => (d' t).val] at h
  have bound : ∀ (d : Key (Digit c)) (i : Fin c), (d (finProdFinEquiv (i, 0))).val < 256 ∧
      (d (finProdFinEquiv (i, 1))).val < 256 ∧ (d (finProdFinEquiv (i, 2))).val < 127 := fun d i => by
    have h0 := (d (finProdFinEquiv (i, 0))).isLt
    have h1 := (d (finProdFinEquiv (i, 1))).isLt
    have h2 := (d (finProdFinEquiv (i, 2))).isLt
    simp only [modNat_pair] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  funext t
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
  have e := hb.eq_coords_of_eq h i
  have b1 := bound d i
  have b2 := bound d' i
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by unfold q; omega), Nat.mod_eq_of_lt (by unfold q; omega)] at e
  refine Fin.ext ?_
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> omega

/-- A bound in tenths of a bit. -/
theorem inv_le_tenths {N a : ℕ} (h : 2 ^ a ≤ N ^ 10) : 1 / (N : ℝ≥0∞) ≤ 2 ^ (-((a : ℝ) / 10)) := by
  rw [ENNReal.rpow_neg, one_div, ENNReal.inv_le_inv, ← ENNReal.rpow_le_rpow_iff (z := 10) (by norm_num), ← ENNReal.rpow_mul,
    div_mul_cancel₀ _ (by norm_num), ENNReal.rpow_natCast, show (10 : ℝ) = (10 : ℕ) by norm_num, ENNReal.rpow_natCast]
  exact_mod_cast h
theorem six : 1 / (256 * 256 * 127 : ℝ≥0∞) ^ 6 ≤ 2 ^ (-137.9 : ℝ) := by
  have := inv_le_tenths (N := (256 * 256 * 127) ^ 6) (a := 1379) (by decide +kernel)
  rw [show (-(((1379 : ℕ) : ℝ) / 10)) = -137.9 by norm_num] at this
  exact_mod_cast this
theorem nine : 1 / (256 * 256 * 127 : ℝ≥0∞) ^ 9 ≤ 2 ^ (-206.8 : ℝ) := by
  have := inv_le_tenths (N := (256 * 256 * 127) ^ 9) (a := 2068) (by decide +kernel)
  rw [show (-(((2068 : ℕ) : ℝ) / 10)) = -206.8 by norm_num] at this
  exact_mod_cast this

theorem card_key {K : Type} {m : ℕ} (S : Fin m → Finset K) :
    (Fintype.card (Key fun t => S t) : ℝ≥0∞) = ∏ t, ((S t).card : ℝ≥0∞) := by
  rw [Fintype.card_pi]; simp
end Figures
open Figures

theorem guess : Guess := by
  refine ⟨fun E _ _ c b hb => ⟨joined_injective hb, fun v => ?_⟩, six, nine⟩
  have := share_le (E := {d | joined b d = v}) (k := 1)
    (Set.encard_le_one_iff.2 fun d d' hd hd' => joined_injective hb (hd.trans hd'.symm))
  rwa [card_digits, Nat.cast_one] at this

theorem heaviest : Heaviest := by
  intro F K B _ _ _ _ m s T S hS v₀ v ω τ he hmax hne hb
  have pos : ∀ t, 1 ≤ (S t).card := fun t => card_pos.2 ⟨_, (hS t).some.2⟩
  -- the keys that pass are fixed outside the trees on v
  have count : {d : Key fun t => S t | ∀ t, (T t).Passes ω (comb ω v) (τ t) (d t)}.encard ≤ weight S T v := by
    let J : (t : Fin m) → Finset (S t) := fun t =>
      if (T t).Encodes v then univ else univ.filter fun a => a.val = (T t).digit ω (comb ω v) (τ t)
    have sub : {d : Key fun t => S t | ∀ t, (T t).Passes ω (comb ω v) (τ t) (d t)} ⊆ ↑(Fintype.piFinset J) := by
      intro d hd
      rw [mem_coe, Fintype.mem_piFinset]
      intro t
      by_cases h : (T t).Encodes v
      · simp [J, h]
      · simp only [J, h, if_false, mem_filter, mem_univ, true_and]
        exact (T t).eq_digit ω _ _ (fun hf => h ((hb.1 t).1 hf)) (hd t)
    refine (Set.encard_le_encard sub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, weight, prod_filter]
    refine Nat.cast_le.2 (prod_le_prod' fun t _ => ?_)
    by_cases h : (T t).Encodes v
    · simp [J, h]
    · simp only [J, h, if_false]
      exact card_le_one.2 fun a ha a' ha' => Subtype.ext ((mem_filter.1 ha).2.trans (mem_filter.1 ha').2.symm)
  -- two vectors stand on different trees
  have sq : weight S T v ^ 2 ≤ ∏ t, (S t).card := by
    rw [pow_two]
    refine (Nat.mul_le_mul_left _ (hmax v)).trans ?_
    rw [weight, weight, ← prod_union]
    · exact prod_le_prod_of_subset_of_one_le' (subset_univ _) fun t _ _ => pos t
    · refine disjoint_filter.2 fun t _ h h₀ => hne (funext fun p => ?_)
      have := (h p).symm.trans (h₀ p)
      rwa [he t] at this
  have h0 : (∏ t, ((S t).card : ℝ≥0∞)) ≠ 0 := prod_ne_zero_iff.2 fun t _ => Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (pos t))
  have ht : (∏ t, ((S t).card : ℝ≥0∞)) ≠ ⊤ := ENNReal.prod_ne_top fun t _ => ENNReal.natCast_ne_top _
  have hs := share_le count
  rw [card_key] at hs
  calc _ ≤ ((weight S T v : ℝ≥0∞) / ∏ t, ((S t).card : ℝ≥0∞)) ^ 2 := by gcongr
    _ ≤ (∏ t, ((S t).card : ℝ≥0∞)) * (∏ t, ((S t).card : ℝ≥0∞))⁻¹ ^ 2 := by
      rw [div_eq_mul_inv, mul_pow]; gcongr; exact_mod_cast sq
    _ = _ := by rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul, one_div]

end LastingTransfers.Proof
