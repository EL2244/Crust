import RimeCapped.Proof.Readings.Joint
/-! # The top bits off the set, and Lemma 2 -/
noncomputable section
namespace RimeCapped
open Finset hiding image
open Classical Function Real Common Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {e N : ℝ}

/-- The indices that agree with k modulo L, and in full on I. -/
@[irreducible] def Row.alike (I : Places ρ.m) (k : ρ.Index) : Finset ρ.Index := {k' | low k' = low k ∧ ∀ p ∈ I.1, k' p = k p}
theorem mem_alike {I : Places ρ.m} {k k' : ρ.Index} : k' ∈ alike I k ↔ low k' = low k ∧ ∀ p ∈ I.1, k' p = k p := by
  unfold alike; exact mem_filter_univ _
theorem six_mul_le {m : ℕ} (I : Places m) : 6 * m ≤ 1536 := by
  rw [← card_places I]; exact (card_le_univ _).trans_eq (Fintype.card_fin _)
set_option linter.constructorNameAsVariable false in
theorem card_alike (I : Places ρ.m) (k : ρ.Index) : #(alike I k) = 16 ^ (1536 - 6 * ρ.m) := by
  have c : #(Fintype.piFinset fun p => if p ∈ I.1 then {top k p} else (univ : Finset (ZMod 16))) = 16 ^ (1536 - 6 * ρ.m) := by
    rw [Fintype.card_piFinset, ← prod_mul_prod_compl I.1, prod_eq_one fun p hp => by simp [hp], one_mul,
      prod_congr rfl (g := fun _ => 16) fun p hp => by simp [mem_compl.1 hp], prod_const, card_compl, card_places, Fintype.card_fin]
  rw [← c]
  refine card_nbij' top (pad (low k)) (fun k' hk => ?_) (fun x hx => ?_) (fun k' hk => ?_) fun x _ => top_pad _ x
  · rw [mem_coe, mem_alike] at hk
    rw [mem_coe, Fintype.mem_piFinset]
    intro p
    split_ifs with hp
    exacts [by rw [mem_singleton, top, top, hk.2 p hp], mem_univ _]
  · rw [mem_coe, Fintype.mem_piFinset] at hx
    rw [mem_coe, mem_alike]
    refine ⟨low_pad _ _, fun p hp => ?_⟩
    have := hx p
    rw [if_pos hp, mem_singleton] at this
    rw [← congrFun (pad_low_top k) p, pad, pad, this]
  · rw [mem_coe, mem_alike] at hk
    rw [← hk.1, pad_low_top]
theorem inv_card_alike (I : Places ρ.m) (k : ρ.Index) : ((#(alike I k) : ℕ) : ℝ)⁻¹ = 16 ^ (6 * ρ.m - 1536 : ℤ) := by
  rw [card_alike, Nat.cast_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_sub (six_mul_le I)]
  congr 1; push_cast; ring

variable (t : Vec 6 Fq) (h : Centre) (I : Places ρ.m) (F : Fit ρ κ) (G : Good ρ κ A) (S : ρ.Side e N)
include F G S
/-- Indices that agree on I have nearly the same mass with each refinement. -/
theorem outcome_le {k k' : ρ.Index} (hk : ∀ p ∈ I.1, k p = k' p) (r : Vec 6 ℤ) :
    ((·.2) <$> ρ.reading e N A t h I) (k, some r) ≤ .ofReal κ.e1 * ((·.2) <$> ρ.reading e N A t h I) (k', some r) := by
  rw [outcome_some t h I F G S, outcome_some t h I F G S, idealFiner_congr I hk, ← mul_assoc, ← ENNReal.ofReal_mul F.e1_pos.le,
    ← mul_div_assoc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (cosetReal_ratio F G (F.above_lowered S I) (F.above_lowered S I) _ _ _ _) (gridSum_pos t h F G S I).le)) _
/-- **The top four bits off I are nearly uniform,** with the factor e₁. -/
theorem given_alike {k : ρ.Index} {r : Vec 6 ℤ} (hr : idealFiner k I (some r) ≠ 0) :
    ((·.2.1) <$> given (ρ.reading e N A t h I) fun v => low v.2.1 = low k ∧ (∀ p ∈ I.1, v.2.1 p = k p) ∧ v.2.2 = some r) k ≤
      .ofReal (κ.e1 * 16 ^ (6 * ρ.m - 1536 : ℤ)) := by
  set P := ρ.reading e N A t h I
  have ev : P.toOuterMeasure {v | low v.2.1 = low k ∧ (∀ p ∈ I.1, v.2.1 p = k p) ∧ v.2.2 = some r} =
      ∑ k' ∈ alike I k, ((·.2) <$> P) (k', some r) := by
    simp only [map_apply']
    rw [← mean_ind, ← mean_sum]
    refine mean_congr _ fun v _ => ?_
    rw [← and_assoc, ← mem_alike, sum_congr rfl (g := fun k' => if v.2.1 = k' then ind (v.2.2 = some r) else 0), sum_ite_eq, ind_and]
    · by_cases c : v.2.1 ∈ alike I k
      · rw [ind_pos c, if_pos c, one_mul]
      · rw [ind_neg c, if_neg c, zero_mul]
    · intro k' _
      split_ifs with c
      · exact ind_congr ⟨fun x => congrArg Prod.snd x, fun x => Prod.ext c x⟩
      · exact ind_neg fun x => c (congrArg Prod.fst x)
  have k0 : k ∈ alike I k := mem_alike.2 ⟨rfl, fun _ _ => rfl⟩
  have z := (pos_iff_ne_zero.2 (outcome_ne_zero t h I F G S hr)).trans_le (single_le_sum (f := fun k' => ((·.2) <$> P) (k', some r))
    (fun _ _ => zero_le) k0)
  have c : (0 : ℝ) < (#(alike I k) : ℕ) := Nat.cast_pos.2 (card_pos.2 ⟨k, k0⟩)
  rw [map_given_apply (ev.trans_ne z.ne'), ev, mean_congr (g' := fun v => ind (v.2 = (k, some r))), ← map_apply', ← inv_card_alike I k]
  · refine ENNReal.div_le_of_le_mul ?_
    rw [mul_comm κ.e1, ENNReal.ofReal_mul (inv_pos.2 c).le, ENNReal.ofReal_inv_of_pos c, ENNReal.ofReal_natCast, mul_assoc,
      ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast c.ne')) (.inl (ENNReal.natCast_ne_top _)), mul_comm,
      ← nsmul_eq_mul, mul_sum]
    exact card_nsmul_le_sum _ _ _ fun k' hk => outcome_le t h I F G S (fun p hp => ((mem_alike.1 hk).2 p hp).symm) r
  · refine fun v _ => ind_congr ⟨fun x => Prod.ext x.2 x.1.2.2, fun x => ?_⟩
    simp [x]
omit F G S in
/-- **Lemma 2.** -/
theorem readings : Readings := by
  intro ρ κ F A G x S t h I
  refine ⟨⟨(keep_mem t h F G S I).1, (keep_mem t h F G S I).2, fun y => kept_point t h F G S I, ?_⟩,
    fun k => ⟨given_index_ratio t h I F G S k, given_index_within t h I F G S k⟩, fun k r => given_outcome t h I F G S,
    fun k r hr => (given_alike t h I F G S hr).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact reading_index t h I ▸ index_within t h F G S I
  · exact mul_le_mul_of_nonneg_right (le_self_pow₀ F.one_le_e1 (by norm_num)) (by positivity)
end RimeCapped
