import ExactSeeds.Proof.ValuesTools
import Common.Regularity.Proof.Cells
/-! # The tests in a slot, the rule for hints and the count are the standard's -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common

/-- The standard's test on the low part of `w - e` passes exactly if `u = κ + e` lies in `[197, G - 197]`. -/
theorem low_passes_iff (w : Fq) {e : ℤ} (he : |e| ≤ 196) :
    |(decompose (w - e)).2| < 261888 - 196 ↔ 197 ≤ kappa w + e ∧ kappa w + e ≤ 523579 := by
  have he' := abs_le.1 he
  rw [abs_lt]
  constructor
  · intro h
    obtain ⟨a, b⟩ := top_kappa_of_low (w := w - e) (by omega)
    have v : Valid (top (w - e)) (kappa (w - e) - e) := .inl (by omega)
    have := kappa_point v
    rw [← point_add, point_top_kappa, sub_add_cancel] at this
    omega
  · intro h
    rw [← point_top_kappa w, point_sub, low_point _ (by omega) (by omega)]
    omega

theorem lowTest : LowTest := fun w e he => by
  have he' := abs_le.1 he
  refine ⟨by rw [low_passes_iff w he, ← passW_iff w he, not_not], fun h => ?_⟩
  rw [passW_iff w he] at h
  have e1 : w - e = point (top w) (kappa w + e) := by rw [← point_sub, point_top_kappa]
  refine ⟨top_eq_high (by omega), ?_, ?_, h.1, h.2⟩
  · rw [e1, high_point _ (by omega) (by omega)]
  · rw [e1, low_point _ (by omega) (by omega)]; ring

theorem nonceTest : NonceTest := fun y e h0 h1 he => by
  rw [← not_iff_not, passY_iff h0 h1 he, not_not, abs_lt]; omega

theorem hintRule : HintRule := fun r e' hr he => by
  have he' := abs_le.1 he
  have hr' := abs_lt.1 hr
  have c := Regularity.in_cell (a := useHint false r) (r := r + e') (j := (decompose r).2 + e')
    (by push_cast; linear_combination high_add_low r) (by omega) (by omega)
  rw [Ne, c, Hints, Regularity.least, G]
  split_ifs <;> omega

/-! ## The count -/

/-- A passing value between two ends hints if both ends do, and does not if neither does. -/
theorem hints_between {w1 : ZMod 16} {e' a u b : ℤ} (he : |e'| ≤ 200704) (a0 : 197 ≤ a) (au : a ≤ u) (ub : u ≤ b)
    (b1 : b ≤ G - 197) : (Hints w1 e' a → Hints w1 e' b → Hints w1 e' u) ∧ (Hints w1 e' u → Hints w1 e' a ∨ Hints w1 e' b) := by
  have he' := abs_le.1 he
  simp only [Hints, G] at *
  split_ifs <;> omega

section Count
variable {R : ℤ} {w1 : Vec 6 (ZMod 16)} {e' u m : Vec 6 ℤ}
theorem mem_sure {V : Vec 6 ℤ} {k} : k ∈ sure R w1 e' V ↔
    Hints (w1 k) (e' k) (lowEnd R (V k)) ∧ Hints (w1 k) (e' k) (highEnd (V k)) := mem_filter.trans (and_iff_right (mem_univ _))
theorem mem_doubt {V : Vec 6 ℤ} {k} : k ∈ doubt R w1 e' V ↔
    Xor (Hints (w1 k) (e' k) (lowEnd R (V k))) (Hints (w1 k) (e' k) (highEnd (V k))) :=
  mem_filter.trans (and_iff_right (mem_univ _))
theorem disjoint_sure_doubt (V : Vec 6 ℤ) : Disjoint (sure R w1 e' V) (doubt R w1 e' V) :=
  disjoint_left.2 fun k a b => by rw [mem_sure] at a; rw [mem_doubt, Xor] at b; tauto
/-- On true values the places that hint are the sure ones and those in doubt that hint. -/
theorem hints_eq (hu : ∀ k, 197 ≤ u k ∧ u k ≤ G - 197) (hm : ∀ k, 0 ≤ m k ∧ m k ≤ R) (he : ∀ k, |e' k| ≤ 200704) :
    ({k | Hints (w1 k) (e' k) (u k)} : Finset _) =
      sure R w1 e' (u + m) ∪ {k ∈ doubt R w1 e' (u + m) | Hints (w1 k) (e' k) (u k)} := by
  ext k
  have a := hu k
  have b := hm k
  have c := hints_between (w1 := w1 k) (a := lowEnd R ((u + m) k)) (u := u k) (b := highEnd ((u + m) k)) (he k)
    (le_max_right _ _) (max_le (by rw [Pi.add_apply]; omega) a.1) (le_min (by rw [Pi.add_apply]; omega) a.2) (min_le_right _ _)
  rw [mem_union, mem_filter, mem_filter, mem_sure, mem_doubt, Xor, and_iff_right (mem_univ _)]
  refine ⟨fun h => ?_, fun h => h.elim (fun x => c.1 x.1 x.2) And.right⟩
  by_cases p : Hints (w1 k) (e' k) (lowEnd R ((u + m) k)) <;> by_cases p' : Hints (w1 k) (e' k) (highEnd ((u + m) k))
  exacts [.inl ⟨p, p'⟩, .inr ⟨.inl ⟨p, p'⟩, h⟩, .inr ⟨.inr ⟨p', p⟩, h⟩, ((c.2 h).elim p p').elim]
theorem card_hints (hu : ∀ k, 197 ≤ u k ∧ u k ≤ G - 197) (hm : ∀ k, 0 ≤ m k ∧ m k ≤ R) (he : ∀ k, |e' k| ≤ 200704) :
    #{k | Hints (w1 k) (e' k) (u k)} =
      #(sure R w1 e' (u + m)) + #{k ∈ doubt R w1 e' (u + m) | Hints (w1 k) (e' k) (u k)} := by
  rw [hints_eq hu hm he, card_union_of_disjoint ((disjoint_sure_doubt _).mono_right (filter_subset _ _))]
end Count

theorem countRule : CountRule := fun R w1 e' u m hu hm he => by
  have c := card_hints (w1 := w1) hu hm he
  have d : #{k ∈ doubt R w1 e' (u + m) | Hints (w1 k) (e' k) (u k)} ≤ #(doubt R w1 e' (u + m)) := card_filter_le _ _
  have r : ¬ ∃ k, ¬ (197 ≤ (u + m) k ∧ (u + m) k ≤ G - 197 + R) := fun ⟨k, h⟩ => h (by
    have := hu k; have := hm k; rw [Pi.add_apply]; omega)
  have s (k) : (u + m) k - m k = u k := add_sub_cancel_right _ _
  simp only [Releases, Shut, Decided, BandPasses, s, r, false_or]
  rw [and_iff_right fun k _ => hm k]
  omega
end ExactSeeds.Proof
