import Glaze.Lasting.Statement.Lane

/-! # The places of a lane, and its equation -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Lasting

open Finset
open scoped Classical

section Field
variable {p : ℕ} [Fact p.Prime]

theorem ne_zero_of_not_isSquare {x : ZMod p} (h : ¬ IsSquare x) : x ≠ 0 := fun e => h (e ▸ IsSquare.zero)

theorem isSquare_mul_of_not {x y : ZMod p} (hx : ¬ IsSquare x) (hy : ¬ IsSquare y) : IsSquare (x * y) := by
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero (ne_zero_of_not_isSquare hx) (ne_zero_of_not_isSquare hy)), map_mul,
    quadraticChar_neg_one_iff_not_isSquare.2 hx, quadraticChar_neg_one_iff_not_isSquare.2 hy]
  norm_num

theorem root_sq {ν x : ZMod p} (hν : ¬ IsSquare ν) (hx : IsSquare x) : root x ^ 2 = x := by
  have hp : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left fun e =>
    hν (FiniteField.isSquare_of_char_two (by rw [ZMod.ringChar_zmod_n, e]) ν)
  have : ∃ y : ZMod p, y ^ 2 = x ∧ 2 * y.val < p := by
    obtain ⟨y, rfl⟩ := hx
    by_cases h : 2 * y.val < p
    · exact ⟨y, sq y, h⟩
    · refine ⟨-y, by ring, ?_⟩
      have := y.val_lt
      rw [ZMod.neg_val]
      split_ifs <;> omega
  rw [root, dif_pos this]
  exact this.choose_spec.1

end Field

theorem rank_lt {n : ℕ} {T : Finset (Fin n)} {m : Fin n} (hm : m ∈ T) : (T.filter (· < m)).card < T.card :=
  card_lt_card (filter_ssubset.2 ⟨m, hm, lt_irrefl m⟩)

theorem rank_inj {n : ℕ} {T : Finset (Fin n)} {m m' : Fin n} (hm : m ∈ T) (hm' : m' ∈ T)
    (h : (T.filter (· < m)).card = (T.filter (· < m')).card) : m = m' := by
  have key : ∀ a b : Fin n, a ∈ T → a < b → (T.filter (· < a)).card < (T.filter (· < b)).card := fun a b ha hab =>
    card_lt_card ⟨fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans hab⟩, fun hs =>
      lt_irrefl a (mem_filter.1 (hs (mem_filter.2 ⟨ha, hab⟩))).2⟩
  rcases lt_trichotomy m m' with e | e | e
  · exact absurd h (key _ _ hm e).ne
  · exact e
  · exact absurd h (key _ _ hm' e).ne'

namespace Coin

variable {p ns nm np no : ℕ} [Fact p.Prime] (κ : Coin p ns nm np no) {ν : ZMod p} (ρ : Draw p ns no)

theorem onMask_eq (m : Fin nm) : κ.onMask ν ρ m = κ.scale ν ρ * ∑ o, ρ.1 o * κ.quad o m := by
  simp only [onMask, mul_sum, mul_assoc]

theorem card_odd_le (hν : ¬ IsSquare ν) : (κ.odd ν ρ).card ≤ nm / 2 := by
  by_cases h : nm / 2 < (univ.filter fun m => ¬ IsSquare (∑ o, ρ.1 o * κ.quad o m)).card
  · have hs : κ.odd ν ρ ⊆ (univ.filter fun m => ¬ IsSquare (∑ o, ρ.1 o * κ.quad o m))ᶜ := fun m hm =>
      mem_compl.2 fun hm' => (mem_filter.1 hm).2 (by
        rw [onMask_eq, scale, if_pos h]
        exact isSquare_mul_of_not hν (mem_filter.1 hm').2)
    have := card_le_card hs
    rw [card_compl, Fintype.card_fin] at this
    omega
  · refine (card_le_card fun m hm => mem_filter.2 ⟨mem_univ _, ?_⟩).trans (not_lt.1 h)
    have := (mem_filter.1 hm).2
    rwa [onMask_eq, scale, if_neg h, one_mul] at this

theorem place_inl (i : Fin ns) : κ.place ν ρ (.inl i) = if i.val < nm / 2 - (κ.odd ν ρ).card then (κ.odd ν ρ).card + i
    else nm / 2 + (i - (nm / 2 - (κ.odd ν ρ).card)) := rfl

theorem place_inr (m : Fin nm) : κ.place ν ρ (.inr m) = if m ∈ κ.odd ν ρ then ((κ.odd ν ρ).filter (· < m)).card
    else nm / 2 + (ns - (nm / 2 - (κ.odd ν ρ).card)) + ((κ.odd ν ρ)ᶜ.filter (· < m)).card := rfl

theorem place_injective (hν : ¬ IsSquare ν) : Function.Injective (κ.place ν ρ) := by
  have h0 := κ.card_odd_le ρ hν
  rintro (i | m) (i' | m') h
  · rw [place_inl, place_inl] at h
    refine congrArg _ (Fin.ext ?_)
    split_ifs at h <;> omega
  · rw [place_inl, place_inr] at h
    have := i.2
    split_ifs at h with h1 h2 h2
    · have := rank_lt h2; omega
    · omega
    · have := rank_lt h2; omega
    · omega
  · rw [place_inl, place_inr] at h
    have := i'.2
    split_ifs at h with h2 h1 h1
    · have := rank_lt h2; omega
    · have := rank_lt h2; omega
    · omega
    · omega
  · rw [place_inr, place_inr] at h
    split_ifs at h with h1 h2 h2
    · exact congrArg _ (rank_inj h1 h2 h)
    · have := rank_lt h1; omega
    · have := rank_lt h2; omega
    · exact congrArg _ (rank_inj (mem_compl.2 h1) (mem_compl.2 h2) (by omega))

theorem place_lt (hν : ¬ IsSquare ν) (hn : nm / 2 ≤ ns) (s : Sq ns nm) : κ.place ν ρ s < ns + nm := by
  have h0 := κ.card_odd_le ρ hν
  rcases s with i | m
  · rw [place_inl]
    have := i.2
    split_ifs <;> omega
  · rw [place_inr]
    split_ifs with h
    · have := rank_lt h; omega
    · have := rank_lt (mem_compl.2 h)
      rw [card_compl, Fintype.card_fin] at this
      omega

theorem w_mul_sc (hν : ¬ IsSquare ν) (s : Sq ns nm) : κ.w ν ρ s * κ.sc ν ρ s ^ 2 = κ.g ν ρ s := by
  have h0 := κ.card_odd_le ρ hν
  rcases s with i | m
  · rfl
  · change κ.w ν ρ (.inr m) * root (κ.onMask ν ρ m / κ.w ν ρ (.inr m)) ^ 2 = κ.onMask ν ρ m
    by_cases h : m ∈ κ.odd ν ρ
    · have hw : κ.w ν ρ (.inr m) = ν := by
        have := rank_lt h
        rw [w, place_inr, if_pos h, spareWeight, if_pos (by omega)]
      rw [hw, root_sq hν, mul_div_cancel₀ _ (ne_zero_of_not_isSquare hν)]
      rw [div_eq_mul_inv]
      exact isSquare_mul_of_not (mem_filter.1 h).2 (by rwa [isSquare_inv])
    · have hw : κ.w ν ρ (.inr m) = 1 := by rw [w, place_inr, if_neg h, spareWeight, if_neg (by omega)]
      rw [hw, div_one, one_mul, root_sq hν (by simpa [odd] using h)]

theorem sum_place (hν : ¬ IsSquare ν) (hn : nm / 2 ≤ ns) (f : ℕ → ZMod p) :
    ∑ i ∈ range (ns + nm), f i = ∑ s, f (κ.place ν ρ s) := by
  rw [← sum_image (s := univ) (κ.place_injective ρ hν).injOn]
  congr 1
  refine (eq_of_subset_of_card_le (fun i hi => ?_) ?_).symm
  · obtain ⟨s, -, rfl⟩ := mem_image.1 hi
    exact mem_range.2 (κ.place_lt ρ hν hn s)
  · rw [card_image_of_injective _ (κ.place_injective ρ hν)]
    simp

theorem sum_truth (a : Sq ns nm → ZMod p) (b : Fin np → ZMod p) :
    ∑ j, κ.ψ ν ρ j * κ.truth a b j = ∑ s, κ.g ν ρ s * a s ^ 2 + ∑ o, κ.ψ ν ρ (.inr o) * κ.rest o a b := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  congr 1
  simp only [truth, g, mul_add, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem gap (hν : ¬ IsSquare ν) (hn : nm / 2 ≤ ns) (a : Sq ns nm → ZMod p) (b : Fin np → ZMod p) (sp : ℕ → ZMod p)
    (u ss : ZMod p) (t : Fin ns ⊕ Fin no → ZMod p) :
    (κ.Lf ν ρ t a b - 2 * ∑ s, κ.w ν ρ s * (κ.sc ν ρ s * a s - sp (κ.place ν ρ s)) * sp (κ.place ν ρ s) - u) -
      (∑ s, κ.w ν ρ s * (κ.sc ν ρ s * a s - sp (κ.place ν ρ s)) ^ 2 + ss) =
      ∑ j, κ.ψ ν ρ j * (t j - κ.truth a b j) - (ss - (∑ i ∈ range (ns + nm), spareWeight ν nm i * sp i ^ 2 - u)) := by
  have e : ∑ s, κ.g ν ρ s * a s ^ 2 = ∑ s, κ.w ν ρ s * (κ.sc ν ρ s * a s - sp (κ.place ν ρ s)) ^ 2 +
      2 * ∑ s, κ.w ν ρ s * (κ.sc ν ρ s * a s - sp (κ.place ν ρ s)) * sp (κ.place ν ρ s) +
      ∑ s, spareWeight ν nm (κ.place ν ρ s) * sp (κ.place ν ρ s) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← κ.w_mul_sc ρ hν s, w]
    ring
  rw [κ.sum_place ρ hν hn fun i => spareWeight ν nm i * sp i ^ 2]
  simp only [mul_sub (κ.ψ ν ρ _), sum_sub_distrib]
  rw [sum_truth, e, Lf]
  ring

end Coin

end Glaze.Lasting

end
