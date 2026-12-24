import Glaze.Lasting.Proof.Lane

/-! # A lane at the numbers of the program in proofs/glaze-small-pool.md, and controls

A coin on a chain of 13 with the tree has 20 sources, 39 masks, one plain slot and 40 masked openings. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Lasting.Witness

open Finset
open scoped Classical
open Moulin (P Fp)

/-- The premises of `LaneClaim` hold at the prime `P`, with `ν = 7`, 20 sources and 39 masks (or 34 with no tree). -/
theorem premises : P = 240 * 2 ^ 13 * 8380417 + 1 ∧ P.Prime ∧ ¬ IsSquare (7 : Fp) ∧ 39 / 2 ≤ 20 ∧ 34 / 2 ≤ 20 :=
  ⟨by norm_num, Moulin.prime_P, seven_no_square, by decide, by decide⟩

/-- A coin in which opening `m` holds the square of mask `m`. -/
def diagonal : Coin P 20 39 1 40 where
  quad o m := if o = m.castSucc then 1 else 0
  lin _ _ := 1
  plain _ _ := 1
  const _ := 0

/-- The draw with the residue `r` on each opening. -/
def flat (r : Fp) : Draw P 20 40 := (fun _ => r, fun _ => 1)

theorem factor (r : Fp) (m : Fin 39) : ∑ o, (flat r).1 o * diagonal.quad o m = r := by simp [flat, diagonal]

/-- Both branches of the scaling occur. -/
theorem bothBranches : diagonal.scale 7 (flat 7) = 7 ∧ diagonal.scale 7 (flat 1) = 1 := by
  constructor
  · simp only [Coin.scale, factor]
    rw [filter_true_of_mem fun _ _ => seven_no_square, if_pos (by simp)]
  · simp only [Coin.scale, factor]
    rw [filter_false_of_mem fun _ _ => not_not.2 IsSquare.one, if_neg (by simp)]

/-- Control: with no scaling, a draw has more factors that are no squares than spare slots of weight 7, so no places and
roots fit it. -/
theorem noScaling : ¬ ∃ (pl : Fin 39 → ℕ) (sc : Fin 39 → Fp), Function.Injective pl ∧
    ∀ m, spareWeight 7 39 (pl m) * sc m ^ 2 = ∑ o, (flat 7).1 o * diagonal.quad o m := by
  rintro ⟨pl, sc, hpl, h⟩
  have lt : ∀ m, pl m ∈ range 19 := fun m => by
    by_contra hn
    have := h m
    rw [factor, spareWeight, if_neg (by simpa using hn), one_mul] at this
    exact seven_no_square ⟨sc m, by rw [← this, sq]⟩
  have := card_le_card_of_injOn (s := univ) pl (fun m _ => mem_coe.2 (lt m)) hpl.injOn
  simp at this

/-- Control: a chain of 5 has 12 sources and 26 masks, so `⌊nm/2⌋ > ns`, and a mask is placed outside the 38 spare slots. -/
theorem fewSources (κ : Coin P 12 26 1 27) : ∃ ρ s, ¬ κ.place 7 ρ s < 12 + 26 := by
  refine ⟨(0, 1), .inr 25, ?_⟩
  have : κ.odd 7 (0, 1) = ∅ := filter_false_of_mem fun m _ => not_not.2 (by simp [Coin.onMask])
  rw [Coin.place_inr, this]
  decide +kernel

/-- Control: if `ν` is a nonzero square, `w sc² = g` fails for some draw and slot on a coin with 39 masks. -/
theorem squareWeight (ν : Fp) (hν : IsSquare ν) (h0 : ν ≠ 0) :
    ∃ ρ s, diagonal.w ν ρ s * diagonal.sc ν ρ s ^ 2 ≠ diagonal.g ν ρ s := by
  refine ⟨flat 7, .inr 0, fun h => seven_no_square ?_⟩
  have hw : IsSquare (diagonal.w ν (flat 7) (.inr 0)) := by
    unfold Coin.w spareWeight
    split_ifs
    exacts [hν, IsSquare.one]
  have hs : IsSquare (diagonal.scale ν (flat 7)) ∧ diagonal.scale ν (flat 7) ≠ 0 := by
    unfold Coin.scale
    split_ifs
    exacts [⟨hν, h0⟩, ⟨IsSquare.one, one_ne_zero⟩]
  have hg : diagonal.g ν (flat 7) (.inr 0) = diagonal.scale ν (flat 7) * 7 :=
    (diagonal.onMask_eq (flat 7) 0).trans (by rw [factor])
  have := (hw.mul (IsSquare.sq (diagonal.sc ν (flat 7) (.inr 0)))).div hs.1
  rwa [h, hg, mul_div_cancel_left₀ _ hs.2] at this

theorem chance_part {α Y : Type} [Fintype α] [Fintype Y] [Nonempty α] [Nonempty Y] (put : α → Y → α) (get : α → Y)
    (h1 : ∀ a y, put (put a y) (get a) = a) (h2 : ∀ a y, get (put a y) = y) (t : Finset Y) :
    chance (fun a => get a ∈ t) = t.card / Fintype.card Y := by
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have a1 := chance_le_of_update put get h1 h2 (fun a => get a ∈ t) t.card fun a => ⟨t, le_rfl, fun y hy => h2 a y ▸ hy⟩
  have a2 := chance_le_of_update put get h1 h2 (fun a => get a ∉ t) tᶜ.card fun a =>
    ⟨tᶜ, le_rfl, fun y hy => mem_compl.2 (h2 a y ▸ hy)⟩
  have a3 : chance (fun a => get a ∈ t) + chance (fun a => get a ∉ t) = 1 := by
    unfold chance
    rw [← add_div, div_eq_one_iff_eq hα.ne', ← Nat.cast_add, ← card_univ]
    congr 1
    convert card_filter_add_card_filter_not (s := univ) fun a => get a ∈ t
  have a4 : (t.card : ℝ) / Fintype.card Y + (tᶜ.card : ℝ) / Fintype.card Y = 1 := by
    rw [← add_div, div_eq_one_iff_eq hY.ne', ← Nat.cast_add, card_add_card_compl]
  linarith

/-- The bound `2/(P - 1)` is met: on each coin, an error of 1 at the last source gives the weighted sum 1 with just this
chance. So `1/P` is no bound. -/
theorem tight (κ : Coin P 20 39 1 40) :
    chance (fun ρ : Draw P 20 40 => ∑ j, κ.ψ 7 ρ j * (Pi.single (.inl 19) 1 : Fin 20 ⊕ Fin 40 → Fp) j = 1) =
      2 / ((P : ℝ) - 1) := by
  have := chance_part (α := Draw P 20 40) (fun ρ y => (ρ.1, Function.update ρ.2 19 y)) (fun ρ => ρ.2 19)
    (fun ρ y => by simp) (fun ρ y => by simp) {1, -1}
  rw [card_pair fun h => (by decide : (1 : ZMod 16476570255361) ≠ -1) (congrArg Units.val h), ZMod.card_units,
    Nat.cast_sub (by norm_num), Nat.cast_one, Nat.cast_ofNat] at this
  rw [← this]
  congr 1
  funext ρ
  have hw : κ.w 7 ρ (.inl 19) = 1 := by
    have : (19 : Fin 20).val = 19 := rfl
    rw [Coin.w, Coin.place_inl, if_neg (by omega), spareWeight, if_neg (by omega)]
  rw [sum_eq_single (.inl 19) (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero]) (by simp), Pi.single_eq_same, mul_one,
    Coin.ψ, hw, one_mul, sq_eq_one_iff, mem_insert, mem_singleton, Units.ext_iff, Units.ext_iff]
  rfl

end Glaze.Lasting.Witness

end
