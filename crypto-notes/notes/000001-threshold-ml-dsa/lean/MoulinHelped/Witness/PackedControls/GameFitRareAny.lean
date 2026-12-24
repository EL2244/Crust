import MoulinHelped.Proof.Packed.FindRare
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {t : Task G}

theorem avg_add5 {β : Type} (p : PMF β) (f g : β → ℝ≥0∞) : avg p (fun b => f b + g b) = avg p f + avg p g := by
  unfold avg; rw [← ENNReal.tsum_add]; exact tsum_congr fun b => by ring
theorem count_false' (t : Task G) : (count t false).1 = rest t false + start t 11 + 24 := by simp [count]
theorem top_count (t : Task G) : top t true + 32 ≤ (count t true).1 := by simp only [top, count, if_true]; omega
theorem unlucky_cases {V : Dealt} (h : Unlucky t V) :
    (∃ g < roots t, ∃ s < t.slots, V false (t.slots * (rest t false + g) + s) = 0) ∨ ch t V true 8 = 0 ∨
      ∃ e ∈ Icc 1 (plan t).k2, ch t V true 24 = (e : Kp) := h

def Moves (t : Task G) (shift : (Bool → Vals) → Table G) (V : Table G → Dealt) : Prop :=
  ∀ δ, Find.Untied t δ → ∀ T b n, (if b then n else n / t.slots) < (count t b).1 → V (T + shift δ) b n = V T b n + (δ b n).1

variable {shift : (Bool → Vals) → Table G} {V : Table G → Dealt}
theorem one_place (hV : Moves t shift V) {c : ℕ} (hc1 : t.slots * rest t false ≤ c) (hc2 : c / t.slots < (count t false).1) :
    avg (unif (Table G)) (fun T => if V T false c = 0 then (1 : ℝ≥0∞) else 0) ≤ ((1 : ℕ) : ℝ≥0∞) / Fintype.card Fp := by
  rw [Find.avg_unif_shifts _ (fun y : Fp => shift (Find.spot false c y))]
  refine (Shared.Gauss.Tool.Hyb.avg_mono _ fun T => ?_).trans (Shared.Gauss.Tool.Hyb.avg_const _ _).le
  have hy : ∀ y : Fp, V (T + shift (Find.spot false c y)) false c = V T false c + y := fun y => by
    rw [hV _ (Find.spot_untied hc1 y) T false c (by simpa using hc2)]; simp [Find.spot]
  simp only [hy]
  refine ENNReal.div_le_div_right ?_ _
  rw [Finset.sum_boole]
  have h1 := @Find.card_one (V T false c) (fun y => V T false c + y = 0) (fun _ => Classical.propDecidable _) fun y h => h
  exact_mod_cast (by convert h1)

theorem coin_any (hV : Moves t shift V) {m : ℕ} (hm : m ≤ 24) (Y : Finset (Fin 8 → Fp)) :
    avg (unif (Table G)) (fun T => if Check.coords (ch t (V T) true m) ∈ Y then (1 : ℝ≥0∞) else 0) ≤
      (#Y : ℝ≥0∞) / Fintype.card (Fin 8 → Fp) := by
  have hrt : rest t true ≤ top t true + m := by simp only [top, if_true]; omega
  rw [Find.avg_unif_shifts _ (fun y : Fin 8 → Fp => shift (Find.spot4 (top t true + m) y))]
  refine (Shared.Gauss.Tool.Hyb.avg_mono _ fun T => ?_).trans (Shared.Gauss.Tool.Hyb.avg_const _ _).le
  have hy : ∀ y, Check.coords (ch t (V (T + shift (Find.spot4 (top t true + m) y))) true m) = Check.coords (ch t (V T) true m) + y :=
    fun y => Find.ch_spot4 fun c => hV _ (Find.spot4_untied hrt y) T true _ (by
      show top t true + m + (c : ℕ) < (count t true).1
      have := c.isLt; have := top_count t; omega)
  simp only [hy]
  refine ENNReal.div_le_div_right ?_ _
  rw [Finset.sum_boole]
  have h1 := @Find.card_mem (Check.coords (ch t (V T) true m)) Y (fun y => Check.coords (ch t (V T) true m) + y ∈ Y)
    (fun _ => Classical.propDecidable _) fun y h => h
  exact_mod_cast (by convert h1)

theorem rare_any (ok : Ok t) (hV : Moves t shift V) (hfew : t.slots * roots t ≤ 2125260) :
    avg (unif (Table G)) (fun T => if Unlucky t (V T) then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8) := by
  have hk : t.slots ≠ 0 := ok.packed
  have hk2 : (plan t).k2 ≤ 3880 := by have := (sized ok).check.2.2.2; omega
  let Y : Finset (Fin 8 → Fp) := (Icc 1 (plan t).k2).image fun e : ℕ => Check.coords (e : Kp)
  have hY : #Y ≤ 3880 := card_image_le.trans (by rw [Nat.card_Icc]; omega)
  have hpt : ∀ T, (if Unlucky t (V T) then (1 : ℝ≥0∞) else 0) ≤
      (∑ x ∈ range (roots t) ×ˢ range t.slots, if V T false (t.slots * (rest t false + x.1) + x.2) = 0 then (1 : ℝ≥0∞) else 0) +
      ((if Check.coords (ch t (V T) true 8) ∈ ({0} : Finset (Fin 8 → Fp)) then (1 : ℝ≥0∞) else 0) +
        (if Check.coords (ch t (V T) true 24) ∈ Y then (1 : ℝ≥0∞) else 0)) := by
    intro T
    by_cases hb : Unlucky t (V T)
    · rw [if_pos hb]
      rcases unlucky_cases hb with ⟨g, hg, s, hs, e⟩ | e | ⟨e, he, h⟩
      · refine le_add_right (le_trans ?_ (Finset.single_le_sum (f := fun x : ℕ × ℕ =>
          if V T false (t.slots * (rest t false + x.1) + x.2) = 0 then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) (a := (g, s))
          (mem_product.2 ⟨mem_range.2 hg, mem_range.2 hs⟩)))
        simp only [e, if_true, le_refl]
      · refine le_add_left (le_add_right ?_)
        rw [if_pos (by rw [e, map_zero]; exact mem_singleton_self _)]
      · refine le_add_left (le_add_left ?_)
        rw [if_pos (mem_image.2 ⟨e, he, by rw [h]⟩)]
    · rw [if_neg hb]; exact zero_le
  calc avg (unif (Table G)) (fun T => if Unlucky t (V T) then (1 : ℝ≥0∞) else 0)
      ≤ avg (unif (Table G)) (fun T => (∑ x ∈ range (roots t) ×ˢ range t.slots,
          if V T false (t.slots * (rest t false + x.1) + x.2) = 0 then (1 : ℝ≥0∞) else 0) +
          ((if Check.coords (ch t (V T) true 8) ∈ ({0} : Finset (Fin 8 → Fp)) then (1 : ℝ≥0∞) else 0) +
            (if Check.coords (ch t (V T) true 24) ∈ Y then (1 : ℝ≥0∞) else 0))) := Shared.Gauss.Tool.Hyb.avg_mono _ hpt
    _ = (∑ x ∈ range (roots t) ×ˢ range t.slots, avg (unif (Table G)) (fun T =>
          if V T false (t.slots * (rest t false + x.1) + x.2) = 0 then (1 : ℝ≥0∞) else 0)) +
        (avg (unif (Table G)) (fun T => if Check.coords (ch t (V T) true 8) ∈ ({0} : Finset (Fin 8 → Fp)) then (1 : ℝ≥0∞) else 0) +
          avg (unif (Table G)) (fun T => if Check.coords (ch t (V T) true 24) ∈ Y then (1 : ℝ≥0∞) else 0)) := by
      rw [avg_add5, avg_add5, Find.avg_finset_sum]
    _ ≤ (∑ _x ∈ range (roots t) ×ˢ range t.slots, ((1 : ℕ) : ℝ≥0∞) / Fintype.card Fp) +
        ((#({0} : Finset (Fin 8 → Fp)) : ℝ≥0∞) / Fintype.card (Fin 8 → Fp) + (#Y : ℝ≥0∞) / Fintype.card (Fin 8 → Fp)) := by
      refine add_le_add (sum_le_sum fun x hx => ?_) (add_le_add (coin_any hV (by omega) _) (coin_any hV le_rfl _))
      obtain ⟨h1, h2⟩ := mem_product.1 hx
      refine one_place hV (by rw [Nat.mul_add]; omega) ?_
      have := Find.start_le t; have := mem_range.1 h1
      rw [count_false' t, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (mem_range.1 h2)]; omega
    _ ≤ ENNReal.ofReal (2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8) := by
      rw [sum_const, card_product, card_range, card_range, nsmul_eq_mul, ← ENNReal.add_div, ← Nat.cast_add, card_singleton]
      exact Find.rare_sum (by rw [Nat.mul_comm]; exact hfew) (by omega)

theorem rare_half : ENNReal.ofReal (2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8) ≤ 2⁻¹ := by
  rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp]
  exact ENNReal.ofReal_le_ofReal (by norm_num [Moulin.P])
end MoulinHelped.Packed.Ablation.Game.Fit
