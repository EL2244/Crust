import Refine.GlazeLevers.Proof.Lanes.Squared
import Refine.GlazeLevers.Proof.Lanes.Calls
/-! # The gaps of the claims -/
noncomputable section
namespace Refine.GlazeLevers.Lanes
open Classical Finset
open Glaze (F)
open GlazeLasting.Layout (value)
open GlazeLasting.Lanes (placeOf placeOf_inr mapM_some list_sum flat_range)
open _root_.Glaze.Lasting (root seven_no_square isSquare_mul_of_not)

variable {L : Layout}
theorem count_not (p : ℕ → Prop) [DecidablePred p] (n) : Nat.count p n + Nat.count (¬ p ·) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.count_succ, Nat.count_succ]; by_cases z : p n <;> simp [z] at ih ⊢ <;> omega
theorem count_imp {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ j, p j → q j) (n) : Nat.count p n ≤ Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  exact card_le_card fun j m => mem_filter.2 ⟨(mem_filter.1 m).1, h j (mem_filter.1 m).2⟩
theorem place_inj (p : ℕ → Prop) {s t} (hs : s < L.squares) (ht : t < L.squares) (e : L.place p s = L.place p t) : s = t := by
  have sq : L.squares = L.sources + L.masks := rfl
  have lt {x} (hx : x < L.squares) (c : L.sources ≤ x ∧ p (x - L.sources)) : Nat.count p (x - L.sources) < Nat.count p L.masks := Nat.count_strict_mono c.2 (by omega)
  rw [place_eq, place_eq, placeOf, placeOf] at e
  split_ifs at e with a b b
  · have := Nat.count_injective a.2 b.2 e; omega
  · have := lt hs a; omega
  · have := lt ht b; omega
  · exact Nat.count_injective (p := fun s => ¬ (L.sources ≤ s ∧ p (s - L.sources))) a b (by omega)
theorem sum_place (p : ℕ → Prop) (φ : ℕ → F) : ∑ s ∈ range L.squares, φ (L.place p s) = ∑ i ∈ range L.squares, φ i := by
  have inj : Set.InjOn (L.place p) (range L.squares : Finset ℕ) := fun s hs t ht => place_inj p (mem_range.1 hs) (mem_range.1 ht)
  rw [← sum_image inj]
  congr 1
  refine eq_of_subset_of_card_le (fun i hi => ?_) (by rw [card_image_of_injOn inj])
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hi
  exact mem_range.2 (place_lt L p (mem_range.1 hs))
variable (f : List (ℕ → F)) (ψ ω q t : ℕ → F)
theorem odd_le : Nat.count (fun j => ¬ IsSquare (Lane.factor L f ψ (L.one + 1 + j))) L.masks ≤ L.masks / 2 := by
  unfold Lane.factor Lane.times
  split
  · have := count_not (fun j => ¬ IsSquare (Lane.sum L f ψ (L.one + 1 + j))) L.masks
    have := count_imp (p := fun j => ¬ IsSquare (7 * Lane.sum L f ψ (L.one + 1 + j))) (q := fun j => ¬ ¬ IsSquare (Lane.sum L f ψ (L.one + 1 + j)))
      (fun j a b => a (isSquare_mul_of_not seven_no_square b)) L.masks
    omega
  · simp only [one_mul]; omega
theorem on_mask (h : L.masks / 2 ≤ L.sources) {j} (hj : j < L.masks) : let x := Lane.factor L f ψ (L.one + 1 + j)
    Lane.weight L f ψ (L.sources + j) * root (if IsSquare x then x else x / 7) ^ 2 = x := by
  intro x
  have := odd_le (L := L) f ψ
  rw [Lane.weight, Lane.spot, place_eq, placeOf_inr, Layout.weight, Glaze.Lasting.spareWeight]
  by_cases c : IsSquare x
  · rw [if_neg (not_not.2 c), if_neg (by omega), if_pos c, one_mul, Glaze.Lasting.root_sq seven_no_square c]
  · have n : (7 : F) ≠ 0 := by decide
    have := (Nat.count_strict_mono (p := fun j => ¬ IsSquare (Lane.factor L f ψ (L.one + 1 + j))) c hj).trans_le this
    rw [if_pos c, if_pos (by convert this), if_neg c, Glaze.Lasting.root_sq seven_no_square, mul_div_cancel₀ _ n]
    rw [show x / 7 = 7 * x * (7⁻¹ * 7⁻¹) by field_simp]
    exact (isSquare_mul_of_not seven_no_square c).mul (.mul_self _)
theorem weight_ne (s) : Lane.weight L f ψ s ≠ 0 := by
  rw [Lane.weight, Layout.weight, Glaze.Lasting.spareWeight]; split <;> decide
theorem lane_gap (h : L.Fits) (nz : ∀ s < L.sources, ω s ≠ 0) (y : Lanes) (l : ℕ) (hy : y.lanes[l]! = Lane.of L f ψ ω q t) (x ss df : List F)
    (hd : ∀ s < L.squares, df[l * L.squares + s]! = value (fun s => x[L.source y.coin s]!) y.lanes[l]!.forms[s]! - x[L.spare y.group l y.lanes[l]!.place[s]!]!) :
    let a (s : ℕ) := x[L.source y.coin s]!
    (y.equation L ss df l).gap x = Lane.times L f ψ * ∑ j ∈ range (L.masks + 1), ψ j * (t j - ∑ i ∈ range L.atoms, f[j]! i * L.truth a i) +
      ∑ s ∈ range L.sources, Lane.onSquare L f ψ ω s * (q s - a s ^ 2) -
      (ss[5 * y.group + l]! - (∑ i ∈ range L.squares, L.weight i * x[L.spare y.group l i]! ^ 2 - x[L.spare y.group l L.squares]!)) := by
  intro a
  have sq : L.squares = L.sources + L.masks := rfl
  set G := Lane.factor L f ψ with hG
  let sp (i : ℕ) := x[L.spare y.group l i]!
  let φ (s : ℕ) := value a (Lane.of L f ψ ω q t).forms[s]!
  have pl (s) (hs : s < L.squares) : (Lane.of L f ψ ω q t).place[s]! = Lane.spot L f ψ s := by simp [Lane.of, hs]
  have lin (s) (hs : s < L.squares + 1) : (Lane.of L f ψ ω q t).linear[s]! = -G s := by simp [Lane.of, hs, hG]
  have forms : ∑ s ∈ range L.squares, Lane.weight L f ψ s * φ s ^ 2 = ∑ s ∈ range L.sources, Lane.onSquare L f ψ ω s * a s ^ 2 +
      ∑ i ∈ range L.crosses.length, G (L.crossed + i) * (a L.crosses[i]!.1 * a L.crosses[i]!.2.1) + ∑ j ∈ range L.masks, G (L.one + 1 + j) * a (L.sources + j) ^ 2 := by
    rw [sq, sum_range_add, Lane.onSquare, ← squared L _ _ ω a h fun s hs => mul_ne_zero (weight_ne f ψ s) (nz s hs)]
    congr 1
    · exact sum_congr rfl fun s m => by simp [φ, Lane.of, List.getElem?_append_left, mem_range.1 m]
    · refine sum_congr rfl fun j m => ?_
      rw [hG, ← on_mask f ψ h.2.2.2.2.2.2.2.2 (mem_range.1 m), mul_assoc, ← mul_pow]
      simp [φ, Lane.of, mem_range.1 m, value]
  have truth : Lane.times L f ψ * ∑ j ∈ range (L.masks + 1), ψ j * ∑ i ∈ range L.atoms, f[j]! i * L.truth a i = ∑ s ∈ range (L.squares + 1), G s * a s + G L.one +
      ∑ j ∈ range L.masks, G (L.one + 1 + j) * a (L.sources + j) ^ 2 + ∑ i ∈ range L.crosses.length, G (L.crossed + i) * (a L.crosses[i]!.1 * a L.crosses[i]!.2.1) := by
    have : Lane.times L f ψ * ∑ j ∈ range (L.masks + 1), ψ j * ∑ i ∈ range L.atoms, f[j]! i * L.truth a i = ∑ i ∈ range L.atoms, G i * L.truth a i := by
      simp only [hG, Lane.factor, Lane.sum, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have ec : L.crossed = L.one + 1 + L.masks := rfl
    rw [this, Layout.atoms, sum_range_add, Layout.crossed, sum_range_add, sum_range_succ, ← ec]
    congr 1; congr 1; congr 1
    · exact sum_congr rfl fun s m => by rw [Layout.truth, if_pos (show s < L.one from mem_range.1 m)]
    · simp [Layout.truth]
    · exact sum_congr rfl fun j m => by
        have := mem_range.1 m
        rw [Layout.truth, if_neg (by omega), if_neg (by omega), if_pos (by omega), show L.one + 1 + j - L.one - 1 = j by omega]
    · exact sum_congr rfl fun i _ => by rw [Layout.truth, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  have spare := sum_place (L := L) (fun j => ¬ IsSquare (G (L.one + 1 + j))) fun i => L.weight i * sp i ^ 2
  have both : ∑ s ∈ range L.squares, -(2 * L.weight y.lanes[l]!.place[s]! * df[l * L.squares + s]!) * x[L.spare y.group l y.lanes[l]!.place[s]!]! -
      ∑ s ∈ range L.squares, L.weight y.lanes[l]!.place[s]! * df[l * L.squares + s]! ^ 2 =
        ∑ i ∈ range L.squares, L.weight i * sp i ^ 2 - ∑ s ∈ range L.squares, Lane.weight L f ψ s * φ s ^ 2 := by
    rw [← spare, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun s m => ?_
    rw [hd s (mem_range.1 m), hy, pl s (mem_range.1 m)]
    simp only [Lane.weight, Lane.spot, φ, sp, ← hG]; ring
  have first : ∑ s ∈ range (L.squares + 1), y.lanes[l]!.linear[s]! * a s = -∑ s ∈ range (L.squares + 1), G s * a s := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun s m => by rw [hy, lin s (mem_range.1 m), neg_mul]
  simp only [GlazeLasting.Check.Claim.gap, Lanes.equation, List.map_append, List.sum_append, List.map_map, Function.comp_def, list_sum, List.map_singleton, List.sum_singleton]
  rw [first, show y.lanes[l]!.constant = _ from congrArg Lane.constant hy]
  simp only [Lane.of, mul_sub, sum_sub_distrib, ← hG]
  linear_combination both - forms + truth
theorem weighed : Weighed := by
  intro H L far ρ k group view y x ss lam lk hL hy f gaps a
  have pos : 0 < L.squares := by have := hL.2.2.2.2.1; unfold Layout.squares Layout.sources; omega
  obtain ⟨z, hz, hY⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨z1, z2⟩ := mapM_some hz
  have yc : y.coin = k := by rw [← hY]
  have yg : y.group = group := by rw [← hY]
  have yl : y.lanes = z := by rw [← hY]
  have ld := differences_length y L
  have hd (l s) (hl : l < 5) (hs : s < L.squares) : (y.shares L x)[l * L.squares + s]! =
      value (fun s => x[L.source y.coin s]!) y.lanes[l]!.forms[s]! - x[L.spare y.group l y.lanes[l]!.place[s]!]! := by
    have := Nat.mul_le_mul_right L.squares (show l ≤ 4 by omega)
    rw [Lanes.shares, Lanes.differences, flat_range 5 _ pos, List.map_map, getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range, Function.comp,
      (GlazeLasting.Coin.split_at hs).1, (GlazeLasting.Coin.split_at hs).2, List.map_cons, List.sum_cons, List.map_map, value]
    simp only [Function.comp_def, smul_eq_mul]; ring
  have eg : gaps = (List.range (5 * L.squares)).map (fun _ => (0 : F)) ++ ((List.ofFn fun j : Fin 4 => x[L.mu (k / L.per) j]! + lam j * a L.squares - lk j) ++
      (List.range 5).map fun l => (y.equation L ss (y.shares L x) l).gap x) := by
    simp only [gaps, Lanes.claims, List.map_append, List.map_map, List.append_assoc, List.map_ofFn]
    refine congrArg₂ (· ++ ·) (List.ext_getElem (by simp [ld]) fun i h1 _ => ?_) (congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun j => ?_)) rfl)
    · have hi : i < (y.differences L).length := by simpa using h1
      simp [GlazeLasting.Check.Claim.gap, Lanes.shares, hi]
    · simp [GlazeLasting.Check.Claim.gap, yc, a]
  refine ⟨by simp [eg], fun i hi => by simp [eg, List.getElem?_append_left, hi], fun j => ?_, fun l hl => ?_⟩
  · rw [eg, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp), List.getElem?_append_left (by simp),
      List.length_map, List.length_range, Nat.add_sub_cancel_left, List.getElem?_ofFn, dif_pos j.2]
    rfl
  · obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.1 (z2 l hl)
    refine ⟨w, hw, ?_⟩
    have nz : ∀ s < L.sources, w.2[s]! ≠ 0 := fun s hs => by
      simp only [words, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hw
      obtain ⟨⟨p, i⟩, -, ⟨o, j⟩, ho, rfl⟩ := hw
      have : o.length = L.sources := Glaze.draws_length ho
      rw [getElem!_pos _ s (by simpa [this] using hs), List.getElem_map]; exact Units.ne_zero _
    intro psi
    rw [eg, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
    have := lane_gap f psi (w.2[·]!) (ρ.q L k) (ρ.t L k) hL nz y l (by rw [yl, ← e]) x ss _ fun s hs => hd l s hl hs
    rw [yc, yg] at this
    refine Eq.trans ?_ this
    simp [show 5 * L.squares + 4 + l - 5 * L.squares - 4 = l by omega, hl]
end Refine.GlazeLevers.Lanes
