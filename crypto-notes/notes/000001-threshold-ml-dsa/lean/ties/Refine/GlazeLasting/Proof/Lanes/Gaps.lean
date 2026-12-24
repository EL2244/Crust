import Refine.GlazeLasting.Statement.Modelled
import Refine.GlazeLasting.Proof.Lanes.Model
import Refine.GlazeLasting.Proof.Lanes.Claims
/-! # The gaps of the claims -/
noncomputable section
namespace Refine.GlazeLasting.Lanes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical
open Glaze (F Four Runs Flow cshake stream firstKept draws)
open Glaze.Argument (sample)
open Mldsa (Gives)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open Coin (Has word_zero word_one)

open _root_.Glaze.Lasting (Sq Draw seven_no_square)
open Finset

theorem mapM_some {α : Type} [Inhabited α] {g : ℕ → Option α} {n : ℕ} {t} (h : (List.range n).mapM g = some t) : t.length = n ∧ ∀ l < n, g l = some t[l]! := by
  induction n generalizing t with
  | zero => cases h; exact ⟨rfl, nofun⟩
  | succ n ih =>
    rw [List.range_succ, List.mapM_append] at h
    cases e : (List.range n).mapM g with
    | none => simp [e] at h
    | some p =>
      cases e' : g n with
      | none => simp [e, e'] at h
      | some v =>
        obtain ⟨i1, i2⟩ := ih e
        obtain rfl : p ++ [v] = t := by simpa [e, e'] using h
        refine ⟨by simp [i1], fun l hl => ?_⟩
        by_cases c : l = n
        · subst c; rw [e', ← i1]; simp
        · rw [i2 l (by omega), getElem!_pos p l (by omega), getElem!_pos (p ++ [v]) l (by simp; omega), List.getElem_append_left]
theorem list_sum (n : ℕ) (G : ℕ → F) : ((List.range n).map G).sum = ∑ i ∈ range n, G i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
variable {L : Layout}
theorem all_get {α : Type} [Inhabited α] (g : Sq L.sources L.masks → α) (z : List α) (s) : (L.all.map g ++ z)[L.number s]! = g s := by
  rcases s with i | m
  · simp [Layout.all, Layout.number, List.getElem?_append_left]
  · simp [Layout.all, Layout.number, List.getElem?_append_left, List.getElem?_append_right]
theorem all_get' {α : Type} [Inhabited α] (g : Sq L.sources L.masks → α) (s) : (L.all.map g)[L.number s]! = g s := by
  simpa using all_get g [] s
theorem all_last {α : Type} [Inhabited α] (g : Sq L.sources L.masks → α) (z : α) : (L.all.map g ++ [z])[L.squares]! = z := by
  rw [show L.squares = (L.all.map g).length by simp [Layout.all, Layout.squares]]; simp
theorem sum_all (G : ℕ → F) : ∑ i ∈ range L.squares, G i = ∑ s, G (L.number s) := by
  rw [Fintype.sum_sum_type, Layout.squares, sum_range_add, sum_range, sum_range]; rfl
theorem lane_gap (h : L.masks / 2 ≤ L.sources) (κ : L.Model) (w : Draw Moulin.P L.sources (L.masks + 1)) (q t : ℕ → F) (y : Lanes) (l : ℕ)
    (hy : y.lanes[l]! = Lane.of L κ w q t) (ρ : Record) (x df : List F)
    (hd : ∀ s < L.squares, df[l * L.squares + s]! = y.lanes[l]!.scale[s]! * x[L.source y.coin s]! - x[L.spare y.group l y.lanes[l]!.place[s]!]!) :
    (y.equation L ρ df l).gap x = ∑ j, κ.ψ 7 w j * (Sum.elim (fun i : Fin L.sources => q i) (fun o : Fin (L.masks + 1) => t o) j -
      κ.truth (fun s => x[L.source y.coin (L.number s)]!) (fun _ => x[L.plain y.coin]!) j) -
        (ρ.spare[5 * y.group + l]! - (∑ i ∈ range L.squares, L.weight i * x[L.spare y.group l i]! ^ 2 - x[L.spare y.group l L.squares]!)) := by
  refine Eq.trans ?_ (κ.gap w seven_no_square h (fun s => x[L.source y.coin (L.number s)]!) (fun _ => x[L.plain y.coin]!) (fun i => x[L.spare y.group l i]!)
    x[L.spare y.group l L.squares]! ρ.spare[5 * y.group + l]! _)
  have e (s : Sq L.sources L.masks) : df[l * L.squares + L.number s]! = κ.sc 7 w s * x[L.source y.coin (L.number s)]! - x[L.spare y.group l (κ.place 7 w s)]! := by
    rw [hd _ (number_lt s), hy, Lane.of, all_get', all_get']
  simp only [Check.Claim.gap, Lanes.equation, List.map_append, List.sum_append, List.map_map, Function.comp_def, list_sum, sum_range_succ, sum_all, e, hy, Lane.of,
    all_get, all_get', all_last, List.map_singleton, List.sum_singleton]
  have f : κ.Lf 7 w (Sum.elim (fun i : Fin L.sources => q i) fun o : Fin (L.masks + 1) => t o) (fun s => x[L.source y.coin (L.number s)]!) (fun _ => x[L.plain y.coin]!) =
      κ.Lf 7 w (Sum.elim (fun i : Fin L.sources => q i) fun o : Fin (L.masks + 1) => t o) 0 0 +
        ∑ s, (-∑ o, κ.ψ 7 w (.inr o) * κ.lin o s) * x[L.source y.coin (L.number s)]! + (-∑ o, κ.ψ 7 w (.inr o) * κ.plain o 0) * x[L.plain y.coin]! := by
    simp only [Glaze.Lasting.Coin.Lf, Glaze.Lasting.Coin.rest, Pi.zero_apply, mul_zero, sum_const_zero, zero_add, mul_add, sum_add_distrib,
      neg_mul, sum_neg_distrib, sum_mul, mul_sum, Fin.sum_univ_one, mul_assoc]
    rw [sum_comm (s := univ) (t := univ) (f := fun o s => κ.ψ 7 w (.inr o) * (κ.lin o s * x[L.source y.coin (L.number s)]!))]
    ring
  rw [f, mul_sum]
  simp only [Glaze.Lasting.Coin.w, Layout.weight, Layout.plain, neg_mul, sum_neg_distrib, mul_assoc]
  ring
theorem modelled : Lanes.Modelled := by
  intro H L far ρ k group view y x lam lk hL hy κ gaps a u t
  have pos : 0 < L.squares := by have := hL.sources_le; unfold Layout.squares; omega
  obtain ⟨z, hz, hY⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨z1, z2⟩ := mapM_some hz
  have yc : y.coin = k := by rw [← hY]
  have yg : y.group = group := by rw [← hY]
  have yl : y.lanes = z := by rw [← hY]
  have hd (l s) (hl : l < 5) (hs : s < L.squares) : (y.shares L x)[l * L.squares + s]! =
      y.lanes[l]!.scale[s]! * x[L.source y.coin s]! - x[L.spare y.group l y.lanes[l]!.place[s]!]! := by
    have := Nat.mul_le_mul_right L.squares (show l ≤ 4 by omega)
    rw [Lanes.shares, flat_range 5 _ pos, getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range, Nat.add_comm (l * L.squares),
      Nat.add_mul_div_right _ _ pos, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs, Nat.zero_add]
  have eg : gaps = (List.range (5 * L.squares)).map (fun _ => (0 : F)) ++ ((List.ofFn fun j : Fin 4 => x[L.mu (k / L.per) j]! + lam j * u - lk j) ++
      (List.range 5).map fun l => (y.equation L ρ (y.shares L x) l).gap x) := by
    simp only [gaps, Lanes.claims, flat_range 5 _ pos, List.map_append, List.map_map, List.append_assoc, List.map_ofFn]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun i hi => ?_) (congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun j => ?_)) rfl)
    · have hi := List.mem_range.1 hi
      simp only [Function.comp, Check.Claim.gap, hd _ _ (Nat.div_lt_of_lt_mul (by omega : i < L.squares * 5)) (Nat.mod_lt i pos)]
      simp
    · simp [Check.Claim.gap, yc, u]
  refine ⟨by simp [gaps, claims_length], fun i hi => by simp [eg, List.getElem?_append_left, hi], fun j => ?_, fun l hl => ?_⟩
  · rw [eg, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp), List.getElem?_append_left (by simp),
      List.length_map, List.length_range, Nat.add_sub_cancel_left, List.getElem?_ofFn, dif_pos j.2]
    rfl
  · obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.1 (z2 l hl)
    refine ⟨w, hw, ?_⟩
    rw [eg, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
    have := lane_gap hL.2.2.2.2.2.2.2.2 κ w (ρ.q L k) (ρ.t L k) y l (by rw [yl, ← e]) ρ x _ fun s hs => hd l s hl hs
    rw [yc, yg] at this
    refine Eq.trans ?_ this
    simp [show 5 * L.squares + 4 + l - 5 * L.squares - 4 = l by omega, hl]

end Refine.GlazeLasting.Lanes
