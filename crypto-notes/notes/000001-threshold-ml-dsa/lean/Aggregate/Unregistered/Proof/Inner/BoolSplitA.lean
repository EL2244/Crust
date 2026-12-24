import Aggregate.Inner.Proof.BoolHalf.Row
import Aggregate.Unregistered.Proof.Key.ClosePlace
import Aggregate.Unregistered.Proof.Key.CloseShape
import Aggregate.Unregistered.Proof.Key.Ren
import Aggregate.Unregistered.Statement.Inner.Bool
open Aggregate.Circuit.Unregistered Aggregate.Iop.Inner.BoolProof

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Unregistered (fullCirc blockCirc sigCirc renE renT renU renG blockWord sigWord filled)
open Aggregate.Circuit.Rounds.Circ.Slot.Each (remap)
open Aggregate.Iop.Inner.BoolProof (rowB)

namespace Aggregate.Iop.Inner.Any.BoolK.SplitA

def cS (P : Prop) [Decidable P] (c : CCirc) : CCirc :=
  remap c (fun _ k => if P then k else 0) fun r => if P then r else 0

theorem inSlot_eq (s i : ℕ) : inSlot s i = cS (i < s) fullCirc := rfl

theorem exprAt_cS (P : Prop) [Decidable P] (c : CCirc) (cr idx : ℕ) :
    exprAt (cS P c) cr idx = ⟨(exprAt c cr idx).terms, if P then (exprAt c cr idx).konst else 0⟩ := by
  have r := exprAt_remap c (fun _ k => if P then k else 0) (fun r => if P then r else 0) cr idx
  by_cases h : Has c cr idx
  · exact r.1 h
  · obtain ⟨h1, h2⟩ := r.2 h
    show exprAt (remap c _ _) cr idx = _
    rw [h1, h2]
    simp [kc]

theorem rowB_ren (P : Prop) [Decidable P] {c₁ c₂ : CCirc} (f : ℕ → ℕ) {cr i₁ i₂ : ℕ}
    (h : exprAt c₁ cr i₁ = renE f (exprAt c₂ cr i₂)) (z : ℕ → W) (b : ℕ) :
    rowB (cS P c₁) z cr i₁ b = rowB (cS P c₂) (z ∘ f) cr i₂ b := by
  simp only [rowB, exprAt_cS, h, WordExpr.eval, renE, Ren.evalTerms_ren]

theorem flat_get {α : Type} (m : ℕ) (R : ℕ → List α) (hR : ∀ b, (R b).length = m) :
    ∀ k b g, b < k → g < m → ((List.range k).flatMap R)[m * b + g]? = (R b)[g]?
  | 0, b, g, hb, _ => absurd hb (Nat.not_lt_zero _)
  | k + 1, b, g, hb, hg => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hl := Close.flat_length m R hR k
    by_cases h : b < k
    · rw [List.getElem?_append_left (by rw [hl]; nlinarith), flat_get m R hR k b g h hg]
    · have hb' : b = k := by omega
      subst hb'
      rw [List.getElem?_append_right (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]

theorem flat_length' {α : Type} (m : ℕ) (R : ℕ → List α) (hR : ∀ b, (R b).length = m) (k : ℕ) :
    ((List.range k).flatMap R).length = m * k := Close.flat_length m R hR k

theorem block_units_length : blockCirc.units.length = 5 := by
  have := congrArg List.length Close.block_steps
  simpa using this

theorem sig_units_length : sigCirc.units.length = 10 := by
  have := congrArg List.length Close.sig_steps
  simpa using this

theorem blockRows_len (b : ℕ) : (filled 2048 (blockCirc.genRows.map (renG (blockWord b)))).length = 2048 :=
  Close.filled_length _ _ (by rw [List.length_map]; have := Close.block_rows; omega)

theorem gen_get (f : ℕ → ℕ) (L : List GenRow) {n g e : ℕ} (hg : g < n) (he : e < 8) :
    (match (filled n (L.map (renG f)))[g]? with
      | some r => [r.a1, r.b1, r.c1, r.a2, r.b2, r.c2].getD e (kc 0)
      | none => kc 0) =
    renE f (match L[g]? with
      | some r => [r.a1, r.b1, r.c1, r.a2, r.b2, r.c2].getD e (kc 0)
      | none => kc 0) := by
  by_cases h : g < L.length
  · rw [filled, List.getElem?_append_left (by simpa using h), List.getElem?_map, List.getElem?_eq_getElem h]
    simp only [Option.map_some]
    interval_cases e <;> rfl
  · rw [filled, List.getElem?_append_right (by simpa using h), List.getElem?_replicate,
      List.getElem?_eq_none (not_lt.1 h)]
    simp only [List.length_map]
    rw [if_pos (by omega)]
    interval_cases e <;> rfl

theorem full_gen_block {b g e : ℕ} (hb : b < 30) (hg : g < 2048) (he : e < 8) :
    exprAt fullCirc 0 (8 * (2048 * b + g) + e) = renE (blockWord b) (exprAt blockCirc 0 (8 * g + e)) := by
  have h1 : (8 * (2048 * b + g) + e) / 8 = 2048 * b + g := by omega
  have h2 : (8 * (2048 * b + g) + e) % 8 = e := by omega
  have h3 : (8 * g + e) / 8 = g := by omega
  have h4 : (8 * g + e) % 8 = e := by omega
  have hl := flat_length' 2048 _ blockRows_len 30
  simp only [exprAt, zero_ne_one, if_false, h1, h2, h3, h4, Close.full_rows]
  rw [List.getElem?_append_left (by rw [hl]; omega), flat_get 2048 _ blockRows_len 30 b g hb hg]
  generalize blockCirc.genRows = L
  exact gen_get _ _ hg he

theorem full_gen_sig {g e : ℕ} (hg : g < 4096) (he : e < 8) :
    exprAt fullCirc 0 (8 * (61440 + g) + e) = renE sigWord (exprAt sigCirc 0 (8 * g + e)) := by
  have h1 : (8 * (61440 + g) + e) / 8 = 61440 + g := by omega
  have h2 : (8 * (61440 + g) + e) % 8 = e := by omega
  have h3 : (8 * g + e) / 8 = g := by omega
  have h4 : (8 * g + e) % 8 = e := by omega
  have hl := flat_length' 2048 _ blockRows_len 30
  simp only [exprAt, zero_ne_one, if_false, h1, h2, h3, h4, Close.full_rows]
  rw [List.getElem?_append_right (by rw [hl]; omega), hl, show 61440 + g - 2048 * 30 = g by omega]
  generalize sigCirc.genRows = L
  exact gen_get _ _ hg he

theorem blockUnits_len (b : ℕ) : (blockCirc.units.map (renU (128 * b + ·) (blockWord b))).length = 5 := by
  rw [List.length_map, block_units_length]

theorem full_unit_block {b i l : ℕ} (hb : b < 30) (hi : i < 5) (hl32 : l < 32) :
    exprAt fullCirc 1 (32 * (5 * b + i) + l) = renE (blockWord b) (exprAt blockCirc 1 (32 * i + l)) := by
  have hl := flat_length' 5 _ blockUnits_len 30
  have h1 : (32 * (5 * b + i) + l) / 32 = 5 * b + i := by omega
  have h3 : (32 * i + l) / 32 = i := by omega
  have h2 : (32 * (5 * b + i) + l) % 32 = l := by omega
  have h4 : (32 * i + l) % 32 = l := by omega
  simp only [exprAt, if_true, h1, h2, h3, h4, Close.full_units]
  rw [List.getElem?_append_left (by rw [hl]; omega), flat_get 5 _ blockUnits_len 30 b i hb hi, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [block_units_length]; exact hi)]
  simp only [Option.map_some]
  split_ifs <;> rfl

theorem full_unit_sig {i l : ℕ} (hi : i < 10) (hl32 : l < 32) :
    exprAt fullCirc 1 (32 * (150 + i) + l) = renE sigWord (exprAt sigCirc 1 (32 * i + l)) := by
  have hl := flat_length' 5 _ blockUnits_len 30
  have h1 : (32 * (150 + i) + l) / 32 = 150 + i := by omega
  have h3 : (32 * i + l) / 32 = i := by omega
  have h2 : (32 * (150 + i) + l) % 32 = l := by omega
  have h4 : (32 * i + l) % 32 = l := by omega
  simp only [exprAt, if_true, h1, h2, h3, h4, Close.full_units]
  rw [List.getElem?_append_right (by rw [hl]; omega), hl, show 150 + i - 5 * 30 = i by omega, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [sig_units_length]; exact hi)]
  simp only [Option.map_some]
  split_ifs <;> rfl

theorem rowB_high (P : Prop) [Decidable P] (c : CCirc) (hc : c.genRows.length ≤ 1024) (z : ℕ → W) {g e : ℕ}
    (hg : 1024 ≤ g) (he : e < 8) (b : ℕ) : rowB (cS P c) z 0 (8 * g + e) b = false := by
  have h : exprAt c 0 (8 * g + e) = kc 0 := by
    simp only [exprAt, zero_ne_one, if_false, show (8 * g + e) / 8 = g by omega]
    rw [List.getElem?_eq_none (by omega)]
  simp [rowB, exprAt_cS, h, kc, WordExpr.eval, evalTerms]

end Aggregate.Iop.Inner.Any.BoolK.SplitA
