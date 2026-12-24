import Refine.Flat.Proof.Table.Main
/-! # The circuit with a message for each slot differs in eight inputs -/
namespace Refine.Flat.Table
open Finset Refine.Flat.Tables Aggregate.Iop Aggregate.Iop.Inner Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Circuit.Rounds.Circ.Slot.Each
open Aggregate.Flat (cat circuit)
open scoped Classical

theorem exprAt_circuit (cr idx : ℕ) : exprAt circuit cr idx =
    if cr = 1 ∧ idx / 8 = 8 then wd (8176 + idx % 8) else exprAt eachCirc cr idx := by
  have hl : eachCirc.units.length = 10 := BoolProof.form_each.2.1
  unfold circuit
  generalize eachCirc = c at hl ⊢
  unfold exprAt
  by_cases h : cr = 1
  · simp only [h, if_true, true_and, List.getElem?_modify]
    by_cases e : 2 = idx / 32
    · rw [List.getElem?_eq_getElem (show idx / 32 < c.units.length by omega)]
      simp only [e, if_true, Option.map_eq_map, Option.map_some]
      by_cases a : idx / 8 = 8
      · rw [if_pos a, dif_pos (by omega), if_pos (by omega), show idx % 32 = idx % 8 by omega]
      · rw [if_neg a]
        split
        · rw [if_neg (by omega)]
        · rfl
    · rw [if_neg (show ¬ idx / 8 = 8 by omega)]
      cases c.units[idx / 32]? <;> simp [e]
  · simp only [h, if_false, false_and]
theorem exprAt_each {idx : ℕ} (h : idx / 8 = 8) : exprAt eachCirc 1 idx = wd (6496 + idx % 8) := by
  obtain ⟨h1, h2⟩ := each_inputs (idx % 8) (by omega)
  rw [show 64 + idx % 8 = idx by omega] at h1 h2
  generalize exprAt eachCirc 1 idx = e at h1 h2
  obtain ⟨_ | ⟨t, _ | _⟩, k⟩ := e
  · exact nomatch h2
  · cases t <;> simp_all [wd]
  · simp at h2
theorem remap_each : remap eachCirc (fun p k => if p ∈ pub then 0 else k) id = eachCirc := by
  rw [eachCirc, remap_remap]
  congr 1
  funext p k
  split_ifs <;> rfl

variable {L : Type} [Field L] [CharP L 2]

omit [CharP L 2] in
theorem word_term (v w : ℕ) {b b' : ℕ} (hb : b < 2 ^ 6) : ((wd v).terms.map fun t => if puts t w b b' then (1 : L) else 0).sum =
    if w = v then if b = b' then 1 else 0 else 0 := by
  have : puts (.rot v ones 0) w b b' ↔ w = v ∧ b = b' := by
    have : ones.getLsbD b = true := by rw [ones, BitVec.getLsbD_allOnes]; exact decide_eq_true hb
    simp only [puts, this, true_and]
    omega
  simp only [wd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, this, ite_and]

theorem each_terms (ρ : ℕ) {w b : ℕ} (hw : w < 2 ^ 13) (hb : b < 2 ^ 6) : slotTable L eachCirc ρ (b + 2 ^ 6 * w) =
    slotTable L circuit ρ (b + 2 ^ 6 * w) + if ρ / 64 % 2 = 1 ∧ ρ / 128 / 8 = 8 then
      (if w = 8176 + ρ / 128 % 8 then if b = ρ % 64 then 1 else 0 else 0) +
        if w = 6496 + ρ / 128 % 8 then if b = ρ % 64 then 1 else 0 else 0 else 0 := by
  rw [slotTable_terms _ _ hw hb, slotTable_terms _ _ hw hb, exprAt_circuit]
  split
  · rename_i h
    rw [h.1, exprAt_each h.2, word_term _ _ hb, word_term _ _ hb, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · rw [add_zero]
omit [CharP L 2] in
theorem each_constants (ρ : ℕ) : slotTable L eachCirc ρ (2 ^ 19) = slotTable L circuit ρ (2 ^ 19) := by
  rw [slotTable, slotTable, if_neg (lt_irrefl _), if_neg (lt_irrefl _), remap_each, Aggregate.Flat.Boolean.remap_circuit,
    exprAt_circuit]
  by_cases h : ρ / 64 % 2 = 1 ∧ ρ / 128 / 8 = 8
  · rw [if_pos h, h.1, exprAt_each h.2]; rfl
  · rw [if_neg h]
theorem extend_eqv (n : ℕ) (p q : ℕ → L) : extend n p (eqv n q) = eqPt n p q := FrontProof.sum_eqv_eqv p q n

/-- **The closing sum of the registered form,** with the correction that the code adds. -/
theorem closing_each (row p : ℕ → L) (x : L) : closing eachCirc row p x = closing circuit row p x +
    (1 + x) * (row 6 * eqv 10 (drop 10 row) 8 * eqPt 3 (drop 7 row) p) *
      (eqv 10 (drop 3 p) 1022 + eqv 10 (drop 3 p) 812) * eqPt 6 row (drop 13 p) := by
  set W := eqv 10 (drop 3 p) 1022 + eqv 10 (drop 3 p) 812 with hW
  have inner (ρ : ℕ) : (extend 13 p fun w => extend 6 (drop 13 p) fun b => slotTable L eachCirc ρ (b + 2 ^ 6 * w)) =
      (extend 13 p fun w => extend 6 (drop 13 p) fun b => slotTable L circuit ρ (b + 2 ^ 6 * w)) +
        if ρ / 64 % 2 = 1 ∧ ρ / 128 / 8 = 8 then W * eqv 3 p (ρ / 128 % 8) * eqv 6 (drop 13 p) (ρ % 64) else 0 := by
    rw [extend_congr (fun _ _ => rfl) fun w hw => (extend_congr (fun _ _ => rfl) fun b hb => each_terms ρ hw hb).trans
      (extend_add _ _ _ _), extend_add]
    refine congrArg _ ?_
    split
    · have l8 : ρ / 128 % 8 < 2 ^ 3 := by omega
      have one (v g : ℕ) (hv : v + ρ / 128 % 8 = ρ / 128 % 8 + 2 ^ 3 * g) (hg : g < 2 ^ 10) :
          (extend 13 p fun w => extend 6 (drop 13 p) fun b =>
            if w = v + ρ / 128 % 8 then if b = ρ % 64 then (1 : L) else 0 else 0) =
          eqv 3 p (ρ / 128 % 8) * eqv 10 (drop 3 p) g * eqv 6 (drop 13 p) (ρ % 64) := by
        rw [← eqv_add 3 10 p l8, ← hv, ← extend_pick (n := 3 + 10) (by omega)]
        refine extend_congr (fun _ _ => rfl) fun w _ => ?_
        split
        · rw [extend_pick (by omega), mul_one]
        · simp [extend]
      simp only [extend_add]
      rw [one 8176 1022 (by omega) (by norm_num), one 6496 812 (by omega) (by norm_num), hW]
      ring
    · simp [extend]
  have outer : (extend 20 row fun ρ => if ρ / 64 % 2 = 1 ∧ ρ / 128 / 8 = 8 then
      W * eqv 3 p (ρ / 128 % 8) * eqv 6 (drop 13 p) (ρ % 64) else 0) =
      row 6 * eqv 10 (drop 10 row) 8 * eqPt 3 (drop 7 row) p * W * eqPt 6 row (drop 13 p) := by
    have d7 : drop 1 (drop 6 row) = drop 7 row := funext fun k => congrArg row (by omega)
    have d10 : drop 3 (drop 7 row) = drop 10 row := funext fun k => congrArg row (by omega)
    rw [← extend_eqv 6, ← extend_mul]
    refine (extend_split 6 14 row _).trans (extend_congr (fun _ _ => rfl) fun b hb => ?_)
    refine (extend_split 1 13 _ _).trans ?_
    rw [extend_one, d7]
    have z : (extend 13 (drop 7 row) fun v => if (b + 2 ^ 6 * (0 + 2 ^ 1 * v)) / 64 % 2 = 1 ∧
        (b + 2 ^ 6 * (0 + 2 ^ 1 * v)) / 128 / 8 = 8 then W * eqv 3 p ((b + 2 ^ 6 * (0 + 2 ^ 1 * v)) / 128 % 8) *
          eqv 6 (drop 13 p) ((b + 2 ^ 6 * (0 + 2 ^ 1 * v)) % 64) else 0) = 0 :=
      sum_eq_zero fun v _ => mul_eq_zero_of_right _ (if_neg (by omega))
    have o : (extend 13 (drop 7 row) fun v => if (b + 2 ^ 6 * (1 + 2 ^ 1 * v)) / 64 % 2 = 1 ∧
        (b + 2 ^ 6 * (1 + 2 ^ 1 * v)) / 128 / 8 = 8 then W * eqv 3 p ((b + 2 ^ 6 * (1 + 2 ^ 1 * v)) / 128 % 8) *
          eqv 6 (drop 13 p) ((b + 2 ^ 6 * (1 + 2 ^ 1 * v)) % 64) else 0) =
        eqv 10 (drop 10 row) 8 * W * eqv 6 (drop 13 p) b * eqPt 3 (drop 7 row) p := by
      rw [← extend_eqv 3, ← extend_mul]
      refine (extend_split 3 10 _ _).trans (extend_congr (fun _ _ => rfl) fun l hl => ?_)
      rw [d10, extend_congr (g := fun h => if h = 8 then W * eqv 3 p l * eqv 6 (drop 13 p) b else 0) (fun _ _ => rfl)
        fun h _ => ?_, extend_pick (by norm_num)]
      · ring
      · by_cases e : h = 8
        · rw [if_pos e, if_pos (by omega), show (b + 2 ^ 6 * (1 + 2 ^ 1 * (l + 2 ^ 3 * h))) / 128 % 8 = l by omega,
            show (b + 2 ^ 6 * (1 + 2 ^ 1 * (l + 2 ^ 3 * h))) % 64 = b by omega]
        · rw [if_neg e, if_neg (by omega)]
    rw [z, o]
    show _ + row 6 * _ = _
    ring
  rw [closing_eq, closing_eq, extend_congr (fun _ _ => rfl) fun ρ _ => inner ρ, extend_add, outer,
    extend_congr (fun _ _ => rfl) fun ρ _ => each_constants ρ]
  ring

end Refine.Flat.Table
