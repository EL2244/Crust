import RobustTables.Proof.Joined.RowsShapeDegree

/-! # The joined account of a run is small, and keeps to the caps -/
noncomputable section
namespace RobustTables.Knots
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTools (Quad Claim Checks Affine)
open RobustTables.Rowing (length_all length_products length_flat)
open Groups (Row Grouped lone spread_lone own_lone)

/-! ## Any statement -/
section Any
variable {η K : Type} [CommRing K] (x : Grouped η K)
theorem length_spread : x.spread.all.length = x.inner.length + x.rows.length := by
  rw [length_all]; simp only [Grouped.spread, List.length_map]
theorem count_eq : x.count = x.shared.length + ((x.inner.map (·.prods.length)).sum + (x.rows.map (·.prods.length)).sum) := by
  rw [Grouped.count, length_products]; simp only [Grouped.own, List.map_map, comp_def]
/-- With nothing to fold, the statement has no product. -/
theorem plain_of_count (h : x.count = 0) : x.spread.Plain := by
  obtain ⟨a, c⟩ := Nat.add_eq_zero_iff.1 h
  have e : x.spread = x.own := by
    simp [Grouped.spread, Grouped.own, List.length_eq_zero_iff.1 a, Row.spread]
  rw [Claim.Plain, e]
  exact List.length_eq_zero_iff.1 c
theorem count_lone (y : Claim η K) : (lone y).count = y.products.length := by
  rw [Grouped.count, own_lone]; exact zero_add _
theorem ok_lone (y : Claim η K) (cap : ℕ) : (lone y).Ok cap ↔ y.Ok cap := by
  rw [Grouped.Ok, Claim.Ok, spread_lone, count_lone]
end Any

variable {p : Profile} {X : Firm p} {J : X.Joint} {C : Finset p.Party}
theorem flat_lone (S : J.Statement) : flat C (fun c => lone (S c)) = S := funext fun c => spread_lone (S c)
/-- **A plain statement within the caps is allowed.** -/
theorem allowed_lone {S : J.Statement} (h : Admitted C S) : Allowed C fun c => lone (S c) := by
  refine ⟨fun c => (ok_lone _ _).2 (h.1 c), ?_⟩
  rw [flat_lone]
  exact h.2

/-! ## Counts -/
variable [Fintype X.R.Slot] (b : Name) (j : p.Party) (u : J.R.Sight)
omit [Fintype X.R.Slot] in
theorem length_keys : (keyPlaces J b).length = #(J.R.zone b) * 2816 := by rw [keyPlaces, List.length_map, List.length_range]
/-- A message has at most 14 elements of a level and one element of Open for each slot of the batch. -/
theorem loose_le : (univ.toList.filter fun x => decide (j ∈ (u.frame b (.inr x)).P)).length ≤ 14 + #(J.R.zone b) := by
  rw [← List.toFinset_card_of_nodup ((nodup_toList _).filter _)]
  refine (card_le_card (t := ((univ : Finset (Fin 15)).erase 0).disjSum (J.R.zone b)) fun x hx => ?_).trans (by simp)
  have h := of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 hx)).2
  rcases x with m | s <;> simp only [Course.Sight.frame] at h <;> split_ifs at h with k
  · exact inl_mem_disjSum.2 (mem_erase.2 ⟨fun e => by have := k.2.2.1; simp [e] at this, mem_univ _⟩)
  · exact absurd h (notMem_empty _)
  · exact inr_mem_disjSum.2 k.2
  · exact absurd h (notMem_empty _)
theorem length_message (θ : List J.Bundle) (m : J.R.Msg) : (onMessage b j u θ m).length ≤ θ.length + 14 + #(J.R.zone b) := by
  rw [onMessage, List.length_append, List.length_map, List.length_map, add_assoc]
  exact add_le_add ((List.length_filter_le ..).trans (List.length_map ..).le) (loose_le b j u)
theorem count_tally (e : J.R.Λ) : (onTally b j u e).1.length ≤ #(J.R.zone b) ∧
    ((onTally b j u e).1.map (·.prods.length)).sum + (onTally b j u e).2.prods.length ≤ 2 * #(J.R.zone b) + 1 := by
  unfold onTally
  dsimp only
  split
  · have := card_insert_le default (J.R.zone b)
    simp only [List.length_nil, List.map_nil, List.sum_nil, List.length_append, List.length_map, length_toList]
    omega
  · simp only [List.map_map, comp_def, List.length_map, List.length_nil, List.length_zipIdx, length_toList, List.map_const', List.sum_replicate, smul_eq_mul]
    omega
variable (θ : Name → List J.Bundle) (r : J.Record)
theorem inner_joined : (joinedRun θ b j r .word).inner.length ≤ #(J.R.zone b) := by
  simp only [joinedRun]
  cases r.entry with
  | none => exact Nat.zero_le _
  | some e => exact (count_tally b j r.now e).1
/-- **The joined account folds at most 2,818 products for each slot of the batch, and one more.** -/
theorem count_joined : (joinedRun θ b j r .word).count ≤ 2818 * #(J.R.zone b) + 1 := by
  rw [count_eq, show 2818 * #(J.R.zone b) + 1 = #(J.R.zone b) * 2816 + (2 * #(J.R.zone b) + 1) by omega]
  refine add_le_add (length_keys b).le ?_
  simp only [joinedRun, List.map_append, List.sum_append, List.map_map, comp_def, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul, mul_zero,
    zero_add]
  cases r.entry with
  | none => exact Nat.zero_le _
  | some e =>
    simp only [Option.map_some, Option.getD_some, Option.toList_some, List.map_singleton, List.sum_singleton]
    exact (count_tally b j r.now e).2
/-- The rows of the joined account. -/
theorem rows_joined (C : Finset p.Party) :
    (flat C (joinedRun θ b j r) .word).all.length ≤ r.said.length * ((θ b).length + 14 + #(J.R.zone b)) + #(J.R.zone b) + 1 := by
  have a := inner_joined b j θ r
  have c : (joinedRun θ b j r .word).rows.length ≤ r.said.length * ((θ b).length + 14 + #(J.R.zone b)) + 1 := by
    simp only [joinedRun, List.length_append, List.length_map]
    exact add_le_add (length_flat fun y _ => length_message b j y.1 _ y.2) (by cases r.entry <;> simp)
  exact (length_spread (joinedRun θ b j r .word)).le.trans (by omega)
omit [Fintype X.R.Slot] in
/-- A batch has at most `f + 1` slots. -/
theorem zone_le {ε : ℝ} (hX : X.Ok ε) (ok : J.R.Ok) : #(J.R.zone b) ≤ p.f + 1 := by
  have a := (ok.layout b).1
  have c : #(X.crew b) ≤ p.N := by simpa using card_le_univ (X.crew b)
  have := hX.holders.1
  omega
theorem blocks_joined : (joinedRun θ b j r .word).spread.blocks =
    if (joinedRun θ b j r .word).spread.Plain then [] else J.Y.blocks (joinedRun θ b j r .word).count := rfl

/-- **The joined account is allowed under caps that hold its rows, its inputs and its folds.** -/
theorem allowed_joined (ok : J.Ok C) (rows : (flat C (joinedRun θ b j r) .word).all.length ≤ J.Y.cap) (wide : #(J.R.zone b) ≤ J.Y.wide)
    (fold : let n := (joinedRun θ b j r .word).count
      0 < n → (∀ k ∈ J.Y.blocks n, 1 ≤ k ∧ k ≤ 8) ∧ n < (J.Y.blocks n).prod ∧ (J.Y.blocks n).length ≤ J.Y.deep) : Allowed C (joinedRun θ b j r) := by
  let _ : Fintype X.R.R₁ := .ofInjective J.Y.in₁ ok.ledger.words.2.2.1
  have folds (z : ¬ (joinedRun θ b j r .word).spread.Plain) := fold (Nat.pos_of_ne_zero fun e => z (plain_of_count _ e))
  refine ⟨fun c => ?_, straight_joined b j C θ r, Finset.sup_le fun c _ => ?_, fun c => ?_⟩
  · cases c with
    | word =>
      refine ⟨rows, ?_⟩
      split_ifs with z
      · exact (blocks_joined b j θ r).trans (if_pos z)
      · rw [(blocks_joined b j θ r).trans (if_neg z)]
        exact ⟨(folds z).1, (folds z).2.1⟩
    | _ => exact ⟨Nat.zero_le _, (if_pos rfl).mpr rfl⟩
  · cases c with
    | word =>
      show (joinedRun θ b j r .word).spread.blocks.length ≤ _
      rw [blocks_joined]
      split_ifs with z
      exacts [Nat.zero_le _, (folds z).2.2]
    | _ => exact Nat.zero_le _
  · cases c with
    | word => exact (List.length_map ..).le.trans ((inner_joined b j θ r).trans wide)
    | _ => exact Nat.zero_le _
/-- The same from caps that have room for each record with at most `k` messages, among up to 25 holders. -/
theorem allowed_of_room {ε : ℝ} (hX : X.Ok ε) (ok : J.Ok C) (hN : p.N ≤ 25) {k : ℕ} (len : r.said.length ≤ k) (rows : k * ((θ b).length + 23) + 10 ≤ J.Y.cap)
    (wide : 9 ≤ J.Y.wide) (fold : ∀ n ≤ 25363, 0 < n → (∀ k ∈ J.Y.blocks n, 1 ≤ k ∧ k ≤ 8) ∧ n < (J.Y.blocks n).prod ∧ (J.Y.blocks n).length ≤ J.Y.deep) :
    Allowed C (joinedRun θ b j r) := by
  have z : #(J.R.zone b) ≤ 9 := by have := zone_le b hX ok.course; have := hX.holders.1; omega
  refine allowed_joined b j θ r ok ((rows_joined b j θ r C).trans (le_trans ?_ rows)) (z.trans wide) (fold _ ((count_joined b j θ r).trans (by omega)))
  have := Nat.mul_le_mul len (show (θ b).length + 14 + #(J.R.zone b) ≤ (θ b).length + 23 by omega)
  omega
end RobustTables.Knots

namespace RobustTables
open Knots
/-- **The joined account is small, and honest statements are allowed within caps.** -/
theorem joinedAdmitted : JoinedAdmitted := fun p X J _ C ε hX ok => by
  refine ⟨fun θ b j r => ?_, fun _ => allowed_lone, by norm_num⟩
  have n := count_joined b j θ r
  have z := zone_le b hX ok.course
  exact ⟨n, z, fun hN => n.trans (by have := hX.holders.1; omega), rows_joined b j θ r C, allowed_joined b j θ r ok⟩
end RobustTables
