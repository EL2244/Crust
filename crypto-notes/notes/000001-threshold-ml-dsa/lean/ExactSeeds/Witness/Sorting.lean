import ExactSeeds.Proof.Sorting
/-! # The sorting: premises that can be met, and rules that cannot be dropped -/
namespace ExactSeeds.Witness
open Finset ExactSeeds.Sorter Proof.Sorter
open scoped BigOperators

/-- The row with ones at the listed places. -/
def onesAt (l : List ℕ) : Row := fun i => if i ∈ l then 1 else 0
/-- A flag at each multiple of `d`. -/
def every (d : ℕ) : Row := fun i => if i % d = 0 then 1 else 0
instance (x : Row) : Decidable (Lone x) := inferInstanceAs (Decidable (_ ∧ _))
instance (x : Row) (k : Kind) : Decidable (Fits x k) := inferInstanceAs (Decidable (_ ∧ _))
instance good (block : ℕ) (φ : Row) : ∀ L u, Decidable (Good block φ L u)
  | [], _ => inferInstanceAs (Decidable (_ ≤ _))
  | (_, _) :: L, _ => @instDecidableAnd _ _ (@Nat.decidableBallLT _ _ fun _ _ => good block φ L _) _
instance (T : Layout) (φ : Row) : Decidable (Fine T φ) := inferInstanceAs (Decidable (∀ _ < _, _))

/-- For every leak there are flags on its near places and payloads that fit them. -/
theorem sorting_premises (n : ℕ) (l : Leak n) : ∃ (φ : Row) (pay : ℕ → Row),
    (∀ i : Fin (n * 256), φ i = 1 ↔ i ∈ near l) ∧ ∀ i ∈ near l, Fits (pay i) (l i).1 := by
  have h : ∀ k : Kind, Fits (onesAt (match k with | .live => [] | .lone => [9] | _ => [10])) k := by decide +kernel
  refine ⟨fun i => if h : i < n * 256 then (if ⟨i, h⟩ ∈ near l then 1 else 0) else 0,
    fun i => if h : i < n * 256 then onesAt (match (l ⟨i, h⟩).1 with | .live => [] | .lone => [9] | _ => [10]) else 0,
    fun i => by simp, fun i _ => ?_⟩
  simpa using h (l i).1
/-- Each layout of the design sorts as many flags as it has slots, if they are spread, and overflows at one more. -/
theorem design_fills_and_overflows :
    (ones (every 60) 1536 = 26 ∧ lowLayout.ok (every 60) = 1 ∧ ones (every 59) 1536 = 27 ∧ lowLayout.ok (every 59) = 0) ∧
    (ones (every 46) 768 = 17 ∧ keptLayout.ok (every 46) = 1 ∧ ones (every 45) 768 = 18 ∧ keptLayout.ok (every 45) = 0) ∧
    (ones (every 35) 512 = 15 ∧ freshLayout.ok (every 35) = 1 ∧ ones (every 34) 512 = 16 ∧ freshLayout.ok (every 34) = 0) :=
  ⟨⟨by decide +kernel, ok_good (by decide +kernel), by decide +kernel, ok_bad (by decide +kernel)⟩,
    ⟨by decide +kernel, ok_good (by decide +kernel), by decide +kernel, ok_bad (by decide +kernel)⟩,
    by decide +kernel, ok_good (by decide +kernel), by decide +kernel, ok_bad (by decide +kernel)⟩
/-- An inner cap acts below the number of slots: ten flags among sixteen places overflow the low part, and nine do not. -/
theorem inner_cap : lowLayout.ok (onesAt (List.range 10)) = 0 ∧ lowLayout.ok (onesAt (List.range 9)) = 1 :=
  ⟨ok_bad (by decide +kernel), ok_good (by decide +kernel)⟩
/-- With no cap on a block, a full block of the fresh part passes, though the design counts it as an overflow. -/
theorem no_cap_on_block : Layout.ok { freshLayout with block := 8 } (onesAt (List.range 8)) = 1 ∧
    design.fresh.Over (flagged 2 (onesAt (List.range 8))) :=
  ⟨ok_good (by decide +kernel), by_contra fun h =>
    absurd ((fine_iff (T := freshLayout) rfl).2 h) (by decide +kernel)⟩
/-- With the form of degree eight dropped, a full block counts as empty. -/
theorem top_form_dropped : ones (fun _ => 1) 8 = 8 ∧ ∀ k ≤ 8, hot 7 (forms (digits fun _ => 1)) k = if k = 0 then 1 else 0 := by
  decide +kernel
/-- With no cut in the trim, `ν + λ` is 1 on a value below the zone, where `ν'` is 0. -/
theorem no_cut : Fits (onesAt [10]) .edge ∧ value (onesAt [10]) = 0 ∧ 1 + (trim 1 1 (onesAt [10])).2 = 1 ∧
    (trim 1 1 (onesAt [10])).1 = 0 := by decide +kernel
/-- With no term for the lone point in the trim, the lone point is live: its `A` is 511, and the cut leaves it. -/
theorem no_lone_term : Fits (onesAt [9]) .lone ∧ value (onesAt [9]) = 511 ∧
    (trim 1 1 (onesAt [9])).1 + (trim 1 1 (onesAt [9])).2 = 1 := by decide +kernel
/-- The trim needs that side 1 has no borrow. With both, `ν'` is 1 where `A` is `-1`. -/
theorem borrow_on_side : value (onesAt [9, 10]) = -1 ∧ (trim 1 1 (onesAt [9, 10])).1 = 1 := by decide +kernel
/-- One block and two slots. -/
def oneBlock : Layout := ⟨2, by decide, 8, [], []⟩
/-- Without `ok` in the product `Z`, an overflow leaves a slot live or gives it a mark. Three flags overflow two slots, and the
second slot fetches the sum of two payloads that fit. -/
theorem no_ok_in_trim : let φ := onesAt [0, 4, 7]
    oneBlock.ok φ = 0 ∧ Fits (onesAt [2]) .live ∧ Fits (onesAt [2, 10]) .live ∧ Fits (onesAt [2, 9]) .live ∧
    (trim 1 (oneBlock.nu φ 1) (oneBlock.got φ (fun p => onesAt (if p = 0 then [2, 10] else [2])) 1)).1 = 1 ∧
    (trim 1 (oneBlock.nu φ 1) (oneBlock.got φ (fun p => onesAt (if p = 0 then [2, 9] else [2])) 1)).2 = 1 := by
  decide +kernel
/-- Without the term `1 + ok` in the first slot, an overflow gives no mark at all. -/
theorem no_first_mark (T : Layout) (φ : Row) (pay : ℕ → Row) (h : T.ok φ = 0) (j : ℕ) :
    (trim (T.ok φ) (T.nu φ j) (T.got φ pay j)).2 = 0 := by simp [trim, h]
end ExactSeeds.Witness
