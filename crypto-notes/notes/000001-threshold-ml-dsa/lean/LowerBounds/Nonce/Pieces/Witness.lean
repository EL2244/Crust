import LowerBounds.Nonce.Pieces.Proof.Bound
/-! # Witnesses and controls

Two uniform pieces on one coefficient add into their own window with chance 3/4, so the constant 0.65 cannot fall below
`(3/4)^4`. Exact masses give tests that estimate, and each attempt is covered when the small terms hold its whole rate. Two
fixed pieces always pass, so the bound needs the domination. -/
noncomputable section
namespace LowerBounds.Nonce.Pieces.Witness
open Common LowerBounds.Reductions Finset Classical
open scoped ENNReal

/-- The uniform distribution on two neighbouring residues modulo 15. -/
def pairMass (x : Fin 1 → ZMod 15) : ℝ := if Within 2 x then 1 / 2 else 0

theorem uniform_pair : (∀ x, 0 ≤ pairMass x ∧ pairMass x ≤ 1 / 2) ∧ ∑ x, pairMass x = 1 ∧
    (∑ x, ∑ y, if Within (2 * 1) (x + y - 0) then pairMass x * pairMass y else 0) = 3 / 4 := by
  have w : ∀ x : Fin 1 → ZMod 15, Within 2 x ↔ (x 0).val < 2 := fun x => Fin.forall_fin_one
  refine ⟨fun x => by unfold pairMass; split_ifs <;> norm_num, ?_, ?_⟩
  · rw [sum_congr rfl fun x _ => show pairMass x = if (x 0).val < 2 then 1 / 2 else 0 by simp only [pairMass, w],
      ← sum_filter, sum_const, show #_ = 2 by decide +kernel]
    norm_num
  · rw [← Fintype.sum_prod_type', sum_congr rfl fun x _ => show _ = if (x.1 0 + x.2 0).val < 2 ∧ (x.1 0).val < 2 ∧
      (x.2 0).val < 2 then (1 / 4 : ℝ) else 0 by
        simp only [pairMass, mul_one, sub_zero, w, Pi.add_apply]; split_ifs <;> simp_all <;> norm_num,
      ← sum_filter, sum_const, show #_ = 3 by decide +kernel]
    norm_num

theorem exact_estimates {Data : Type} (μ : Data → PMF (Vec 5 Fq)) (u m) :
    Estimates μ (fun d x => m ≤ mass (μ d) (u + 392) (x + fun _ => 196)) u m :=
  fun _ _ => ⟨id, fun h => h.trans (le_mul_of_one_le_left' (by norm_num))⟩

theorem covered_at_rate {Data : Type} (A : Attempt Data) (u : ℕ) [NeZero u] (m) : A.Covered u m 0 A.rate := by
  refine ⟨_, _, exact_estimates _ u m, exact_estimates _ u m, fun κ _ => ?_, fun κ _ => ?_⟩ <;>
  · rw [zero_mul, zero_add]
    refine mean_mono _ fun d _ => mean_mono _ fun y _ => mean_mono _ fun y' _ => mean_le _ fun v _ => ?_
    exact (chance_eq _ _).trans_le ((mean_ind_mono _ fun o _ ⟨z, e, _⟩ => ⟨z, e⟩).trans (chance_eq _ _).ge)

/-- Both pieces are zero, and the response zero is always shown. -/
def fixedPieces : Attempt Unit where
  data := .pure ()
  first _ := .pure 0
  second _ := .pure 0
  rest _ := 0
  outcome _ y y' := .pure (if y = 0 ∧ y' = 0 then some 0 else none)
  fits _ y y' z h := by
    rw [PMF.mem_support_pure_iff] at h
    split_ifs at h with c
    obtain ⟨rfl, rfl⟩ := c
    obtain rfl := Option.some.inj h
    have : modq (0 : Vec 5 ℤ) = 0 := funext fun _ => Int.cast_zero
    rw [this, size_zero, add_zero, add_zero, sub_zero, centred_zero, size_zero]
    norm_num

/-- Control: the masses can be estimated, and the attempt always passes. -/
theorem domination_needed : (∃ big, Estimates fixedPieces.first big 20000 (1 / 2 ^ 7110) ∧
    Estimates fixedPieces.second big 20000 (1 / 2 ^ 7110)) ∧ fixedPieces.rate = 1 :=
  ⟨⟨_, exact_estimates _ _ _, exact_estimates _ _ _⟩, by
    simp [Attempt.rate, Attempt.avg, fixedPieces, chance_eq, ind]⟩

end LowerBounds.Nonce.Pieces.Witness
