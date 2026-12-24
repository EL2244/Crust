import SeedEngine.Proof.Ties
import SeedEngine.Witness.Link

/-! # The two coins of the link: honest dealers, the figure, and a control -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Common Proof
open scoped ENNReal

variable {K D L B T : Type} [Field K] [CharP K 2] [Fintype D] [Fintype L] [Fintype B] [Fintype T] {r n : ℕ} [NeZero n] {w : K}

/-- For all bits and weights, some notes and quotients leave no slack. Then all leaves multiply to their claims, and a tested
residue is the weighted sum of the gaps plus the errors of the numbers `N_t`. -/
theorem ties_fit (hw : orderOf w = n) (wt : D → L → B → ℕ) (a : D → L → T → ZMod 8380417) (side : T → ZMod 8380417)
    (ν : D → Fin r → ZMod 8380417) (bits : D → L × B → Bool) (bitsN : D → Fin r × Fin 23 → Bool)
    (hL : Fintype.card L ≤ 2 ^ 20) (hwt : ∀ p l, ∑ i, wt p l i < 2 ^ 23) (lam : Fin r → T → ZMod 8380417) :
    ∃ (note : D → Fin r → ZMod 8380417) (bitsK : D → Fin r × Fin 43 → Bool),
      (∀ t, ∑ p, (ν p t + note p t) - ∑ ι, lam t ι * side ι =
        ∑ ι, lam t ι * (∑ p, ∑ l, a p l ι * number (wt p l) (fun i => bits p (l, i)) - side ι) +
          ∑ p, (ν p t - number gammaWeight fun i => bitsN p (t, i))) ∧
      ∀ (χ : Fin r → ZMod n) p, Multiplies 8380417 (wt p) (fun t l => hat (lam t) (a p l)) (fun t => (note p t).val) w χ
        (Sum.elim (bits p) (Sum.elim (bitsN p) (bitsK p))) := by
  choose k lt hk using fun p t => exists_quotient (fun l => hat (lam t) (a p l)) (fun l => number (wt p l) fun i => bits p (l, i))
    (N := number gammaWeight fun i => bitsN p (t, i)) _ hL (fun l => hat_lt _ _) (fun l => number_lt _ _ (hwt p l))
    (gamma.2.2.1 _) rfl
  choose γ hγ using fun p t => exists_number_bits (lt p t)
  refine ⟨fun p t => (∑ l, hat (lam t) (a p l) * number (wt p l) fun i => bits p (l, i) : ℕ) -
    number gammaWeight fun i => bitsN p (t, i), fun p u => γ p u.1 u.2, fun t => ?_, fun χ p => ((exponents L B (Fin r) n 8380417 _ _ _ χ _).2 K w hw).2 ?_⟩
  · rw [tieError 8380417 D L T (fun p l => number (wt p l) fun i => bits p (l, i)) a side (lam t) (fun p => ν p t) _
      (fun p => number gammaWeight fun i => bitsN p (t, i)) fun p => k p t]
    simp only [hk, Int.cast_zero, sum_const_zero, sub_zero]
  · refine sum_eq_zero fun t _ => ?_
    simp only [bitSlack, Sum.elim_inl, Sum.elim_inr, hγ, hk, Int.cast_zero, mul_zero]

/-- **Honest dealers pass.** On true ties there are bits of `N_t` such that, for all weights, some notes and bits of quotients make
all tested residues zero and all leaves multiply to their claims, for all exponents. -/
theorem ties_pass (hw : orderOf w = n) (wt : D → L → B → ℕ) (a : D → L → T → ZMod 8380417) (side : T → ZMod 8380417)
    (ν : D → Fin r → ZMod 8380417) (bits : D → L × B → Bool) (hL : Fintype.card L ≤ 2 ^ 20) (hwt : ∀ p l, ∑ i, wt p l i < 2 ^ 23)
    (ties : ∀ ι, ∑ p, ∑ l, a p l ι * number (wt p l) (fun i => bits p (l, i)) = side ι) :
    ∃ bitsN : D → Fin r × Fin 23 → Bool, ∀ lam : Fin r → T → ZMod 8380417,
      ∃ (note : D → Fin r → ZMod 8380417) (bitsK : D → Fin r × Fin 43 → Bool), ∀ χ : Fin r → ZMod n,
        (∀ t, ∑ p, (ν p t + note p t) - ∑ ι, lam t ι * side ι = 0) ∧
        ∀ p, Multiplies 8380417 (wt p) (fun t l => hat (lam t) (a p l)) (fun t => (note p t).val) w χ
          (Sum.elim (bits p) (Sum.elim (bitsN p) (bitsK p))) := by
  choose β hβ using fun p t => gamma.2.2.2 _ (ZMod.val_lt (ν p t))
  have hN (p t) : number gammaWeight (β p t) = (ν p t).val := hβ p t
  refine ⟨fun p u => β p u.1 u.2, fun lam => ?_⟩
  obtain ⟨note, bitsK, h, h'⟩ := ties_fit hw wt a side ν bits (fun p u => β p u.1 u.2) hL hwt lam
  refine ⟨note, bitsK, fun χ => ⟨fun t => ?_, h' χ⟩⟩
  simp only [h, ties, hN, sub_self, mul_zero, sum_const_zero, ZMod.natCast_zmod_val, add_zero]

/-- **Control: the bits of `N_t` after the first coin.** One dealer that may choose these bits after the weights passes both coins
always, whether the ties are true or false. -/
theorem ties_late (hw : orderOf w = n) (wt : Unit → L → B → ℕ) (a : Unit → L → T → ZMod 8380417) (side : T → ZMod 8380417)
    (ν : Unit → Fin r → ZMod 8380417) (bits : Unit → L × B → Bool) (hL : Fintype.card L ≤ 2 ^ 20)
    (hwt : ∀ p l, ∑ i, wt p l i < 2 ^ 23) (lam : Fin r → T → ZMod 8380417) :
    ∃ (bitsN : Unit → Fin r × Fin 23 → Bool) (note : Unit → Fin r → ZMod 8380417) (bitsK : Unit → Fin r × Fin 43 → Bool),
      ∀ χ : Fin r → ZMod n, (∀ t, ∑ p, (ν p t + note p t) - ∑ ι, lam t ι * side ι = 0) ∧
        ∀ p, Multiplies 8380417 (wt p) (fun t l => hat (lam t) (a p l)) (fun t => (note p t).val) w χ
          (Sum.elim (bits p) (Sum.elim (bitsN p) (bitsK p))) := by
  let c (t : Fin r) : ZMod 8380417 :=
    ν () t + ∑ ι, lam t ι * (∑ p, ∑ l, a p l ι * number (wt p l) (fun i => bits p (l, i)) - side ι)
  choose β hβ using fun t => gamma.2.2.2 _ (ZMod.val_lt (c t))
  have hN (t) : number gammaWeight (β t) = (c t).val := hβ t
  obtain ⟨note, bitsK, h, h'⟩ := ties_fit hw wt a side ν bits (fun _ u => β u.1 u.2) hL hwt lam
  refine ⟨_, note, bitsK, fun χ => ⟨fun t => ?_, h' χ⟩⟩
  rw [h, Fintype.sum_unique (fun p => ν p t - _), hN, ZMod.natCast_zmod_val]
  simp only [c]
  ring

/-- **The figure.** The field of `2²⁵⁶` elements has an element of order `n = 2²⁵⁶ - 1`, and with nine sums the bound on both coins
is at most `2⁻¹⁹⁰`. -/
theorem ties_figure : (∃ w : GaloisField 2 256, orderOf w = 2 ^ 256 - 1) ∧
    1 / (8380417 : ℝ≥0∞) ^ 9 + (8380417 + 1) * 2 ^ 43 / ((2 ^ 256 - 1 : ℕ) : ℝ≥0∞) ≤ 1 / 2 ^ 190 :=
  ⟨linkGenerator, le_of_eq_of_le (by norm_num) link_figure⟩

end SeedEngine.Witness
