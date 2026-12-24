import LowerBounds.Cheaters.Statement.Search
/-! # Proof of the bounds on searching with no evidence -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common Finset
open scoped ENNReal

theorem card_signerSet (N T : ℕ) : Fintype.card (SignerSet N T) = N.choose T := by
  rw [Fintype.card_subtype, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, card_powersetCard, card_univ,
    Fintype.card_fin]

theorem card_clean (N T : ℕ) (J : Finset (Fin N)) :
    (univ.filter fun S : SignerSet N T => Disjoint S.1 J).card = (N - J.card).choose T := by
  have : (univ.filter fun S : SignerSet N T => Disjoint S.1 J).card = (powersetCard T (univ \ J)).card := by
    refine Finset.card_bij (fun S _ => S.1) (fun S hS => ?_) (fun a _ b _ h => Subtype.ext h) (fun S hS => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hS
      rw [mem_powersetCard]; exact ⟨fun x hx => by simp; exact disjoint_left.1 hS hx, S.2⟩
    · rw [mem_powersetCard] at hS
      refine ⟨⟨S, hS.2⟩, by
        simp only [mem_filter, mem_univ, true_and]; exact disjoint_left.2 fun x hx hJ => by simpa [hJ] using hS.1 hx,
        rfl⟩
  rw [this, card_powersetCard, card_sdiff_of_subset (subset_univ J), card_univ, Fintype.card_fin]

theorem uniformRule_apply (N T : ℕ) (hT : T ≤ N) (h : List (Finset (Fin N))) (S : SignerSet N T) :
    uniformRule N T hT h S = (N.choose T : ℝ≥0∞)⁻¹ := by
  have := signerSet_nonempty hT
  rw [uniformRule, PMF.uniformOfFintype_apply, card_signerSet]

/-- Under uniform draws the search survives `n` sessions with the chance of `n` failures in a row. -/
theorem survives_uniform (N T : ℕ) (hT : T ≤ N) (J : Finset (Fin N)) (n : ℕ) (h : List (Finset (Fin N))) :
    survives (uniformRule N T hT) J n h true =
      (((univ.filter fun S : SignerSet N T => ¬ Disjoint S.1 J).card : ℝ≥0∞) / (N.choose T : ℝ≥0∞)) ^ n := by
  induction n generalizing h with
  | zero => simp [survives]
  | succ n ih =>
    simp only [survives, PMF.bind_apply, uniformRule_apply, tsum_fintype]
    have : ∀ S : SignerSet N T, (N.choose T : ℝ≥0∞)⁻¹ *
        (if Disjoint S.1 J then PMF.pure false else survives (uniformRule N T hT) J n (S.1 :: h)) true =
        if ¬ Disjoint S.1 J then (N.choose T : ℝ≥0∞)⁻¹ * (((univ.filter fun S : SignerSet N T => ¬ Disjoint S.1 J).card
          : ℝ≥0∞) / (N.choose T : ℝ≥0∞)) ^ n else 0 := by
      intro S; by_cases hd : Disjoint S.1 J
      · simp [hd]
      · simp only [hd, if_false, not_false_eq_true, if_true]
        rw [ih]
    rw [Finset.sum_congr rfl fun S _ => this S, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, pow_succ,
      ENNReal.div_eq_inv_mul]
    ring

theorem uniformDraws_holds : UniformDraws := by
  intro N T hT J hJ
  unfold meanSessions
  simp only [survives_uniform]
  rw [ENNReal.tsum_geometric]
  have hM : (N.choose T : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hT).ne'
  have hC : ((N - J.card).choose T : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hsplit : ((univ.filter fun S : SignerSet N T => ¬ Disjoint S.1 J).card : ℝ≥0∞) +
      ((N - J.card).choose T : ℝ≥0∞) = (N.choose T : ℝ≥0∞) := by
    rw [← card_clean, ← card_signerSet]; norm_cast
    rw [add_comm, Finset.card_filter_add_card_filter_not, card_univ]
  have h1 : 1 - ((univ.filter fun S : SignerSet N T => ¬ Disjoint S.1 J).card : ℝ≥0∞) / (N.choose T : ℝ≥0∞) =
      ((N - J.card).choose T : ℝ≥0∞) / (N.choose T : ℝ≥0∞) := by
    refine ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top (by simp) hM) ?_
    rw [ENNReal.div_add_div_same, add_comm, hsplit, ENNReal.div_self hM (by simp)]
  rw [h1, ENNReal.inv_div (Or.inl (by simp)) (Or.inl hM)]

end LowerBounds.Cheaters
