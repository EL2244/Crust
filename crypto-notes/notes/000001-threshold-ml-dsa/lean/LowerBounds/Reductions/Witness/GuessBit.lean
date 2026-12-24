import LowerBounds.Reductions.Witness.Guess
/-! # A witness with a hidden bit

The host holds a real token or one with no opening, by a hidden bit, and guesses the bit from the adversary's result. It
answers `ν` offers, has no error of either kind, and meets the premise of `LossFactor` at base 1/2 with the factor `2 Q / ν`. -/
noncomputable section
namespace LowerBounds.Reductions.Guess
open Common Classical Finset Function
open scoped ENNReal
variable {m Q : ℕ}
set_option maxRecDepth 20000

/-- Secrets whose key part is too long for an opening. -/
def far (m : ℕ) : Unknowns m ℤ := ⟨0, 0, (0, fun _ => 1500)⟩
theorem far_closed (o : Fin Q → Offer m) (R : Fin m → Pair) (k : Pair) :
    ¬ Opens 1100 (Table.view (far m, o) 0).key (Table.view (far m, o) 0).tok R k := fun h => by
  let c : Fin (6 * 256) := ⟨5 * 256, by norm_num⟩
  have hc : ¬ c.divNat.val < 5 := by decide
  have e : diagonal.app (modq k.1) c + (k.2 c : Fq) = diagonal.app (modq (0 : Vec 5 ℤ)) c + ((1500 : ℤ) : Fq) := congrFun h.2.2 c
  rw [diagonal_app, diagonal_app, dif_neg hc, dif_neg hc, zero_add, zero_add] at e
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).1 e
  have := size_le_iff_abs.1 h.2.1.2 c
  rw [abs_le] at this
  simp only [q, Nat.cast_ofNat] at ht this
  omega
theorem far_long : ¬ Short 1100 (far m).k := fun h => by
  have := size_le_iff_abs.1 h.2 0
  simp [far] at this

attribute [local irreducible] Common.image diagonal
/-- A real table or one with no opening, by a fair coin. -/
def mixed (m Q : ℕ) : PMF (Table m Q) := (unif Bool).bind fun b => if b then uniformTable m Q else (ideal m Q).map (far m, ·)
theorem mean_mixed (f : Table m Q → ℝ≥0∞) :
    mean (mixed m Q) f = (mean (uniformTable m Q) f + mean (ideal m Q) fun o => f (far m, o)) / 2 := by
  rw [mixed, mean_bind, mean_unif]
  simp [mean_map]

variable [NeZero Q]
/-- The guess is right: the adversary gets a key exactly if the token is real. -/
def bitWins (out : Option Pair × Table m Q) : Prop := (out.1 ≠ none ↔ Short 1100 out.2.1.k)

/-- The host has no error, wins with advantage `ν / 2Q` beside the adversary, and `M` has no advantage. -/
theorem decision_met {ν : ℕ} (hν : ν ≤ Q) (solve : Finset (Offer m × Pair) → Unknowns m ℚ) :
    let B := table (mixed m Q) (truly ((50 + 256 * m) * 4) fun _ i => i < ν)
    B.nearUniform Q = 0 ∧ B.twoNonces Q ((50 + 256 * m) * 4) 1100 = 0 ∧
    chance (B.law (guesser Q ((50 + 256 * m) * 4) 1100 tell)) bitWins = (ν / Q + 1) / 2 ∧
    chance (B.standIn Q ((50 + 256 * m) * 4) 1100 solve ν tell) bitWins = 1 / 2 := by
  intro B
  have ans : ∀ s ∈ (uniformTable m Q).support, B.answered ((50 + 256 * m) * 4) (s.view 0) s = ({i | i.val < ν} : Finset (Fin Q)) :=
    fun s hs => Finset.ext fun i => (mem_truly _ (uniformTable_fits s hs)).trans (by simp)
  have card : ∀ s ∈ (uniformTable m Q).support, #(B.answered ((50 + 256 * m) * 4) (s.view 0) s) = ν := fun s hs => by
    rw [ans s hs, Fin.card_filter_val_lt, min_eq_right hν]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Host.nearUniform, law_opening, PMF.map_comp]
    refine statDist_eq_zero.2 (ext_mean fun g => ?_)
    rw [mean_map, mean_mixed]
    have : mean (uniformTable m Q) (fun s => g s.2) = mean (ideal m Q) g := by rw [← uniformTable_offers, mean_map]
    show (mean (uniformTable m Q) (fun s => g s.2) + mean (ideal m Q) g) / 2 = _
    rw [this, ← two_mul, mul_comm, mul_div_assoc, ENNReal.div_self (by simp) (by simp), mul_one]
  · rw [Host.twoNonces, law_opening, chance_eq, mean_map, mean_mixed,
      (mean_ind_eq_zero _ _).2 fun s hs => not_not.2 (truly_oneNonce _ (uniformTable_fits s hs) 0),
      (mean_ind_eq_zero _ _).2 fun o _ => not_not.2 (show B.OneNonce ((50 + 256 * m) * 4) 1100 (Table.view (far m, o) 0) (far m, o) from
        fun R k h => (far_closed o R k h).elim)]
    simp
  · rw [Host.law_guesser, law_opening, chance_eq, mean_bind, mean_map, mean_mixed]
    congr 2
    · refine (mean_congr _ fun s hs => ?_).trans (mean_const _ _)
      simp only [mean_bind, tell, Host.run_pure, mean_pure, (uniformTable_fits s hs).search]
      rw [mean_unif, Fintype.card_fin, ← card s hs]
      congr 1
      simp [ind, bitWins, B, (uniformTable_fits s hs).2.1]
    · refine (mean_congr _ fun o _ => ?_).trans (mean_const _ _)
      have : search 1100 (Table.view (far m, o) 0).key (Table.view (far m, o) 0).tok = none :=
        dif_neg fun ⟨k, R, h⟩ => far_closed o R k h
      simp only [mean_bind, tell, Host.run_pure, mean_pure, this, ite_self]
      exact (mean_congr _ fun j _ => ind_pos (by simp [bitWins, B, far_long])).trans (mean_const _ _)
  · simp only [Host.standIn, B, law_opening, chance_eq, mean_bind', mean_map, tell, Host.run_pure, mean_pure]
    rw [mean_mixed]
    congr 1
    rw [(mean_congr _ fun s hs => (mean_congr _ fun j _ => ind_neg (by
        rw [if_neg fun h => (card s hs ▸ h.2).false]
        simp [bitWins, (uniformTable_fits s hs).2.1])).trans (mean_const _ 0)).trans (mean_const _ 0), zero_add]
    refine (mean_congr _ fun o _ => ?_).trans (mean_const _ _)
    refine (mean_congr _ fun j _ => ind_pos ?_).trans (mean_const _ _)
    have : B.extract solve ((50 + 256 * m) * 4) 1100 (Table.view (far m, o) 0) (far m, o) = none := if_neg (far_closed o _ _)
    simp only [B] at this
    simp [bitWins, far_long, this]
/-- **Witness.** At base 1/2 the claim forces the factor, and the premise is met at `F = 2 Q / ν`. -/
theorem decision_factor (hm : 1 ≤ m) (hQ : Q ≤ 2 ^ 198) (hν : 5 * m + 10 ≤ Q) {solve : Finset (Offer m × Pair) → Unknowns m ℚ}
    (hs : IsSolver solve) (F : ℝ) (hF : 0 ≤ F) :
    let H := table (uniformTable m Q) (truly ((50 + 256 * m) * 4) fun _ _ => True)
    let B := table (mixed m Q) (truly ((50 + 256 * m) * 4) fun _ i => i < 5 * m + 10)
    ((chance (H.law (guesser Q ((50 + 256 * m) * 4) 1100 tell)) fun out => out.1 = some out.2.1.k).toReal ≤
      F * |(chance (B.law (guesser Q ((50 + 256 * m) * 4) 1100 tell)) bitWins).toReal - 1 / 2| →
      1 ≤ F * ((5 * m + 10) / Q + 1 / 2 ^ 200)) ∧
    1 ≤ (2 * Q / (5 * m + 10) : ℝ) * |(chance (B.law (guesser Q ((50 + 256 * m) * 4) 1100 tell)) bitWins).toReal - 1 / 2| := by
  intro H B
  obtain ⟨h1, h2, h3, h4⟩ := decision_met hν solve
  refine ⟨fun h => ?_, ?_⟩
  · have := lossFactor m Q _ 1100 _ _ Unit _ H (fun _ => B) tell solve _ (fun _ => bitWins) (fun _ => 1 / 2)
      (fun _ => F) 0 0 hs hm hQ le_rfl (fun _ => hF) (ENNReal.ofReal_zero ▸ (honest_met hm hQ hs).1) (by simpa using h)
    rw [Fintype.sum_unique, h1, h2, h4] at this
    simpa using this
  · have hq : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    rw [h3, ENNReal.toReal_div, ENNReal.toReal_add (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp [NeZero.ne Q])) (by simp), ENNReal.toReal_div]
    simp only [ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    rw [abs_of_nonneg (by rw [add_div, add_sub_cancel_right]; positivity)]
    push_cast
    apply le_of_eq
    field_simp
    ring
end LowerBounds.Reductions.Guess
