import RimeCapped.Levers.Proof.Rejection.Signer
import RimeCapped.Proof.Rejection.Levels
/-! # Means over a uniform set and the challenge of a fresh fit value -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Real Common Levers.Row RimeCapped.Reject
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {g : Seed → Out} {x : Pair}
attribute [local irreducible] Ball

/-! ## An even table -/
/-- The chance that a fresh value gives a fit challenge. -/
theorem fit_chance (hg : Even ρ g) : .ofReal ((1 - 1 / 2 ^ 74) * fitShare ρ) ≤ (unif Out).toOuterMeasure {o | ρ.Fits (chal g o)} := by
  rw [← mean_ind]
  exact (ENNReal.ofReal_le_of_le_toReal hg.2).trans ((mean_seed fun s => ind (ρ.Fits (sampleInBall (g s)))).trans (mean_ind ..)).ge
theorem fitShare_pos (F : Fit ρ κ) : 0 < fitShare ρ := lt_of_lt_of_le (by norm_num) F.pick.2.2.2.2
theorem fits_pos (F : Fit ρ κ) : 0 < #(fits ρ) := Nat.pos_of_ne_zero fun z => by simpa [fitShare, z] using fitShare_pos F
theorem exists_fit (F : Fit ρ κ) (hg : Even ρ g) : ∃ o, ρ.Fits (chal g o) := by
  obtain ⟨o, h, -⟩ := event_ne_zero_iff.1 ((ENNReal.ofReal_pos.2 (mul_pos (by norm_num) (fitShare_pos F))).trans_le (fit_chance hg)).ne'
  exact ⟨o, h⟩
theorem mean_fit (F : Fit ρ κ) (hg : Even ρ g) (f : Challenge → ℝ≥0∞) :
    mean (fitLaw ρ (chal g)) (fun o => f (chal g o)) ≤ .ofReal (1 + 1 / 2 ^ 72) * ((∑ c ∈ fits ρ, f c) / #(fits ρ)) := by
  have p := mul_pos (show (0 : ℝ) < 1 - 1 / 2 ^ 74 by norm_num) (fitShare_pos F)
  have n : (0 : ℝ) < #(fits ρ) := Nat.cast_pos.2 (fits_pos F)
  have b : (0 : ℝ) < #Ball := Nat.cast_pos.2 Ball_nonempty.card_pos
  have h := mean_chal hg.1 (fun c => if ρ.Fits c then f c else 0) fun c hc => if_neg fun a => hc (F.passes c a).1
  rw [← mul_mean_given, ← sum_filter] at h
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 p).ne' ENNReal.ofReal_ne_top).1 (((mul_le_mul_left (fit_chance hg) _).trans h).trans ?_)
  rw [← ENNReal.ofReal_natCast #Ball, ← ENNReal.ofReal_natCast #(fits ρ), ← fits, div_eq_mul_inv (∑ c ∈ fits ρ, f c), div_eq_mul_inv (∑ c ∈ fits ρ, f c), ← ENNReal.ofReal_inv_of_pos b,
    ← ENNReal.ofReal_inv_of_pos n, mul_left_comm, mul_left_comm _ (∑ c ∈ fits ρ, f c), mul_left_comm _ (∑ c ∈ fits ρ, f c),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul p.le]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  rw [fitShare, show (1 - 1 / 2 ^ 74) * (#(fits ρ) / #Ball : ℝ) * ((1 + 1 / 2 ^ 72) * (#(fits ρ) : ℝ)⁻¹) =
    (1 - 1 / 2 ^ 74) * (1 + 1 / 2 ^ 72) * (#Ball : ℝ)⁻¹ by field_simp]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-! ## Uniform pairs -/
/-- The mean over a uniform pair of a set and a fit challenge, at the vector c'. -/
def pairMean (F : ρ.Places × Challenge → ℝ≥0∞) : ℝ≥0∞ := (∑ y ∈ univ ×ˢ fits ρ, F (y.1, y.2 - ρ.fixed)) / (Fintype.card ρ.Places * #(fits ρ))
theorem sets_le (hF : Fit ρ κ) (hg : Even ρ g) (F : ρ.Places × Challenge → ℝ≥0∞) :
    (∑ I, mean (fitLaw ρ (chal g)) fun o => F (I, chal g o - ρ.fixed)) / Fintype.card ρ.Places ≤ .ofReal (1 + 1 / 2 ^ 72) * pairMean F := by
  refine (ENNReal.div_le_div_right (sum_le_sum fun I _ => mean_fit hF hg fun c => F (I, c - ρ.fixed)) _).trans_eq ?_
  rw [pairMean, sum_product, ← mul_sum, mul_div_assoc]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)), mul_assoc, mul_comm (_ : ℝ≥0∞)⁻¹]
theorem pairMean_mono {F F' : ρ.Places × Challenge → ℝ≥0∞} (h : ∀ y, F y ≤ F' y) : pairMean F ≤ pairMean F' :=
  ENNReal.div_le_div_right (sum_le_sum fun _ _ => h _) _
theorem pairMean_add (F F' : ρ.Places × Challenge → ℝ≥0∞) : pairMean (fun y => F y + F' y) = pairMean F + pairMean F' := by
  simp only [pairMean, sum_add_distrib, ENNReal.add_div]
theorem pairMean_const (a : ℝ≥0∞) : pairMean (ρ := ρ) (fun _ => a) ≤ a := by
  rw [pairMean, sum_const, card_product, card_univ, nsmul_eq_mul, Nat.cast_mul, mul_comm _ a, mul_div_assoc]
  exact mul_le_of_le_one_right' ENNReal.div_self_le_one
theorem pairMean_sum (s : Finset ℕ) (a : ℕ → ℝ≥0∞) (F : ℕ → ρ.Places × Challenge → ℝ≥0∞) :
    pairMean (fun y => ∑ z ∈ s, a z * F z y) = ∑ z ∈ s, a z * pairMean (F z) := by
  simp only [pairMean, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  rw [sum_comm]; simp only [mul_sum]
theorem pairMean_ind (F : Fit ρ κ) (E : ρ.Places × Challenge → Prop) : pairMean (fun y => ind (E y)) = .ofReal (share ρ E) := by
  have := Row.places_nonempty F.sizes.2.2.1
  rw [share, ENNReal.ofReal_div_of_pos (mul_pos (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 (fits_pos F))),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, pairMean, card_filter]
  simp only [ind, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-! ## The levels -/
theorem level_le (F : Fit ρ κ) {z z' : ℕ} (h : z ≤ z') (h' : z' ≤ ρ.Z) : ρ.level z ≤ ρ.level z' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (ih (Nat.le_of_succ_le h')).trans (F.levels.2 _ h').1
theorem level_mem (F : Fit ρ κ) {z : ℕ} (h : z ≤ ρ.Z) : ρ.level z ∈ Set.Icc 0 (ρ.level ρ.Z) :=
  ⟨F.levels.1.trans (level_le F z.zero_le h), level_le F h le_rfl⟩
/-- ψ does not fall up to ν_Z, and is not negative there. -/
theorem psi_mono (h : Prices) (F : Fit ρ κ) : MonotoneOn (κ.psi ρ.M) (Set.Icc 0 (ρ.level ρ.Z)) ∧ 0 ≤ κ.psi ρ.M 0 := by
  obtain ⟨f, f0⟩ := (h ρ κ F).1 (κ.flagCost ρ.M) (by simp)
  obtain ⟨r, -⟩ := (h ρ κ F).1 (κ.releaseCost ρ.M) (by simp)
  obtain ⟨M, -, R, -⟩ := F.orders
  have M0 : 0 ≤ 1 / ρ.M := by positivity
  have M1 : 0 ≤ 1 - 1 / ρ.M := sub_nonneg.2 ((div_le_one (by linarith)).2 M.le)
  have R0 : 0 ≤ κ.R := by linarith
  refine ⟨fun a ha b hb l => ?_, ?_⟩
  · have := f ha hb l; have := r ha hb l
    unfold Choice.psi; gcongr
  · have a := one_le_exp (mul_nonneg R0 f0)
    have b := one_le_exp (add_nonneg (mul_nonneg R0 f0) (mul_nonneg R0 (le_max_right (κ.releaseCost ρ.M 0 - κ.Γ0) 0)))
    unfold Choice.psi; nlinarith
theorem nu_nonneg (I : ρ.Places) (c : Challenge) (v : Centre) : 0 ≤ nu I c v := sqrt_nonneg _
attribute [local irreducible] chal nu
theorem levels_of (h : Prices) : Levels := by
  intro ρ κ F g x hg key
  have e0 : (0 : ℝ) ≤ 1 + 1 / 2 ^ 72 := by positivity
  obtain ⟨mono, zero⟩ := psi_mono h F
  have step (z : ℕ) (hz : z ∈ range ρ.Z) : 0 ≤ κ.psi ρ.M (ρ.level (z + 1)) - κ.psi ρ.M (ρ.level z) := sub_nonneg.2
    (mono (level_mem F (mem_range.1 hz).le) (level_mem F (mem_range.1 hz)) (F.levels.2 z (mem_range.1 hz)).1)
  have first : 0 ≤ κ.psi ρ.M (ρ.level 0) := zero.trans (mono ⟨le_rfl, (level_mem F le_rfl).1⟩ (level_mem F ρ.Z.zero_le) F.levels.1)
  have rate (z : ℕ) (hz : z ∈ range ρ.Z) : 0 ≤ κ.p z := (F.levels.2 z (mem_range.1 hz)).2.1.le
  refine ⟨?_, ?_, add_nonneg first (sum_nonneg fun z hz => mul_nonneg (rate z hz) (step z hz))⟩
  · refine (sets_le F hg fun y => ind (ρ.Over x (ρ.level ρ.Z) y)).trans ?_
    rw [pairMean_ind F, ENNReal.ofReal_mul e0]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal key.2) _
  · let G (y : ρ.Places × Challenge) : ℝ≥0∞ := ind (ρ.admits y.1 y.2) * (.ofReal (κ.psi ρ.M (ρ.level 0)) + ∑ z ∈ range ρ.Z,
      .ofReal (κ.psi ρ.M (ρ.level (z + 1)) - κ.psi ρ.M (ρ.level z)) * ind (ρ.Over x (ρ.level z) y))
    have below (I : ρ.Places) : psiMean κ g x I ≤ mean (fitLaw ρ (chal g)) fun o => G (I, chal g o - ρ.fixed) := mean_mono _ fun o _ => by
      dsimp only [G]
      split_ifs with c
      · rw [ind_pos c.1, one_mul]
        refine (ENNReal.ofReal_le_ofReal (le_levels mono (nu_nonneg ..) ρ.Z (fun z => level_mem F) (fun z hz => (F.levels.2 z hz).1) c.2)).trans
          (ENNReal.ofReal_add_le.trans (add_le_add_right ?_ _))
        rw [ENNReal.ofReal_sum_of_nonneg fun z hz => by split_ifs; exacts [step z hz, le_rfl]]
        refine sum_le_sum fun z _ => ?_
        split_ifs with d
        · rw [ind_pos (show ρ.Over x (ρ.level z) (I, chal g o - ρ.fixed) from And.intro c.1 d), mul_one]
        · simp
      · exact zero_le
    refine (ENNReal.div_le_div_right (sum_le_sum fun I _ => below I) _).trans
      ((sets_le F hg G).trans ?_)
    rw [ENNReal.ofReal_mul e0]
    refine mul_le_mul_right ((pairMean_mono fun y => mul_le_of_le_one_left' (ind_le_one _)).trans ?_) _
    rw [pairMean_add, pairMean_sum, bracket, ENNReal.ofReal_add first (sum_nonneg fun z hz => mul_nonneg (rate z hz) (step z hz)),
      ENNReal.ofReal_sum_of_nonneg fun z hz => mul_nonneg (rate z hz) (step z hz)]
    refine add_le_add (pairMean_const _) (sum_le_sum fun z hz => ?_)
    rw [pairMean_ind F, ENNReal.ofReal_mul (rate z hz), mul_comm]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (key.1 z (mem_range.1 hz))) _
end RimeCapped.Levers.Reject
