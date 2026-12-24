import RimeEarned.Witness.Claims
import RimeCapped.Witness.Any.Small
import RimeCapped.Witness.Any.Zero
import RimeCapped.Proof.Check.Binomial
import RimeCapped.Proof.Early.Known
import RimeCapped.Witness.RowsAdmitFlat
/-! # Small rows with no check -/
noncomputable section
namespace RimeEarned.Wit
open Classical Finset Function Real Common RimeCapped Row
open RimeCapped.Wit (smallChoice)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

theorem two_pow_le (n : ℕ) : (2 : ℝ) ^ n ≤ exp n := by
  rw [← mul_one (n : ℝ), exp_nat_mul]; exact pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1 : ℝ)]) n
/-- With the levels z/40, the first rate is cut and the last is not. -/
theorem cut_stepped {ρ : Row} {b : ℕ} (hχ : ρ.χ = 1000) (h0 : 0 ≤ ρ.Ω0) (h1 : ρ.Ω0 + b + 1 ≤ 950) :
    0 < cut (stepped ρ) b ∧ cut (stepped ρ) b < 40 := by
  have e (z : ℕ) : meanRate (stepped ρ) ((stepped ρ).level z) = 2 * exp (ρ.Ω0 - 1000 * ((z : ℝ) / 40) ^ 2) := by rw [← hχ]; rfl
  refine ⟨card_pos.2 ⟨0, mem_filter.2 ⟨show 0 ∈ range 40 by decide, ?_⟩⟩, (card_lt_card ⟨filter_subset _ _, fun h => ?_⟩).trans_eq (card_range 40)⟩
  · rw [e]
    have := one_le_exp (show 0 ≤ ρ.Ω0 - 1000 * (((0 : ℕ) : ℝ) / 40) ^ 2 by simpa using h0)
    have : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
    nlinarith
  · have := (mem_filter.1 (h (show 39 ∈ range 40 by decide))).2
    rw [e, ← mul_assoc, ← pow_succ] at this
    refine absurd this (not_lt.2 ((mul_le_mul_of_nonneg_right (two_pow_le _) (exp_pos _).le).trans ?_))
    rw [← exp_add, exp_le_one_iff]; push_cast; linarith
theorem levels_stepped (ρ : Row) : 0 ≤ (stepped ρ).level 0 ∧ ∀ z < (stepped ρ).Z, (stepped ρ).level z ≤ (stepped ρ).level (z + 1) :=
  ⟨by simp [stepped], fun z _ => show (z : ℝ) / 40 ≤ ((z + 1 : ℕ) : ℝ) / 40 by push_cast; linarith⟩
/-- The base refuses a level with a mean rate over 1 if there is no sample. -/
theorem not_fit {ρ : Row} (h0 : 0 ≤ ρ.Ω0) (nc : ρ.nc = 0) (κ : Choice) : ¬ Fit (stepped ρ) κ := fun F => by
  obtain ⟨-, p0, p1, h⟩ := F.levels.2 0 (show 0 < 40 by decide)
  have e : meanRate (stepped ρ) ((stepped ρ).level 0) = 2 * exp ρ.Ω0 := by simp [meanRate, stepped]
  rw [show (stepped ρ).nc = 0 from nc, Check.binomial_zero_left, one_mul, e,
    min_eq_left ((one_le_div p0).2 (by linarith [one_le_exp h0]))] at h
  norm_num at h
/-- The row with the top level alone meets what the row with the level 1 meets. -/
theorem fit_top {ρ : Row} {κ : Choice} (F : Fit ρ κ) (Z : ρ.Z = 0) (l : ρ.level 0 = 1) (p : ℕ → ℝ) :
    Fit (above (stepped ρ) 40) { κ with p := p } := by
  have e : (above (stepped ρ) 40).level (above (stepped ρ) 40).Z = ρ.level ρ.Z := by rw [Z, l]; norm_num [stepped]
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := F.orders
  exact ⟨⟨show 1 ≤ 9 by decide, le_rfl, F.sizes.2.2⟩, F.variances, F.coarse, F.fine, F.shares, F.pieces, F.smoothing, ⟨o1, o2, o3, o4, o5, o6, e ▸ o7⟩,
    ⟨by simp [stepped], fun z hz => absurd hz (Nat.not_lt_zero z)⟩, F.passes, F.admits,
    fun x s h => ⟨(F.check x s h).1, fun z hz => absurd hz (Nat.not_lt_zero z)⟩⟩
theorem unchecked {ρ : Row} {κ : Choice} (F : Fit ρ κ) (h : ρ.nc = 0 ∧ ρ.ϑ1 = 0 ∧ ρ.ϑ2 = 0 ∧ ρ.B = 0) : Unchecked (stepped ρ) :=
  ⟨h, ⟨F.variances.1, F.variances.2.1.trans F.variances.2.2, F.variances.2.1, F.pieces.1, F.pieces.2.1, F.pieces.2.2.1⟩, levels_stepped ρ,
    fun I c h => (F.admits I c h).2⟩
theorem earned_stepped {ρ : Row} (h : ρ.υ1 = 0 ∧ ρ.υ2 = 0) : Earned (stepped ρ) (price 19) 0 :=
  ⟨h.1, h.2, rfl, by decide, .inl ⟨by decide, by simp [price, stepped]⟩⟩

theorem fails_lt {G : Sharing} {D : Any.Draws G} (k : Any.Key.of 0 0 ∈ D.key.support) (c : ∃ s, s ∈ D.checks.support) (z : ∀ s, G.check 0 s) :
    AnySet.fails D < 1 := by
  obtain ⟨s, c⟩ := c
  have p : (Any.Key.of 0 0 : Any.Key G).Passes s := fun i _ S _ => (Any.Wit.rest_zero i S).symm ▸ z _
  have pos := Any.Wit.mean_pos (g := fun k => mean D.checks fun s => ind (k.Passes s)) k
    (Any.Wit.mean_pos c (by rw [ind_pos p]; exact zero_lt_one))
  have sum : (mean D.key fun k => mean D.checks fun s => ind (k.Passes s)) + (mean D.key fun k => mean D.checks fun s => ind ¬ k.Passes s) = 1 := by
    rw [← mean_add]; simp only [mean_ind_add_not, mean_const]
  rw [AnySet.fails, ← ENNReal.toReal_one]
  refine ENNReal.toReal_strict_mono ENNReal.one_ne_top (lt_of_lt_of_eq ?_ ((add_comm _ _).trans sum))
  exact ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_ind_le_one _ _)) pos.ne'

theorem bareFits : BareFits := fun m h1 h2 => by
  have s (v : ℝ) (hv : 0 ≤ v) : √v ^ 2 = v := sq_sqrt hv
  refine ⟨?_, fun C => ?_⟩
  · intro ρ κ
    have F := RimeCapped.Wit.stock_fit h1 h2
    obtain ⟨D, near, pos⟩ := RimeCapped.Wit.samplers (above ρ (cut ρ 130)) κ le_rfl (by norm_num [κ, rated, smallChoice]) le_rfl
      (by norm_num [κ, rated, smallChoice])
    exact ⟨unchecked F ⟨rfl, rfl, rfl, rfl⟩, ⟨s _ (by norm_num), s _ (by norm_num)⟩, fit_top F rfl rfl _, earned_stepped ⟨rfl, rfl⟩,
      cut_stepped rfl (by norm_num [RimeCapped.Wit.stock]) (by norm_num [RimeCapped.Wit.stock]),
      ⟨D, near, pos 0 ((PMF.mem_support_map_iff _ _ _).2 ⟨0, Any.Wit.zero_key, smul_zero _⟩) Fin.elim0 (fun i => i.elim0) trivial⟩,
      RimeCapped.Wit.flat_ball, not_fit (by norm_num [RimeCapped.Wit.stock]) rfl⟩
  · intro G κ
    have F := Any.Wit.stock_fits h1 h2 C
    obtain ⟨D, near, -, -, key, checks, -⟩ := Any.Wit.samplers_strong (AnySet.above G (cut G.ρ (130 + 2))) κ le_rfl
      (by norm_num [κ, rated, smallChoice]) le_rfl (by norm_num [κ, rated, smallChoice]) ∅
    obtain ⟨w1, w2, w3, w4, w5⟩ := F.widths
    refine ⟨unchecked F.row.1 ⟨rfl, rfl, rfl, rfl⟩, ⟨⟨F.sizes.1, F.sizes.2.1.le, F.levels.1⟩, ⟨w1, w2, w3, fun k hk => (F.sizes.2.2 k hk).2.2⟩,
      fun i S hi => ⟨(w5 i S hi).1.ge, (w5 i S hi).2.ge⟩, fun _ => ⟨s _ (by norm_num), s _ (by norm_num), rfl, rfl⟩⟩,
      ⟨⟨fit_top F.row.1 rfl rfl _, F.row.2⟩, F.sizes, F.widths, F.pieces, F.joint, ⟨F.levels.1, fun z hz => absurd hz (Nat.not_lt_zero z)⟩,
        fun x t _ => ⟨(F.check x t trivial).1, fun z hz => absurd hz (Nat.not_lt_zero z)⟩⟩, fun _ _ => Iff.rfl, earned_stepped ⟨rfl, rfl⟩,
      cut_stepped rfl (by norm_num [Any.Wit.stock]) (by norm_num [Any.Wit.stock]), ⟨D, near, fails_lt ?_ ?_ ?_⟩,
      RimeCapped.Wit.flat_ball, fun κ' ℓ f => not_fit (by norm_num [Any.Wit.stock]) rfl κ' f.row.1⟩
    · exact key 0 0 (fun _ => (PMF.mem_support_map_iff _ _ _).2 ⟨0, Any.Wit.zero_key, smul_zero _⟩) fun X => nomatch X.2
    · exact ⟨_, checks (fun _ => Fin.elim0) fun _ n => n.elim0⟩
    · exact fun _ => ⟨fun _ => abs_zero.trans_le (show (0 : ℝ) ≤ 20 * √(25 / 3) by positivity),
        fun _ => abs_zero.trans_le (show (0 : ℝ) ≤ 20 * √(25 / 3) by positivity)⟩
end RimeEarned.Wit
