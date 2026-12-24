import RimeCapped.Witness.Any.ControlClaims
import RimeCapped.Witness.Any.SmallRests
import RimeCapped.Witness.Any.SmallStock
import RimeCapped.Witness.Toy
import RimeCapped.Proof.Counts.Holds
/-! # The small sharings meet the premises -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset MeasureTheory ProbabilityTheory Real Common Row
open RimeCapped.Wit (small smallChoice small_nu small_holds small_dA small_rate grid_le peak_ball)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball
variable {m : ℕ} {C : One}

theorem grid_admissible {c : Challenge} (hc : Peak 2401 c) (I : Places m) : Admissible (ρ := (grid m C).ρ) I c := by
  have (n : ℕ) (a : ℝ) : IsProbabilityMeasure (normal n a) := by unfold normal; infer_instance
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (exp_le_exp.2 (show _ ≤ (1400 : ℝ) from ?_))).trans_eq (by simp; rfl)
  have := small_nu hc I x
  change 2 * 10 ^ 4 * nu (ρ := small m) I c x ^ 2 - (0.021 * energy x.1 + 0.18 * energy x.2 - 1400) ≤ _
  linarith
theorem grid_row (h1 : 1 ≤ m) (h2 : m ≤ 256) : RimeCapped.Fit (grid m C).ρ smallChoice := by
  have h := RimeCapped.Wit.smallFits m h1 h2
  refine ⟨h.sizes, h.variances, h.coarse, h.fine, h.shares, by norm_num [grid, small], h.smoothing, h.orders,
    ⟨h.levels.1, fun z hz => absurd hz (Nat.not_lt_zero z)⟩, h.passes, fun I c hc => ⟨hc, grid_admissible (peak_ball hc) I⟩,
    fun x s k => ⟨?_, fun z hz => absurd hz (Nat.not_lt_zero z)⟩⟩
  have k : 0.105 * energy (real x).1 + 0.9 * energy (real x).2 ≤ 7000 := k
  change 0.021 * energy (real x).1 + 0.18 * energy (real x).2 - 1400 ≤ 0
  linarith
theorem stock_row (h1 : 1 ≤ m) (h2 : m ≤ 256) : RimeCapped.Fit (stock m C).ρ smallChoice := by
  have h := RimeCapped.Wit.smallFits m h1 h2
  obtain ⟨-, o2, o3, o4, o5, o6, -⟩ := h.orders
  refine ⟨h.sizes, h.variances, h.coarse, h.fine, by norm_num [stock, small], by norm_num [stock, small, div_pow], h.smoothing,
    ⟨by norm_num [stock], o2, o3, o4, o5, o6, stock_clip⟩, ⟨zero_le_one, fun z hz => absurd hz (Nat.not_lt_zero z)⟩, h.passes,
    fun I c hc => ⟨hc, stock_admissible (peak_ball hc) I⟩, fun x s _ => ⟨?_, fun z hz => absurd hz (Nat.not_lt_zero z)⟩⟩
  change 0 * energy (real x).1 + 0 * energy (real x).2 - 0 ≤ (0 : ℝ)
  simp
/-- One constant bounds the coarse normaliser for each number of nonces. -/
theorem small_joint {h : ℕ} (hh : 1 ≤ h) : ∀ x ∈ [((0 : ℝ), (1.001 / 16368 : ℝ)), ((small m).η, 1.001 / 16368)],
    (∀ a, normaliser (small m).dA (h * (small m).VA - x.1 * (small m).VB) a ≤ x.2) ∧ 0.06 ≤ (16 * (small m).L / (q * x.2)) ^ 1536 := by
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have one {e : ℝ} (he : e ≤ 1 / 4) (a : ℝ) : normaliser (small m).dA (h * (small m).VA - e * (small m).VB) a ≤ 1.001 / 16368 := by
    rw [small_dA]
    refine (grid_le (by norm_num) ?_ a).trans (by norm_num)
    change _ ≤ h * 16368 ^ 2 - e * 8184 ^ 2
    push_cast; linarith
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨one (by norm_num), small_rate⟩, one le_rfl, small_rate⟩
theorem grid_fits (h1 : 1 ≤ m) (h2 : m ≤ 256) (C : One) : Fit (grid m C) smallChoice 2 where
  row := ⟨grid_row h1 h2, nofun, le_rfl, show 3 ≤ 2 ^ 16 by norm_num⟩
  sizes := by norm_num [grid, small]
  widths := ⟨by norm_num [grid], by norm_num [grid], by norm_num [grid], by norm_num [grid, small, holders],
    fun i S hi => by rw [grid_rest i S hi]; norm_num [grid, small]⟩
  pieces := by norm_num [grid, small, holders]
  joint h hh := small_joint (m := m) (mem_Icc.1 hh).1
  levels := ⟨show (3 - 2 + 1) * Nat.choose (3 - 1) (2 - 1) ≤ 2 ^ 2 by decide, fun z hz => absurd hz (Nat.not_lt_zero z)⟩
  check x s k := ⟨sub_nonpos.2 k, fun z hz => absurd hz (Nat.not_lt_zero z)⟩
theorem stock_fits (h1 : 1 ≤ m) (h2 : m ≤ 256) (C : One) : Fit (stock m C) smallChoice 2 where
  row := ⟨stock_row h1 h2, nofun, le_rfl, show 3 ≤ 2 ^ 16 by norm_num⟩
  sizes := by norm_num [stock, small]
  widths := ⟨by norm_num [stock], by norm_num [stock], by norm_num [stock], by norm_num [stock],
    fun i S hi => by rw [stock_rest i S hi]; norm_num [stock, div_pow]⟩
  pieces := by norm_num [stock, div_pow]
  joint h hh := small_joint (m := m) (mem_Icc.1 hh).1
  levels := ⟨show (3 - 2 + 1) * Nat.choose (3 - 1) (2 - 1) ≤ 2 ^ 2 by decide, fun z hz => absurd hz (Nat.not_lt_zero z)⟩
  check x s _ := ⟨by norm_num [Row.excess, stock], fun z hz => absurd hz (Nat.not_lt_zero z)⟩
theorem smallFits : SmallFits := fun _ h1 h2 C => ⟨grid_fits h1 h2 C, stock_fits h1 h2 C⟩
theorem long_fits (h1 : 1 ≤ m) (h2 : m ≤ 256) (C : One) : Fit (long m C) smallChoice 2 := by
  have F := grid_fits h1 h2 C
  have h := F.row.1
  exact ⟨⟨⟨⟨le_rfl, one_le_two, h.sizes.2.2⟩, h.variances, h.coarse, h.fine, h.shares, h.pieces, h.smoothing, h.orders, h.levels, h.passes,
    h.admits, h.check⟩, F.row.2⟩, F.sizes, F.widths, F.pieces, F.joint, F.levels, F.check⟩

/-! ## The books -/
theorem grid_ledgered : (grid m C).ρ.Ledgered := by norm_num [Ledgered, grid, small]
theorem stock_ledgered : (stock m C).ρ.Ledgered := by norm_num [Ledgered, stock, small]
theorem long_ledgered : (long m C).ρ.Ledgered := grid_ledgered (m := m) (C := C)
theorem grid_holds : (Books.empty : Books (grid m C).ρ).Holds 2 := small_holds (m := m) (by norm_num)
theorem long_holds : (Books.empty : Books (long m C).ρ).Holds 2 := small_holds (m := m) (by norm_num)
theorem stock_holds : (Books.empty : Books (stock m C).ρ).Holds 2 := by
  refine ⟨fun v => ?_, fun v => ?_⟩ <;>
  · refine (zero_add _).trans_le (mul_le_mul_of_nonneg_right ?_ (energy_nonneg v))
    norm_num [Books.empty, Books.reserve1, Books.reserve2, stock, small]
/-- Twice the budget less two reserves is at least 1.99 times the budget, and 2^19 charges of weight 49 pass the first budget. -/
theorem long_reserves : 1.99 * (long m C).ρ.pool1 ≤ 2 * ((long m C).ρ.pool1 - Books.reserve1 (long m C).ρ) ∧
    1.99 * (long m C).ρ.pool2 ≤ 2 * ((long m C).ρ.pool2 - Books.reserve2 (long m C).ρ) ∧
    (long m C).ρ.pool1 * (long m C).ρ.V1 < (2 ^ 19 : ℕ) * (long m C).ρ.υ1 ^ 2 * 49 := by
  norm_num [Books.reserve1, Books.reserve2, long, grid, small]
end RimeCapped.Any.Wit
