import Graupel.Masked.Judge.Proof.Table
/-! # Rows 4 and 5 of `ClaimTable` -/
namespace Graupel.Masked.Judge
open Set Real

theorem sigma_pos : 0 < sigma := by norm_num [sigma]

theorem thin_pos (T V : ℕ) : 0 < thin T V := by
  have : (0 : ℝ) < nH T V := by exact_mod_cast Nat.succ_pos _
  have := sigma_pos
  unfold thin; positivity

theorem honest_sq (T V : ℕ) : honest T V ^ 2 = sigmaX ^ 2 + (V - fS T V : ℕ) * thin T V :=
  sq_sqrt (by have := thin_pos T V; positivity)

theorem le_honest (T V : ℕ) : 86354.6 ≤ honest T V :=
  le_sqrt_of_sq_le (le_add_of_nonneg_right (by have := thin_pos T V; positivity))

theorem bound_edge (T V : ℕ) :
    bound T V edge = 5 * √(2 * thin T V) + thin T V / (sigmaX ^ 2 + (V - fS T V : ℕ) * thin T V) * edge := by
  rw [bound, honest_sq, edge_eq, abs_of_pos (by norm_num), min_eq_left (by linarith [le_honest T V])]

/-- The test for row 4. -/
def cuts (f nh : ℕ) : Bool := (524092 * 524092 * nh : ℚ) ≤ 121 * 7887.62 ^ 2 * (f * f)

theorem cuts_iff {f nh : ℕ} (hf : 1 ≤ f) (hn : 1 ≤ nh) : cuts f nh = true ↔ CutFits f nh := by
  have f0 : (0 : ℝ) < f := by exact_mod_cast hf
  have n0 : (0 : ℝ) < nh := by exact_mod_cast hn
  have s := sigma_pos
  rw [cuts, decide_eq_true_eq, ← Rat.cast_le (K := ℝ), CutFits, edge_eq, ← mul_div_assoc, div_le_div_iff₀ f0 (by positivity),
    ← sq_le_sq₀ (a := 524092 * √nh) (by positivity) (by positivity), mul_pow, sq_sqrt n0.le, sigma]
  push_cast
  constructor <;> intro h <;> nlinarith

theorem cut_entry {col : ℕ → ℕ} {F : ℕ} (h1 : 1 ≤ F) (hc : ∀ f, 1 ≤ col f)
    (h : (cuts F (col F) && (List.range F).all fun f => f == 0 || !cuts f (col f)) = true) : Least (fun f => CutFits f (col f)) F := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  refine least_of h1 ((cuts_iff h1 (hc F)).1 h.1) fun f f1 fF c => ?_
  have := (h.2 f fF).resolve_left (by omega)
  rw [(cuts_iff f1 (hc f)).2 c] at this
  cases this

/-- A share of the spike less the lean, for `k` honest draws. -/
def rest (f nh k : ℕ) : ℚ :=
  524092 / f - 2.01 * 7887.62 ^ 2 / nh / (86354.6 ^ 2 + k * (2.01 * 7887.62 ^ 2 / nh)) * 524092

theorem rest_mono (f nh : ℕ) {k l : ℕ} (h : k ≤ l) : (rest f nh k : ℝ) ≤ rest f nh l := by
  have : (k : ℝ) ≤ l := by exact_mod_cast h
  simp only [rest]; push_cast
  gcongr

theorem fits_iff {t : ℕ → ℕ} {f nh : ℕ} (hn : 1 ≤ nh) :
    DisputeFits t f nh ↔ (rest f nh (t f + nh - 1 - (nh - 1) / 2) : ℝ) ≤ √(50 * (2.01 * 7887.62 ^ 2 / nh : ℚ)) := by
  have a : nH (t f) (t f + nh - 1) = nh := by unfold nH; omega
  have b : fS (t f) (t f + nh - 1) = (nh - 1) / 2 := by unfold fS; omega
  have c : √(50 * (2.01 * 7887.62 ^ 2 / nh : ℚ)) = 5 * √(2 * (2.01 * 7887.62 ^ 2 / nh)) := by
    rw [show (5 : ℝ) = √25 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, sqrt_sq (by norm_num)], ← sqrt_mul (by norm_num)]
    congr 1; push_cast; ring
  rw [DisputeFits, bound_edge, thin, a, b, c, edge_eq, rest, sigma, sigmaX]
  generalize t f + nh - 1 - (nh - 1) / 2 = k
  push_cast
  exact sub_le_iff_le_add.symm

/-- The tests for row 5. -/
def fit (col : ℕ → ℕ) (F : ℕ) : Bool :=
  rest F (col F) (F + 512 + col F - 1 - (col F - 1) / 2) ^ 2 ≤ 50 * (2.01 * 7887.62 ^ 2 / col F) &&
    (List.range F).all fun f => f == 0 || (0 ≤ rest f (col f) (f + 1) && 50 * (2.01 * 7887.62 ^ 2 / col f) < rest f (col f) (f + 1) ^ 2)

theorem fit_entry {t col : ℕ → ℕ} {F : ℕ} (ht : ∀ f, f < t f ∧ t f ≤ f + 512) (h1 : 1 ≤ F) (hc : ∀ f, 1 ≤ col f) (h : fit col F = true) :
    Least (fun f => DisputeFits t f (col f)) F := by
  simp only [fit, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine least_of h1 ((fits_iff (hc F)).2 ?_) fun f f1 fF c => ?_
  · refine (rest_mono _ _ (l := F + 512 + col F - 1 - (col F - 1) / 2) (by have := ht F; omega)).trans (le_sqrt_of_sq_le ?_)
    exact_mod_cast h.1
  · obtain ⟨p, l⟩ := (h.2 f fF).resolve_left (by omega)
    have c := (rest_mono _ _ (k := f + 1) (by have := ht f; have := hc f; omega)).trans ((fits_iff (hc f)).1 c)
    refine c.not_gt ((sqrt_lt' ?_).2 (by exact_mod_cast l))
    have p' : (0 : ℝ) ≤ rest f (col f) (f + 1) := by exact_mod_cast p
    refine p'.lt_of_ne fun z => ?_
    have z : rest f (col f) (f + 1) = 0 := by exact_mod_cast z.symm
    rw [z] at l
    exact l.not_ge (by positivity)

theorem table_holds : ClaimTable :=
  ⟨rows.1.1, rows.1.2.1, rows.1.2.2,
    ⟨cut_entry (by omega) (fun _ => le_rfl) (by decide +kernel), cut_entry (by omega) (fun _ => by omega) (by decide +kernel),
      cut_entry (by omega) (fun _ => by omega) (by decide +kernel)⟩,
    fun _ ht => ⟨fit_entry ht (by omega) (fun _ => le_rfl) (by decide +kernel), fit_entry ht (by omega) (fun _ => by omega) (by decide +kernel),
      fit_entry ht (by omega) (fun _ => by omega) (by decide +kernel)⟩⟩

end Graupel.Masked.Judge
