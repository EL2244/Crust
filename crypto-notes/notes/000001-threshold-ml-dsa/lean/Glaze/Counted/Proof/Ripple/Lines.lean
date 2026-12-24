import Glaze.Joined.Proof.Ripple.Main
import Glaze.Counted.Statement.Ripple
-- Parts of `Glaze.Joined.Proof.Ripple` that read the table, copied for the rows 171 to 178.
/-! # The lines of the rows 171 to 178 -/
noncomputable section
namespace Glaze.Game.Joined.Rip.Few
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix
open Glaze.Game.Qty Glaze.Game.Joined.Check
variable {L : Line} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ} {c : Chal} {P : Signs}

def lines : List Line := (Counted.table.filter (·.wide)).map (·.line)
theorem agree : ∀ L ∈ lines, 0 < L.m₀ ∧ 0 < L.follow.b ∧ bOf L lnLo = bOf L lnHi ∧ L.follow.b = bOf L lnHi := by decide +kernel
theorem b_eq (h : L ∈ lines) : L.b = L.follow.b := by
  obtain ⟨m, -, e, e'⟩ := agree L h
  have m : (0 : ℝ) < L.m₀ := Nat.cast_pos.2 m
  have := lnLo_pos; have := log_two_pos
  rw [e', Line.b, Line.scale]
  refine floor_between ?_ ?_ e <;> push_cast <;> gcongr
  exacts [log_two_mem.2, log_two_mem.1]
/-- Rational bounds on `B` and on `t`. -/
theorem B_mem (h : L ∈ lines) : (lenOf L lnLo : ℝ) ≤ L.B ∧ L.B ≤ lenOf L lnHi := by
  have b : (0 : ℝ) < L.follow.b := Int.cast_pos.2 (agree L h).2.1
  rw [Check.B_eq, b_eq h, lenOf, lenOf]
  push_cast
  constructor <;> gcongr
  exacts [log_two_mem.1, log_two_mem.2]
theorem lenOf_nonneg (h : L ∈ lines) : (0 : ℝ) ≤ lenOf L lnLo := by
  have b : (0 : ℝ) < L.follow.b := Int.cast_pos.2 (agree L h).2.1
  have := lnLo_pos; rw [lenOf]; push_cast; positivity
/-- What the proofs read of a line. -/
structure RowFacts (L : Line) : Prop where
  size : 1 ≤ L.T' ∧ L.T' ≤ L.N ∧ 1 ≤ L.fewest ∧ L.m ≤ 9
  t : 0.0002 ≤ L.t ∧ L.t ≤ 0.00083
  B : 0.069 ≤ L.B ∧ L.B ≤ 0.155
  omega : 0.02 ≤ omega L ∧ omega L ≤ 0.1
  dev : 20000 ≤ L.dev.1 ∧ 3800 ≤ L.dev.2
  scale : 0 < L.scale
  zero : L.dev.2 ≤ L.devZero ∧ L.devZero ≤ L.dev.1
theorem lines_nat : ∀ L ∈ lines, (1 ≤ L.T' ∧ L.T' ≤ L.N ∧ 1 ≤ L.fewest ∧ L.m ≤ 9) ∧ (6934 ≤ L.bt ∧ L.bt ≤ 15498) ∧ (28 ≤ L.m₀ ∧ L.m₀ ≤ 63) ∧ (62 ≤ L.m₁ ∧ L.m₁ ≤ 235) ∧
    (20000 ^ 2 * L.T' ≤ L.dev₁ ^ 2 ∧ (12 * 3800 ^ 2 + L.cell ^ 2) * L.T' ≤ 12 * L.dev₂ ^ 2) ∧ (L.dev₀ ≠ 0 ∧ L.dev₂ ≤ L.dev₀ ∧ L.dev₀ ≤ L.dev₁) ∧
    (12 * L.dev₂ ^ 2 ≤ (12 * (50 * 1200 ^ 2) + L.cell ^ 2) * L.T' ∨ L.dev₁ ^ 2 ≤ 50 * 32 * 1183 ^ 2 * L.T') ∧
    (12 * (10 * 1200 ^ 2 + 256) + L.cell ^ 2) * L.T' ≤ 12 * L.dev₂ ^ 2 ∧ (10 * 32 * 1183 ^ 2 + 256) * L.T' ≤ L.dev₁ ^ 2 := by
  decide +kernel
theorem lineFacts (h : L ∈ lines) : RowFacts L := by
  obtain ⟨t, ⟨b1, b2⟩, ⟨m1, m2⟩, ⟨w1, w2⟩, ⟨d1, d2⟩, ⟨z1, z2, z3⟩, o1, o2, o3⟩ := lines_nat L h
  have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  have T : (0 : ℝ) < L.T' := Nat.cast_pos.2 t.1
  have m1 : (28 : ℝ) ≤ L.m₀ := by exact_mod_cast m1
  have m2 : (L.m₀ : ℝ) ≤ 63 := by exact_mod_cast m2
  have w1 : (62 : ℝ) ≤ L.m₁ := by exact_mod_cast w1
  have w2 : (L.m₁ : ℝ) ≤ 235 := by exact_mod_cast w2
  have b1 : (6934 : ℝ) ≤ L.bt := by exact_mod_cast b1
  have b2 : (L.bt : ℝ) ≤ 15498 := by exact_mod_cast b2
  have d1 : (20000 : ℝ) ^ 2 * L.T' ≤ L.dev₁ ^ 2 := by exact_mod_cast d1
  have d2 : (12 * 3800 ^ 2 + L.cell ^ 2 : ℝ) * L.T' ≤ 12 * L.dev₂ ^ 2 := by exact_mod_cast d2
  have o2 : (12 * (10 * 1200 ^ 2 + 256) + L.cell ^ 2 : ℝ) * L.T' ≤ 12 * L.dev₂ ^ 2 := by exact_mod_cast o2
  have o3 : (10 * 32 * 1183 ^ 2 + 256 : ℝ) * L.T' ≤ L.dev₁ ^ 2 := by exact_mod_cast o3
  have s : 100000 ≤ L.scale := by
    rw [Line.scale, le_div_iff₀ (by positivity)]
    nlinarith
  have s0 : 0 < L.scale := by linarith
  have f1 := Int.floor_le (L.scale * L.bt / 10 ^ 5)
  have f2 := Int.lt_floor_add_one (L.scale * L.bt / 10 ^ 5)
  have up {d e : ℕ} (l : d ≤ e) : L.second d ≤ L.second e := by unfold Row.second; gcongr
  have top : L.second L.dev₁ ≤ L.dev.1 := sqrt_le_sqrt (by
    rw [← mul_div_mul_left (L.dev₁ ^ 2 : ℝ) L.T' (by norm_num : (12 : ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity))
  have dev : 20000 ≤ L.dev.1 ∧ 3800 ≤ L.dev.2 :=
    ⟨le_sqrt_of_sq_le (by rwa [le_div_iff₀ T]), le_sqrt_of_sq_le (by rw [le_div_iff₀ (by positivity)]; linarith)⟩
  obtain ⟨e1, e2⟩ := dev_squares (L := L) T (by nlinarith)
  have p1 : 10 * 32 * 1183 ^ 2 ≤ L.dev.1 ^ 2 - 16 ^ 2 := by rw [e1, le_sub_iff_add_le, le_div_iff₀ T]; linarith
  have p2 : 10 * 1200 ^ 2 ≤ L.dev.2 ^ 2 - 16 ^ 2 := by rw [e2, le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith
  have tl : L.t = L.m₁ * log 2 / (3 * 2 ^ 16) := by rw [Line.t, unit]; ring
  have y0 : L.devZero = L.second L.dev₀ := by rw [Row.devZero, if_neg z1]
  have y1 : L.dev.2 ≤ L.devZero := y0 ▸ up z2
  have y2 : L.devZero ≤ L.dev.1 := y0 ▸ (up z3).trans top
  refine ⟨t, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, dev, s0, y1, y2⟩
  · rw [tl]; linarith [mul_le_mul w1 l1.le (by norm_num) (by linarith)]
  · rw [tl]; linarith [mul_le_mul w2 l2.le (by linarith) (by norm_num)]
  · rw [Line.B, Line.b, le_div_iff₀ s0]; linarith [mul_le_mul_of_nonneg_left b1 s0.le]
  · rw [Line.B, Line.b, div_le_iff₀ s0]; linarith [mul_le_mul_of_nonneg_left b2 s0.le]
  · rw [omega_eq dev]
    rcases o1 with o | o
    · have o : (12 * L.dev₂ ^ 2 : ℝ) ≤ (12 * (50 * 1200 ^ 2) + L.cell ^ 2) * L.T' := by exact_mod_cast o
      have : L.dev.2 ^ 2 ≤ 50 * 1200 ^ 2 := by rw [e2, div_le_iff₀ (by positivity)]; linarith
      exact le_max_of_le_left (by rw [le_div_iff₀ (by linarith)]; linarith)
    · have o : (L.dev₁ ^ 2 : ℝ) ≤ 50 * 32 * 1183 ^ 2 * L.T' := by exact_mod_cast o
      have : L.dev.1 ^ 2 ≤ 50 * 32 * 1183 ^ 2 := by rw [e1, div_le_iff₀ T]; linarith
      exact le_max_of_le_right (by rw [le_div_iff₀ (by linarith)]; linarith)
  · rw [omega_eq dev]
    exact max_le (by rw [div_le_iff₀ (by linarith)]; linarith) (by rw [div_le_iff₀ (by linarith)]; linarith)
theorem even (h : L ∈ lines) (e : Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 A) : Smoothing.Even (2⁻¹ ^ 110) (L.dev.1 / √2) (L.dev.2 / √2) A := by
  obtain ⟨d1, d2⟩ := (lineFacts h).dev
  have a : √2 ≤ 2 := sqrt_le_iff.2 (by norm_num)
  have b : √32 ≤ 6 := sqrt_le_iff.2 (by norm_num)
  have r : (0 : ℝ) < √2 := by positivity
  refine fun w u h1 h2 => e w u (fun i => le_trans ?_ (h1 i)) fun i => le_trans ?_ (h2 i) <;> rw [le_div_iff₀ r] <;> nlinarith
theorem dev_sq (h : L ∈ lines) : √(L.dev.1 ^ 2 - 16 ^ 2) ^ 2 = L.dev.1 ^ 2 - 16 ^ 2 ∧ √(L.dev.2 ^ 2 - 16 ^ 2) ^ 2 = L.dev.2 ^ 2 - 16 ^ 2 ∧
    32 * 1183 ^ 2 < L.dev.1 ^ 2 - 16 ^ 2 ∧ 1200 ^ 2 < L.dev.2 ^ 2 - 16 ^ 2 := by
  obtain ⟨d1, d2⟩ := (lineFacts h).dev
  exact ⟨sq_sqrt (by nlinarith), sq_sqrt (by nlinarith), by nlinarith, by nlinarith⟩
theorem zero_sq (h : L ∈ lines) : √(L.devZero ^ 2 - 16 ^ 2) ^ 2 = L.devZero ^ 2 - 16 ^ 2 ∧ L.dev.2 ^ 2 - 16 ^ 2 ≤ L.devZero ^ 2 - 16 ^ 2 := by
  have d := (lineFacts h).dev.2; have z := (lineFacts h).zero.1
  exact ⟨sq_sqrt (by nlinarith), by nlinarith⟩
theorem inRange (h : L ∈ lines) : (L.checked x κ).InRange := by
  obtain ⟨e1, e2, l1, l2⟩ := dev_sq h
  have l0 := (zero_sq h).2; have o := (lineFacts h).omega; have b := (lineFacts h).B.1
  refine ⟨fun p => ?_, show 0 ≤ omega L by linarith [o.1], show omega L < 1 by linarith [o.2], show 0 ≤ L.B / _ by positivity⟩
  simp only [Line.checked, Row.checked]
  split_ifs <;> exact sqrt_pos.2 (by linarith)
theorem widths (h : L ∈ lines) (i : Fin 11) : (if i.val < 5 then √32 * 1183 else 1183 : ℝ) ^ 2 ≤ omega L * (L.checked x κ).dev i ^ 2 := by
  obtain ⟨e1, e2, l1, l2⟩ := dev_sq h
  obtain ⟨e0, l0⟩ := zero_sq h
  have o := (lineFacts h).omega.1
  have two : (1183 : ℝ) ^ 2 ≤ omega L * (L.dev.2 ^ 2 - 16 ^ 2) := by
    rw [← div_le_iff₀ (by linarith), omega_eq (lineFacts h).dev]
    exact le_max_of_le_left (by gcongr; norm_num)
  simp only [Line.checked, Row.checked]
  split_ifs
  · rw [mul_pow, sq_sqrt (by norm_num), e1, ← div_le_iff₀ (by linarith), omega_eq (lineFacts h).dev]
    exact le_max_right ..
  · rw [e0]; exact two.trans (mul_le_mul_of_nonneg_left l0 (by linarith))
  · rwa [e2]
/-- A rest that passes the key check gives an honest signer at each admissible challenge. -/
theorem signer (h : L ∈ lines) (e : Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 A) (p : L.Passes x κ) (f : Fit c) : Signer L A (partyAt L x κ c) := by
  have k := keyCheck' _ _ _ _ _ _ (inRange h) p.2 (fit_admissible f)
  have t := (lineFacts h).t.1; have o := (lineFacts h).omega
  have diag {d : Fin (11 * 256) → ℝ} (hd : ∀ i, 0 ≤ d i) : (Matrix.diagonal d).PosSemidef := Matrix.PosSemidef.diagonal hd
  refine ⟨(Proof.checks _ _ _ 49 44.76 A (L.checked x κ) _ (by positivity) (by norm_num) (by norm_num) e (inRange h) (widths (x := x) (κ := κ) h)
    ⟨p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1⟩ (fit_admissible f)).1, rfl, ?_, ?_, fun S hS => ?_⟩
  · have := le_sub_comm.1 k.2.1
    rwa [div_pow _ √_, sq_sqrt (by linarith)] at this
  · have := k.2.2.2.1.add (diag (d := fun _ => (1 - omega L) * 16 ^ 2) fun _ => by nlinarith [o.2])
    convert this using 1
    ext i j
    simp only [Checked.party, Checked.cov, Checked.cov₀, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    show _ = _ - _ - omega L * _ + _
    split_ifs
    · show (1 - omega L) * (_ + 16 ^ 2) - _ = _; ring
    · ring
  · refine (Proof.smoothing _ _ _ A S (by positivity) (by norm_num) (by norm_num) e ?_).2
    have := hS.add (diag (d := fun i => omega L * ((L.checked x κ).dev i.divNat ^ 2 + 16 ^ 2) - (if i.val < 5 * 256 then (√32 * 1183) ^ 2 else 1183 ^ 2)) fun i => by
      have w := widths (x := x) (κ := κ) h i.divNat
      have q : i.divNat.val < 5 ↔ i.val < 5 * 256 := by rw [Fin.coe_divNat]; omega
      rw [ite_pow, if_congr q rfl rfl] at w
      nlinarith [o.1])
    convert this using 1
    ext i j
    simp only [Checked.party, Checked.cov, twoWidths, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs
    all_goals first | (show _ = _ - omega L * (_ + 16 ^ 2) + _; ring) | ring
theorem cov_eq (h : L ∈ lines) : (partyAt L x κ c).cov = Matrix.diagonal fun i => widthAt L.toRow i ^ 2 := congrArg Matrix.diagonal <| funext fun i => by
  obtain ⟨e1, e2, -⟩ := dev_sq h
  have : i.divNat.val = i.val / 256 := rfl
  simp only [Line.checked, Row.checked, widthAt]
  split_ifs <;> first | omega | rw [e1, sub_add_cancel] | rw [e2, sub_add_cancel] | rw [(zero_sq h).1, sub_add_cancel]
/-- One factor of `𝒬`, on pairs and on coefficients. -/
theorem coset_apply (h : L ∈ lines) (t : Common.Vec 6 Fq) (y : Coef) :
    given (around L.dev L.devZero (-shifted c ((L.D : ℝ)⁻¹ • real x))) (image A · = t) (parts y) = onCoset (images A) (partyAt L x κ c) t y := by
  obtain ⟨d1, d2⟩ := (lineFacts h).dev
  have d0 := (lineFacts h).zero.1
  have wp (i) : 1 ≤ widthAt L.toRow i := by unfold widthAt; split_ifs <;> linarith
  have e : (onCoset (images A) (partyAt L x κ c) t).map parts = given (around L.dev L.devZero (-parts (partyAt L x κ c).shift.ofLp)) (image A · = t) := by
    rw [← given_map_equiv (partsEquiv ℤ), onCoset, cov_eq h, inv_diag fun i => one_pos.trans_le (wp i), Lattice.gaussMat_diagP wp]
    · rfl
    · intro z
      rw [map_equiv_apply, Equiv.symm_symm, around, Gauss.indep₂_apply, prod_split (show 5 * 256 + 6 * 256 = 11 * 256 by norm_num)]
      refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun i _ => ?_)
      · exact congrArg (fun s => gauss s _ _) (if_pos i.2).symm
      · exact congrArg (fun s => gauss s _ _) ((if_neg (by simp only []; omega)).trans (if_congr (by simp only []; omega) rfl rfl)).symm
  rw [show parts (partyAt L x κ c).shift.ofLp = _ from parts_shift (ρ := L.toRow) (x := x) (κ := κ) (c := c)] at e
  exact (congrArg (fun p : PMF Pair => p (parts y)) e.symm).trans
    ((map_equiv_apply (partsEquiv ℤ) _ _).trans (congrArg _ ((partsEquiv ℤ).symm_apply_apply y)))
theorem expo_nonneg (h : L ∈ lines) {s : ℝ} (hs : 2 ≤ s) (φ : ℝ) : 0 ≤ expo L s φ := by
  obtain ⟨w0, w1⟩ := (lineFacts h).omega
  have t := (lineFacts h).t.1; have b := bee_nonneg L φ
  have a : 0 ≤ 1 - omega L := by linarith
  have c : 0 ≤ omega L := by linarith
  have d : 0 < s - 1 := by linarith
  have e : 0 ≤ s := by linarith
  have f : 0 < 1 + L.t := by linarith
  simp only [expo]
  positivity
theorem front_mem (h : L ∈ lines) (φ : ℝ) : 0 ≤ front L φ ∧ front L φ ≤ 1 := by
  obtain ⟨w0, w1⟩ := (lineFacts h).omega
  obtain ⟨a, b⟩ := root_mem (x := bee L φ * (2 * omega L - omega L ^ 2)) (mul_nonneg (bee_nonneg L φ) (by nlinarith))
  exact ⟨pow_nonneg a _, pow_le_one₀ a b⟩
section
variable {v k z g : Fin 257 → ℝ} {φ s σ : ℝ}
/-- **Lemma W2 (b)**, after the normal integrals. `z j` is the mean of coordinate `j` plus `k j / t'`, and `g j` its variance. -/
theorem prod_fall (h : L ∈ lines) (hv : ∀ j, omega L ≤ v j ∧ v j ≤ 1) (hk : ∑ j, k j ^ 2 = L.B ^ 2 / (1 + L.t) ^ 3)
    (hD : (L.reserve / 10 ^ 4 : ℝ) ^ 2 / (1 + L.t) ^ 3 ≤ ∑ j, v j * k j ^ 2) (hs : 2 ≤ s) (hσ : 1 ≤ σ) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ σ * (1 - v j))
    (hz : ∀ j, k j ^ 2 ≤ (L.t / (1 + L.t) * z j) ^ 2) :
    ∏ j, exp (-(prec L s φ (v j) * z j ^ 2) / (2 * (1 + prec L s φ (v j) * g j))) ≤ exp (-(s * expo L (s * σ) φ)) := by
  obtain ⟨w0, w1⟩ := (lineFacts h).omega
  have t := (lineFacts h).t.1; have b0 := bee_nonneg L φ
  have s0 : 0 ≤ s := by linarith
  have s' : 2 ≤ s * σ := by nlinarith
  have T : 0 < (1 + L.t) ^ 3 := by positivity
  set b := bee L φ with hb
  set w := omega L
  set D := 1 + b * w ^ 2 + s * σ * b * w * (1 - w) with hD'
  set Q := (1 + b * (s * σ) ^ 2 / (4 * (s * σ - 1))) * D with hQ
  have a1 : 0 ≤ 1 - w := by linarith
  have w' : 0 ≤ w := by linarith
  have s1 : 0 < s * σ - 1 := by linarith
  have D0 : 0 < D := by positivity
  have Q0 : 0 < Q := by positivity
  have one (j) : s * φ ^ 2 / 2 * (k j ^ 2 * (w / D + (v j - w) / Q)) ≤ prec L s φ (v j) * z j ^ 2 / (2 * (1 + prec L s φ (v j) * g j)) := by
    obtain ⟨v0, v1⟩ := hv j
    obtain ⟨g0, g1⟩ := hg j
    have vp : 0 ≤ v j := by linarith
    have a2 : 0 ≤ 1 - v j := by linarith
    have p : 0 < 1 + b * v j ^ 2 := by positivity
    have e : prec L s φ (v j) * z j ^ 2 / (2 * (1 + prec L s φ (v j) * g j)) = s / 2 * (b * z j ^ 2) * (v j / (1 + b * v j ^ 2 + s * b * v j * g j)) := by
      have : 0 < 1 + b * v j ^ 2 + s * b * v j * g j := by positivity
      rw [prec, ← hb]; field_simp
    have z1 : φ ^ 2 * k j ^ 2 ≤ b * z j ^ 2 := by
      rw [hb, bee, mul_pow φ, mul_assoc, ← mul_pow _ (z j)]; exact mul_le_mul_of_nonneg_left (hz j) (sq_nonneg φ)
    have c := (chord b0 w' v0 v1 s').trans (div_le_div_of_nonneg_left vp (show 0 < 1 + b * v j ^ 2 + s * b * v j * g j by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left g1 (show 0 ≤ s * b * v j by positivity)]))
    have n : 0 ≤ w / D + (v j - w) / Q := by have := sub_nonneg.2 v0; positivity
    rw [e]
    calc _ = s / 2 * (φ ^ 2 * k j ^ 2) * (w / D + (v j - w) / Q) := by ring
      _ ≤ _ := by gcongr
  rw [← exp_sum, exp_le_exp]
  simp only [neg_div]
  rw [sum_neg_distrib, neg_le_neg_iff]
  refine le_trans ?_ (sum_le_sum fun j _ => one j)
  have m : max ((L.reserve / 10 ^ 4 : ℝ) ^ 2 - w * L.B ^ 2) 0 / (1 + L.t) ^ 3 ≤ ∑ j, k j ^ 2 * (v j - w) := by
    rw [← max_div_div_right T.le, zero_div]
    refine max_le ?_ (sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hv j).1))
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hk, mul_comm (k _ ^ 2) (v _)]
    rw [sub_div, mul_div_assoc, mul_comm w]; linarith
  have e : ∑ j, s * φ ^ 2 / 2 * (k j ^ 2 * (w / D + (v j - w) / Q)) =
      s * φ ^ 2 / 2 * (L.B ^ 2 / (1 + L.t) ^ 3 * (w / D) + (∑ j, k j ^ 2 * (v j - w)) / Q) := by
    rw [← mul_sum, ← hk, sum_mul, sum_div, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun j _ => by ring)
  rw [e]
  calc s * expo L (s * σ) φ = s * φ ^ 2 / 2 * (L.B ^ 2 / (1 + L.t) ^ 3 * (w / D) + max ((L.reserve / 10 ^ 4 : ℝ) ^ 2 - w * L.B ^ 2) 0 / (1 + L.t) ^ 3 / Q) := by
        show s * (φ ^ 2 / (2 * (1 + L.t) ^ 3) * (L.B ^ 2 * w / D + max ((L.reserve / 10 ^ 4 : ℝ) ^ 2 - w * L.B ^ 2) 0 / Q)) = _
        generalize max ((L.reserve / 10 ^ 4 : ℝ) ^ 2 - w * L.B ^ 2) 0 = y
        generalize (1 + L.t) ^ 3 = T'
        ring
    _ ≤ _ := by gcongr
theorem prod_pre (h : L ∈ lines) (hv : ∀ j, omega L ≤ v j ∧ v j ≤ 1) :
    ∏ j, pre (bee L φ) (v j) ^ 2 * (√(1 + prec L 2 φ (v j) * (1 - v j)))⁻¹ ≤ front L φ ^ 2 := by
  obtain ⟨w0, w1⟩ := (lineFacts h).omega
  have b0 := bee_nonneg L φ
  have q : 0 < 1 + bee L φ * (2 * omega L - omega L ^ 2) := by
    have : 0 ≤ 2 * omega L - omega L ^ 2 := by nlinarith
    positivity
  have e : front L φ ^ 2 = ∏ _j : Fin 257, (√(1 + bee L φ * (2 * omega L - omega L ^ 2)))⁻¹ := by
    rw [front, ← pow_mul, mul_comm 257, pow_mul, inv_pow, sq_sqrt (sqrt_nonneg _), prod_const, card_univ, Fintype.card_fin]
  rw [e]
  refine prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
  obtain ⟨v0, v1⟩ := hv j
  have p : 0 < 1 + bee L φ * v j ^ 2 := by positivity
  rw [pre, inv_pow, sq_sqrt (sqrt_nonneg _), ← mul_inv, ← sqrt_mul p.le]
  refine inv_anti₀ (sqrt_pos.2 q) (sqrt_le_sqrt ?_)
  rw [prec, show (1 + bee L φ * v j ^ 2) * (1 + 2 * bee L φ * v j / (1 + bee L φ * v j ^ 2) * (1 - v j)) = 1 + bee L φ * (2 * v j - v j ^ 2) by field_simp; ring]
  have : 2 * omega L - omega L ^ 2 ≤ 2 * v j - v j ^ 2 := by nlinarith
  gcongr
end
/-- The sum over a coset frees the score from the nonce, in both orders. -/
theorem massOf_coset (hL : L ∈ lines) (s : Signer L A P) (ν : Measure ℝ) [SFinite ν] (t : Common.Vec 6 Fq) (n : ℤ) : Within (.ofReal es)
    (∑' y, if image A (parts y) = t then massOf L.t A P (spherical ν) y n else 0) (inside t * freeMass L ν n) := by
  have hN := measurable_nonce s
  have e : (∑' y, if image A (parts y) = t then massOf L.t A P (spherical ν) y n else 0) =
      ∫⁻ g, mean (nonceLaw (images A) P (√(1 + L.t) • g)) (fun y => ind (image A (parts y) = t)) * dithered (wscore L.t P g) n ∂spherical ν := by
    simp only [mean, ← ENNReal.tsum_mul_right]
    refine (tsum_congr fun y => ?_).trans (lintegral_tsum fun y =>
      (((hN y).mul_const (ind (image A (parts y) = t))).fun_mul (measurable_dithered_wscore _ P n)).aemeasurable).symm
    by_cases c : image A (parts y) = t
    · simp only [if_pos c, ind_pos c, mul_one, massOf]
    · simp only [if_neg c, ind_neg c, mul_zero, zero_mul, lintegral_zero]
  rw [e, freeMass, ← lintegral_wscore (by linarith [(lineFacts hL).t.1]) s.honest.1.2.2.1 s.len ν (measurable_dithered n), Within, ← mul_assoc,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)),
    ← lintegral_const_mul' _ _ (PMF.apply_ne_top _ _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor <;> refine lintegral_mono fun g => ?_
  · exact mul_le_mul_left (image_within s.honest _ t).1 _
  · exact (mul_le_mul_left (image_within s.honest _ t).2 _).trans_eq (mul_assoc ..)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- The bound at one radius. -/
theorem terms_atRadius (hL : L ∈ lines) (h : Fintype.card ι ≤ 128) {r : ℝ} (hr : 8 ≤ r ∧ r ≤ 25) (i : ι) (v : ℤ) :
    terms L Set.univ (sumMass (Function.update (fun _ : ι => freeMass L (chiLaw 257)) i (atRadius L r))) v ≤ .ofReal (2.45 * (unit * exp (-(v * unit)))) := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨hu, hu'⟩ := Grid.unit_mem
  obtain ⟨t0, t1⟩ := (lineFacts hL).t
  obtain ⟨b0, b1⟩ := (lineFacts hL).B
  have a0 : 0.55 ≤ r * L.B := by nlinarith
  have a1 : r * L.B ≤ 3.88 := by nlinarith
  set V : ℝ := (r * L.B) ^ 2 / 254 with hV
  have V0 : 0.03 ^ 2 ≤ V := by rw [hV]; nlinarith
  have V1 : V ≤ 0.06 := by rw [hV]; nlinarith
  set m : ℝ := L.Ct - L.t * r ^ 2 / 2 with hm
  obtain ⟨ν₀, p₀, e₀⟩ := exists_untilted (L := L) (by linarith)
  let ν : ι → Measure ℝ := Function.update (fun _ => ν₀) i (gaussianReal (m + V) V.toNNReal)
  haveI : ∀ j, IsProbabilityMeasure (ν j) := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp only [ν, Function.update_self]; infer_instance
    · simp only [ν, Function.update_of_ne hj]; exact p₀
  obtain ⟨e, e1, he, w, -⟩ := comb_laws L ν v
  have up := terms_le (L := L) (I := Set.univ) (sumMass_le (c := Function.update 1 i (.ofReal (1.36 * exp (m + V / 2))))
    (f := Function.update (fun _ : ι => freeMass L (chiLaw 257)) i (atRadius L r)) (g := fun j => untilted (ν j)) fun j n => by
      rcases eq_or_ne j i with rfl | hj
      · simp only [ν, Function.update_self]
        rw [ENNReal.ofReal_mul (by norm_num), mul_assoc, ← gaussian_untilted m (by linarith)]
        exact atRadius_le L r n
      · simp only [ν, Function.update_of_ne hj, Pi.one_apply, one_mul, e₀, le_refl]) v
  rw [prod_update_of_mem (mem_univ i)] at up
  simp only [Pi.one_apply, prod_const_one, mul_one] at up
  have f := Extra.factor_le h
  rw [one_mul, ← pow_mul] at f
  refine up.trans ((mul_le_mul_right (w.trans (mul_le_mul_left f _)) _).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨l0, l1⟩ := lev_mem L
  have e2 : |e| ≤ 1 / 100 := by
    refine he.trans (le_trans (mul_le_mul_of_nonneg_left ?_ zero_le_two) (wide_ripple L V0))
    have rV : r2 ≤ V := le_trans (by unfold r2; norm_num) V0
    have top : Summable fun k : ℕ => coef L (k + 1) * exp (-freq (k + 1) ^ 2 * V / 2) :=
      dither_sum.1.of_nonneg_of_le (fun k => by have := (coef_mem L (k + 1)).1; positivity) fun k =>
        (mul_le_of_le_one_left (exp_pos _).le (coef_mem L _).2).trans (exp_le_exp.2 (by nlinarith [sq_nonneg (freq (k + 1))]))
    have le (k : ℕ) : coef L (k + 1) * exp (-freq (k + 1) ^ 2 * r2 / 2) * ∏ j, ‖charFun (ν j) (freq (k + 1))‖ ≤ coef L (k + 1) * exp (-freq (k + 1) ^ 2 * V / 2) := by
      have c0 := (coef_mem L (k + 1)).1
      have a : exp (-freq (k + 1) ^ 2 * r2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg (freq (k + 1)), Grid.r2_pos])
      have b : ∏ j, ‖charFun (ν j) (freq (k + 1))‖ ≤ exp (-freq (k + 1) ^ 2 * V / 2) := by
        rw [← mul_prod_erase univ _ (mem_univ i)]
        refine (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_charFun_le_one _)).trans (le_of_eq ?_)
        simp only [ν, Function.update_self]
        rw [charFun_gaussianReal, Complex.norm_exp, Real.coe_toNNReal _ (by linarith)]
        congr 1
        simp [← Complex.ofReal_pow]; ring
      exact mul_le_mul (mul_le_of_le_one_right c0 a) b (prod_nonneg fun _ _ => norm_nonneg _) c0
    exact (top.of_nonneg_of_le (fun k => by have := (coef_mem L (k + 1)).1; positivity) le).tsum_le_tsum le top
  have x0 : exp (m + V / 2) ≤ 1.25 := by
    have lg : log (1 + L.t) ≤ L.t := by linarith [log_le_sub_one_of_pos (show 0 < 1 + L.t by linarith)]
    have q : 0 ≤ L.B ^ 2 / (2 * (1 + L.t)) := by positivity
    have q' : 0 ≤ L.t * r ^ 2 := by positivity
    exact (exp_le_exp.2 (show _ ≤ 0.2 by rw [hm, Line.Ct]; linarith)).trans ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
  have x1 : exp (Fintype.card ι * unit ^ 2 / 24) ≤ 1.02 := by
    have c1 : (Fintype.card ι : ℝ) ≤ 128 := by exact_mod_cast h
    have u2 : unit ^ 2 ≤ 1 / 1000 := (pow_le_pow_left₀ hu.le hu' 2).trans (by norm_num)
    have : (Fintype.card ι : ℝ) * unit ^ 2 ≤ 128 * (1 / 1000) := mul_le_mul c1 u2 (by positivity) (by norm_num)
    exact (exp_le_exp.2 (show _ ≤ 0.01 by linarith)).trans ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
  rw [sub_eq_add_neg, exp_add (_ / 24)]
  have p := mul_pos hu (exp_pos (-(v * unit)))
  have q : exp (m + V / 2) * (lev L * exp (Fintype.card ι * unit ^ 2 / 24) * (1 + e)) ≤ 1.25 * (1.0001 * 1.02 * (1 + 1 / 100)) :=
    mul_le_mul x0 (mul_le_mul (mul_le_mul l1 x1 (exp_pos _).le (by norm_num)) (by linarith [le_abs_self e]) (by linarith) (by norm_num))
      (mul_nonneg (mul_nonneg (by linarith) (exp_pos _).le) (by linarith)) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left q p.le]
/-- With one radius on the excess of the outer shells and the others uncut, the sum with `E_∞` has at most `2.45 · 2⁻⁷⁷` times the exponential masses. -/
theorem extra_terms {L : Line} (hL : L ∈ lines) {ι : Type} [Fintype ι] [DecidableEq ι] (h : Fintype.card ι ≤ 128) (i : ι) (v : ℤ) :
    terms L Set.univ (sumMass (Function.update (fun _ : ι => freeMass L (chiLaw 257)) i (freeMass L extra))) v ≤
      .ofReal (2.45 * 2⁻¹ ^ 77 * (unit * exp (-(v * unit)))) := by
  have m (n : ℤ) : Measurable fun r => sumMass (Function.update (fun _ : ι => freeMass L (chiLaw 257)) i (atRadius L r)) n := by
    simp only [Extra.sumMass_update]
    exact Measurable.ennreal_tsum fun k => (measurable_atRadius L _).const_mul _
  have e : sumMass (Function.update (fun _ : ι => freeMass L (chiLaw 257)) i (freeMass L extra)) =
      fun n => ∫⁻ r, sumMass (Function.update (fun _ : ι => freeMass L (chiLaw 257)) i (atRadius L r)) n ∂extra := funext fun n => by
    simp only [Extra.sumMass_update, freeMass_eq L extra]
    rw [lintegral_tsum fun k => ((measurable_atRadius L _).const_mul _).aemeasurable]
    simp only [lintegral_const_mul _ (measurable_atRadius L _)]
  rw [e, terms_lintegral L _ _ m]
  refine (lintegral_mono_ae (Extra.extra_mem.mono fun r hr => terms_atRadius hL h hr i v)).trans_eq ?_
  rw [lintegral_const, extra_univ, mul_right_comm, ENNReal.ofReal_mul' (q := 2⁻¹ ^ 77) (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end Glaze.Game.Joined.Rip.Few
