import Ml87.Glaze.Groups.Proof.Ripple.Defs
-- A copy of `Ml87.Glaze.Joined.Proof.Ripple.Lines` for keys on small groups.
/-! # The lines and the key check -/
noncomputable section
namespace Glaze.Game.Joined.Rip
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix
variable {L : Line} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ} {c : Chal}

theorem lines_nat : ∀ L ∈ lines, (1 ≤ L.T' ∧ L.T' ≤ L.N ∧ 1 ≤ L.fewest ∧ L.m ≤ 9) ∧ (2556 ≤ L.bt ∧ L.bt ≤ 8191) ∧ (11 ≤ L.m₀ ∧ L.m₀ ≤ 45) ∧ (44 ≤ L.m₁ ∧ L.m₁ ≤ 173) ∧
    (20000 ^ 2 * L.T' ≤ L.dev₁ ^ 2 ∧ (12 * 3800 ^ 2 + L.cell ^ 2) * L.T' ≤ 12 * L.dev₂ ^ 2) ∧ (L.dev₀ ≠ 0 ∧ L.dev₂ ≤ L.dev₀ ∧ L.dev₀ ≤ L.dev₁) ∧
    (12 * L.dev₂ ^ 2 ≤ (12 * (66 * 1200 ^ 2) + L.cell ^ 2) * L.T' ∨ L.dev₁ ^ 2 ≤ 66 * 32 * 941 ^ 2 * L.T') ∧
    (12 * (13 * 1200 ^ 2 + 256) + L.cell ^ 2) * L.T' ≤ 12 * L.dev₂ ^ 2 ∧ (13 * 32 * 941 ^ 2 + 256) * L.T' ≤ L.dev₁ ^ 2 := by
  decide +kernel
/-- `ω²` from the squares of the two deviations. -/
theorem omega_eq (d : 20000 ≤ L.dev.1 ∧ 3800 ≤ L.dev.2) : omega L = max (1200 ^ 2 / (L.dev.2 ^ 2 - 16 ^ 2)) (32 * 941 ^ 2 / (L.dev.1 ^ 2 - 16 ^ 2)) := by
  simp only [omega, Line.checked, Row.checked]
  rw [sq_sqrt (by nlinarith [d.2]), sq_sqrt (by nlinarith [d.1])]
theorem dev_squares (T : (0 : ℝ) < L.T') (d2 : (L.T' * L.cell ^ 2 : ℝ) ≤ 12 * L.dev₂ ^ 2) :
    L.dev.1 ^ 2 = L.dev₁ ^ 2 / L.T' ∧ L.dev.2 ^ 2 = (12 * L.dev₂ ^ 2 - L.T' * L.cell ^ 2) / (12 * L.T') :=
  ⟨sq_sqrt (by positivity), sq_sqrt (div_nonneg (by linarith) (by positivity))⟩
theorem lineFacts (h : L ∈ lines) : LineFacts L := by
  obtain ⟨t, ⟨b1, b2⟩, ⟨m1, m2⟩, ⟨w1, w2⟩, ⟨d1, d2⟩, ⟨z1, z2, z3⟩, o1, o2, o3⟩ := lines_nat L h
  have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  have T : (0 : ℝ) < L.T' := Nat.cast_pos.2 t.1
  have m1 : (11 : ℝ) ≤ L.m₀ := by exact_mod_cast m1
  have m2 : (L.m₀ : ℝ) ≤ 45 := by exact_mod_cast m2
  have w1 : (44 : ℝ) ≤ L.m₁ := by exact_mod_cast w1
  have w2 : (L.m₁ : ℝ) ≤ 173 := by exact_mod_cast w2
  have b1 : (2556 : ℝ) ≤ L.bt := by exact_mod_cast b1
  have b2 : (L.bt : ℝ) ≤ 8191 := by exact_mod_cast b2
  have d1 : (20000 : ℝ) ^ 2 * L.T' ≤ L.dev₁ ^ 2 := by exact_mod_cast d1
  have d2 : (12 * 3800 ^ 2 + L.cell ^ 2 : ℝ) * L.T' ≤ 12 * L.dev₂ ^ 2 := by exact_mod_cast d2
  have o2 : (12 * (13 * 1200 ^ 2 + 256) + L.cell ^ 2 : ℝ) * L.T' ≤ 12 * L.dev₂ ^ 2 := by exact_mod_cast o2
  have o3 : (13 * 32 * 941 ^ 2 + 256 : ℝ) * L.T' ≤ L.dev₁ ^ 2 := by exact_mod_cast o3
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
  have p1 : 13 * 32 * 941 ^ 2 ≤ L.dev.1 ^ 2 - 16 ^ 2 := by rw [e1, le_sub_iff_add_le, le_div_iff₀ T]; linarith
  have p2 : 13 * 1200 ^ 2 ≤ L.dev.2 ^ 2 - 16 ^ 2 := by rw [e2, le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith
  have tl : L.t = L.m₁ * log 2 / (3 * 2 ^ 16) := by rw [Line.t, unit]; ring
  have y0 : L.devZero = L.second L.dev₀ := by rw [Row.devZero, if_neg z1]
  have y1 : L.dev.2 ≤ L.devZero := y0 ▸ up z2
  have y2 : L.devZero ≤ L.dev.1 := y0 ▸ (up z3).trans top
  refine ⟨t, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, dev, s0, ⟨y1, y2⟩, (by decide +kernel : ∀ L ∈ lines, L.comb ≠ 64) L h⟩
  · rw [tl]; linarith [mul_le_mul w1 l1.le (by norm_num) (by linarith)]
  · rw [tl]; linarith [mul_le_mul w2 l2.le (by linarith) (by norm_num)]
  · rw [Line.B, Line.b, le_div_iff₀ s0]; linarith [mul_le_mul_of_nonneg_left b1 s0.le]
  · rw [Line.B, Line.b, div_le_iff₀ s0]; linarith [mul_le_mul_of_nonneg_left b2 s0.le]
  · rw [omega_eq dev]
    rcases o1 with o | o
    · have o : (12 * L.dev₂ ^ 2 : ℝ) ≤ (12 * (66 * 1200 ^ 2) + L.cell ^ 2) * L.T' := by exact_mod_cast o
      have : L.dev.2 ^ 2 ≤ 66 * 1200 ^ 2 := by rw [e2, div_le_iff₀ (by positivity)]; linarith
      exact le_max_of_le_left (by rw [le_div_iff₀ (by linarith)]; linarith)
    · have o : (L.dev₁ ^ 2 : ℝ) ≤ 66 * 32 * 941 ^ 2 * L.T' := by exact_mod_cast o
      have : L.dev.1 ^ 2 ≤ 66 * 32 * 941 ^ 2 := by rw [e1, div_le_iff₀ T]; linarith
      exact le_max_of_le_right (by rw [le_div_iff₀ (by linarith)]; linarith)
  · rw [omega_eq dev]
    exact max_le (by rw [div_le_iff₀ (by linarith)]; linarith) (by rw [div_le_iff₀ (by linarith)]; linarith)
theorem even (h : L ∈ lines) (e : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 A) : Smoothing.Even (2⁻¹ ^ 110) (L.dev.1 / √2) (L.dev.2 / √2) A := by
  obtain ⟨d1, d2⟩ := (lineFacts h).dev
  have a : √2 ≤ 2 := sqrt_le_iff.2 (by norm_num)
  have b : √32 ≤ 6 := sqrt_le_iff.2 (by norm_num)
  have r : (0 : ℝ) < √2 := by positivity
  refine fun w u h1 h2 => e w u (fun i => le_trans ?_ (h1 i)) fun i => le_trans ?_ (h2 i) <;> rw [le_div_iff₀ r] <;> nlinarith
theorem dev_sq (h : L ∈ lines) : √(L.dev.1 ^ 2 - 16 ^ 2) ^ 2 = L.dev.1 ^ 2 - 16 ^ 2 ∧ √(L.dev.2 ^ 2 - 16 ^ 2) ^ 2 = L.dev.2 ^ 2 - 16 ^ 2 ∧
    32 * 941 ^ 2 < L.dev.1 ^ 2 - 16 ^ 2 ∧ 1200 ^ 2 < L.dev.2 ^ 2 - 16 ^ 2 := by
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
theorem widths (h : L ∈ lines) (i : Fin 15) : (if i.val < 7 then √32 * 941 else 941 : ℝ) ^ 2 ≤ omega L * (L.checked x κ).dev i ^ 2 := by
  obtain ⟨e1, e2, l1, l2⟩ := dev_sq h
  obtain ⟨e0, l0⟩ := zero_sq h
  have o := (lineFacts h).omega.1
  have two : (941 : ℝ) ^ 2 ≤ omega L * (L.dev.2 ^ 2 - 16 ^ 2) := by
    rw [← div_le_iff₀ (by linarith), omega_eq (lineFacts h).dev]
    exact le_max_of_le_left (by gcongr; norm_num)
  simp only [Line.checked, Row.checked]
  split_ifs
  · rw [mul_pow, sq_sqrt (by norm_num), e1, ← div_le_iff₀ (by linarith), omega_eq (lineFacts h).dev]
    exact le_max_right ..
  · rw [e0]; exact two.trans (mul_le_mul_of_nonneg_left l0 (by linarith))
  · rwa [e2]
/-- A rest that passes the key check gives an honest signer at each admissible challenge. -/
theorem signer (h : L ∈ lines) (e : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 A) (p : L.Passes x κ) (f : Fit c) : Signer L A (partyAt L x κ c) := by
  have k := keyCheck' _ _ _ _ _ _ (inRange h) p.2 (fit_admissible f)
  have t := (lineFacts h).t.1; have o := (lineFacts h).omega
  have diag {d : Fin (15 * 256) → ℝ} (hd : ∀ i, 0 ≤ d i) : (Matrix.diagonal d).PosSemidef := Matrix.PosSemidef.diagonal hd
  refine ⟨(Proof.checks _ _ _ 60 54.9 A (L.checked x κ) _ (by positivity) (by norm_num) (by norm_num) e (inRange h) (widths (x := x) (κ := κ) h)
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
    have := hS.add (diag (d := fun i => omega L * ((L.checked x κ).dev i.divNat ^ 2 + 16 ^ 2) - (if i.val < 7 * 256 then (√32 * 941) ^ 2 else 941 ^ 2)) fun i => by
      have w := widths (x := x) (κ := κ) h i.divNat
      have q : i.divNat.val < 7 ↔ i.val < 7 * 256 := by rw [Fin.coe_divNat]; omega
      rw [ite_pow, if_congr q rfl rfl] at w
      nlinarith [o.1])
    convert this using 1
    ext i j
    simp only [Checked.party, Checked.cov, twoWidths, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs
    all_goals first | (show _ = _ - omega L * (_ + 16 ^ 2) + _; ring) | ring
theorem room (h : L ∈ lines) (p : L.Passes x κ) (f : Fit c) : ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ L.b ^ 2 := by
  have s := (lineFacts h).scale; have t := (lineFacts h).t.1
  have r : 0 < √(1 + L.t) := sqrt_pos.2 (by linarith)
  have k := pow_le_pow_left₀ (norm_nonneg _) (keyCheck' _ _ _ _ _ _ (inRange h) p.2 (fit_admissible f)).1.2.2.1 2
  have e (t : Fin 256) : Matrix.mulVec (times (L.checked x κ).kappa) (fun k => (c k : ℝ)) t = (polyMul (selfAdjoint κ) c t : ℤ) / (L.scale * √(1 + L.t)) := by
    simp only [polyMul, times, Matrix.mulVec, dotProduct, Line.checked]
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun e _ => by split_ifs <;> ring
  rw [Glaze.Proof.norm_kc_sq] at k
  simp only [e, div_pow, ← sum_div] at k
  have k' : _ ≤ ((L.b : ℝ) / L.scale / √(1 + L.t)) ^ 2 := k
  rw [div_div, div_pow, div_le_div_iff_of_pos_right (by positivity)] at k'
  exact_mod_cast k'
theorem cov_eq (h : L ∈ lines) : (partyAt L x κ c).cov = Matrix.diagonal fun i => widthAt L.toRow i ^ 2 := congrArg Matrix.diagonal <| funext fun i => by
  obtain ⟨e1, e2, -⟩ := dev_sq h
  have : i.divNat.val = i.val / 256 := rfl
  simp only [Line.checked, Row.checked, widthAt]
  split_ifs <;> first | omega | rw [e1, sub_add_cancel] | rw [e2, sub_add_cancel] | rw [(zero_sq h).1, sub_add_cancel]
/-- One factor of `𝒬`, on pairs and on coefficients. -/
theorem coset_apply (h : L ∈ lines) (t : Common.Vec 8 Fq) (y : Coef) :
    given (around L.dev L.devZero (-shifted c ((L.D : ℝ)⁻¹ • real x))) (image A · = t) (parts y) = onCoset (images A) (partyAt L x κ c) t y := by
  obtain ⟨d1, d2⟩ := (lineFacts h).dev
  have d0 := (lineFacts h).zero.1
  have wp (i) : 1 ≤ widthAt L.toRow i := by unfold widthAt; split_ifs <;> linarith
  have e : (onCoset (images A) (partyAt L x κ c) t).map parts = given (around L.dev L.devZero (-parts (partyAt L x κ c).shift.ofLp)) (image A · = t) := by
    rw [← given_map_equiv (partsEquiv ℤ), onCoset, cov_eq h, inv_diag fun i => one_pos.trans_le (wp i), Lattice.gaussMat_diagP wp]
    · rfl
    · intro z
      rw [map_equiv_apply, Equiv.symm_symm, around, Gauss.indep₂_apply, prod_split (show 7 * 256 + 8 * 256 = 15 * 256 by norm_num)]
      refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun i _ => ?_)
      · exact congrArg (fun s => gauss s _ _) (if_pos i.2).symm
      · exact congrArg (fun s => gauss s _ _) ((if_neg (by simp only []; omega)).trans (if_congr (by simp only []; omega) rfl rfl)).symm
  rw [show parts (partyAt L x κ c).shift.ofLp = _ from parts_shift (ρ := L.toRow) (x := x) (κ := κ) (c := c)] at e
  exact (congrArg (fun p : PMF Pair => p (parts y)) e.symm).trans
    ((map_equiv_apply (partsEquiv ℤ) _ _).trans (congrArg _ ((partsEquiv ℤ).symm_apply_apply y)))

end Glaze.Game.Joined.Rip
