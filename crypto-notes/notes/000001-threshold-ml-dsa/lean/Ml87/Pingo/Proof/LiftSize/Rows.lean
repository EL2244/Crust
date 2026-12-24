import Ml87.Pingo.Statement.LiftSize
import Ml87.Pingo.Proof.LiftSize.Moment
/-! # The loss of the lift in numbers -/
noncomputable section
namespace Ml87.Pingo.Lift.Size
open Classical Common Finset Real
open scoped ENNReal

/-- For each part: `10¹⁷ κ`, and `10¹⁴` times an upper and a lower bound on the logarithm of the moment. -/
abbrev Cert := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def Holds (a₁ a₂ α : ℚ) (c : Cert) : Prop := Up a₁ α (c.1 / 10 ^ 17) (c.2.1 / 10 ^ 14) ∧ Down a₁ α (c.1 / 10 ^ 17) (c.2.2.1 / 10 ^ 14) ∧
  Up a₂ α (c.2.2.2.1 / 10 ^ 17) (c.2.2.2.2.1 / 10 ^ 14) ∧ Down a₂ α (c.2.2.2.1 / 10 ^ 17) (c.2.2.2.2.2 / 10 ^ 14)
def high (c : Cert) : ℚ := 1792 * (c.2.1 / 10 ^ 14) + 2048 * (c.2.2.2.2.1 / 10 ^ 14)
def low (c : Cert) : ℚ := 1792 * (c.2.2.1 / 10 ^ 14) + 2048 * (c.2.2.2.2.2 / 10 ^ 14)
def Ok (a₁ a₂ α lam lo hi : ℚ) (c : Cert) : Prop := Holds a₁ a₂ α c ∧ 1 < α ∧ lam ≤ lo * α ∧ lam ≤ hi * α ∧
  high c ≤ (hi * α - lam) * 0.6931471803 ∧ (lo * α - lam) * 0.6931471808 ≤ low c
instance (a₁ a₂ α c) : Decidable (Holds a₁ a₂ α c) := by unfold Holds; infer_instance
instance (a₁ a₂ α lam lo hi c) : Decidable (Ok a₁ a₂ α lam lo hi c) := by unfold Ok; infer_instance

theorem join (x y : ℝ) : ENNReal.ofReal (exp x) ^ 1792 * .ofReal (exp y) ^ 2048 = .ofReal (exp (1792 * x + 2048 * y)) := by
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← exp_nat_mul, ← exp_nat_mul,
    ← exp_add]; rfl
theorem le_term {a : ℝ × ℝ} {α lam x y b : ℝ} (hα : 1 < α) (h1 : .ofReal (exp x) ≤ moment a.1 0 α) (h2 : .ofReal (exp y) ≤ moment a.2 0 α)
    (h : (b * α - lam) * log 2 ≤ 1792 * x + 2048 * y) : 2 ^ (b - lam) ≤ term a α lam := by
  have k : exp (1792 * x + 2048 * y) ≤ (K a α).toReal := (ENNReal.ofReal_le_iff_le_toReal (Proof.K_ne_top a hα)).1 ((join x y).ge.trans (mul_le_mul'
    (pow_le_pow_left' (h1.trans (le_iSup (fun c => moment a.1 c α) 0)) _) (pow_le_pow_left' (h2.trans (le_iSup (fun c => moment a.2 c α) 0)) _)))
  have α0 : 0 < α := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rpow_le_rpow (exp_pos _).le k (by positivity)) (by positivity))
  rw [← rpow_mul zero_le_two, rpow_def_of_pos two_pos, rpow_def_of_pos two_pos, ← exp_mul, ← exp_add, exp_le_exp, mul_one_div, ← sub_le_iff_le_add,
    le_div_iff₀ α0]
  refine le_trans (le_of_eq ?_) h
  field_simp; ring
theorem term_le {a : ℝ × ℝ} {α lam x y b : ℝ} (hα : 1 < α) (h1 : ∀ c, moment a.1 c α ≤ .ofReal (exp x)) (h2 : ∀ c, moment a.2 c α ≤ .ofReal (exp y))
    (h : 1792 * x + 2048 * y ≤ (b * α - lam) * log 2) : term a α lam ≤ 2 ^ (b - lam) := by
  have k : (K a α).toReal ≤ exp (1792 * x + 2048 * y) := ENNReal.toReal_le_of_le_ofReal (exp_pos _).le
    ((mul_le_mul' (pow_le_pow_left' (iSup_le h1) _) (pow_le_pow_left' (iSup_le h2) _)).trans_eq (join x y))
  have α0 : 0 < α := by linarith
  refine (mul_le_mul_of_nonneg_right (rpow_le_rpow ENNReal.toReal_nonneg k (by positivity)) (by positivity)).trans ?_
  rw [← rpow_mul zero_le_two, rpow_def_of_pos two_pos, rpow_def_of_pos two_pos, ← exp_mul, ← exp_add, exp_le_exp, mul_one_div, ← le_sub_iff_add_le,
    div_le_iff₀ α0]
  refine h.trans (le_of_eq ?_)
  field_simp; ring
theorem Ok.loses {a₁ a₂ α lam lo hi : ℚ} {c : Cert} (h : Ok a₁ a₂ α lam lo hi c) {x₁ x₂ β l u v : ℝ} (e : x₁ = a₁ ∧ x₂ = a₂ ∧ β = α ∧ l = lam ∧ u = lo ∧ v = hi) :
    Loses (x₁, x₂) β l u v := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨⟨u1, d1, u2, d2⟩, α1, l1, l2, h1, h2⟩ := h
  have l1 := (Rat.cast_le (K := ℝ)).2 l1; have l2 := (Rat.cast_le (K := ℝ)).2 l2
  have h1 := (Rat.cast_le (K := ℝ)).2 h1; have h2 := (Rat.cast_le (K := ℝ)).2 h2
  simp only [high, low, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_ofScientific] at l1 l2 h1 h2
  exact ⟨le_term (by exact_mod_cast α1) d1.sound d2.sound ((mul_le_mul_of_nonneg_left log_two_lt_d9.le (by linarith)).trans h2),
    term_le (by exact_mod_cast α1) u1.sound u2.sound (h1.trans (mul_le_mul_of_nonneg_left log_two_gt_d9.le (by linarith)))⟩

def certs : List (ℚ × Cert) := [(1.8, (1058927367107234, 126747826685, 126747825842, 7744390115773265, 6579802362726, 6579802101328)),
  (1.9, (719188335582637, 117819284482, 117819284476, 5782455589587673, 7389279178277, 7389279114933)),
  (2.0, (480796164019865, 100079554980, 100079554973, 4249905628536254, 7600932995143, 7600932993241)),
  (2.03, (424775218099424, 93053846024, 93053846016, 3862976359238645, 7488918167733, 7488918166836)),
  (2.1, (316388907957583, 84451277854, 84451277846, 3074596746421273, 7766676637931, 7766676637781)),
  (2.2, (204938428369411, 76420963296, 76420963285, 2189469685765620, 8494216399218, 8494216399197)),
  (2.4, (82007466351471, 50835338025, 50835338005, 1058927367107234, 8282725229557, 8282725229537)),
  (2.55, (39584336274452, 39952155964, 39952155930, 589195033615874, 8652564809458, 8652564809424)),
  (2.7, (18440071779918, 30362838050, 30362837990, 316388907957583, 8742445146262, 8742445146201)),
  (2.9, (6301030250813, 20728629220, 20728629079, 130667460180950, 8723807046935, 8723807046793)),
  (3.1, (2021287581426, 14487839414, 14487839054, 50661872268070, 8905174792500, 8905174792136)),
  (3.3, (608712523040, 9826283544, 9826282564, 18440071779918, 8825581603294, 8825581602310))]
theorem checked : ∀ x ∈ columns, Ok (x.1 + 0.6) x.1 x.2.1 249 x.2.2.1 x.2.2.2 ((certs.lookup x.1).getD 0) := by decide +kernel
theorem table : Table := fun x hx => (checked x hx).loses (by norm_num)
theorem keys : Keys :=
  have h : Ok 2.7 2.03 7.7 249 61.2 61.3 (316388907957583, 51632724479, 51632724472, 3862976359238645, 7488918167733, 7488918166836) ∧
    Ok 3.0 2.55 51 249 9.9 10 (82007466351471, 171414228640, 171414228607, 589195033615874, 8652564809458, 8652564809424) ∧
    Ok 3.6 3.1 596 249 0.86 0.87 (3597069988256, 45878681550, 45878681190, 50661872268070, 8905174792500, 8905174792136) := by decide +kernel
  ⟨h.1.loses (by norm_num), h.2.1.loses (by norm_num), h.2.2.loses (by norm_num)⟩
theorem shape : Shape :=
  have h : Ok 2.7 2.03 5.8 143 45.5 45.6 (316388907957583, 27865240029, 27865240023, 3862976359238645, 4086412786745, 4086412782104) ∧
    Ok 2.7 2.03 2.2 20 14.4 14.5 (316388907957583, 2642655270, 2642655266, 3862976359238645, 393159144705, 393159144449) := by decide +kernel
  ⟨h.1.loses (by norm_num), h.2.loses (by norm_num)⟩

/-- The logarithm of the moment is convex in the order. -/
theorem moment_ge {a c p q α θ x y : ℝ} (p0 : 0 ≤ q) (α0 : 0 ≤ α) (θ0 : 0 < θ) (θ1 : θ < 1) (e : p = θ * q + (1 - θ) * α) (lo : .ofReal (exp x) ≤ moment a c p)
    (hi : moment a c q ≤ .ofReal (exp y)) : .ofReal (exp ((x - θ * y) / (1 - θ))) ≤ moment a c α := by
  have θ2 : 0 < 1 - θ := by linarith
  have h := holder (fun r : Fin 5 => (5 * Ladder.classMass 5 (gauss a c) r.val) ^ q / 5) (fun r => (5 * Ladder.classMass 5 (gauss a c) r.val) ^ α / 5) θ0 θ1
  have one (t : ℝ≥0∞) : (t ^ q / 5) ^ θ * (t ^ α / 5) ^ (1 - θ) = t ^ p / 5 := by
    rw [ENNReal.div_rpow_of_nonneg _ _ θ0.le, ENNReal.div_rpow_of_nonneg _ _ θ2.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.mul_div_mul_comm (by simp) (by simp),
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), ← ENNReal.rpow_add_of_nonneg _ _ θ0.le θ2.le, add_sub_cancel, ENNReal.rpow_one, e, mul_comm q, mul_comm α]
  simp only [one, tsum_fintype] at h
  simp only [div_eq_mul_inv _ (5 : ℝ≥0∞), ← sum_mul] at h
  simp only [← div_eq_mul_inv] at h
  have h := lo.trans (h.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hi θ0.le) _))
  change _ ≤ _ * moment a c α ^ _ at h
  rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, mul_comm, ← ENNReal.div_le_iff (ENNReal.ofReal_pos.2 (exp_pos _)).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_div_of_pos (exp_pos _), ← exp_sub] at h
  have := ENNReal.rpow_le_rpow h (one_div_pos.2 θ2).le
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel θ2.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, mul_one_div, mul_comm y] at this
theorem best : Best := by
  intro α hα
  have h : Holds 2.7 2.03 7.75 (316388907957583, 52355702092, 52355702085, 3862976359238645, 7591356550155, 7591356549255) ∧
    Holds 2.7 2.03 7.76 (316388907957583, 52500897632, 52500897624, 3862976359238645, 7611921959508, 7611921958608) ∧
    Holds 2.7 2.03 7.77 (316388907957583, 52646293175, 52646293167, 3862976359238645, 7632513259543, 7632513258642) := by decide +kernel
  obtain ⟨⟨u1, -, u2, -⟩, ⟨-, d1, -, d2⟩, v1, -, v2, -⟩ := h
  have u1 := u1.sound 0; have u2 := u2.sound 0; have d1 := d1.sound; have d2 := d2.sound; have v1 := v1.sound 0; have v2 := v2.sound 0
  simp only [Rat.cast_ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_ofNat] at u1 u2 d1 d2 v1 v2
  have l1 := log_two_lt_d9; have l2 := log_two_gt_d9
  rcases lt_trichotomy α 7.76 with c | rfl | c
  · have e : (7.76 : ℝ) = (7.76 - α) / (7.77 - α) * 7.77 + (1 - (7.76 - α) / (7.77 - α)) * α := by
      have : (7.77 : ℝ) - α ≠ 0 := by linarith
      field_simp; ring
    have t0 : 0 < (7.76 - α) / (7.77 - α) := div_pos (by linarith) (by linarith)
    have t1 : (7.76 - α) / (7.77 - α) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    refine le_term hα (moment_ge (by norm_num) (by linarith) t0 t1 e d1 v1) (moment_ge (by norm_num) (by linarith) t0 t1 e d2 v2) ?_
    have f (x y : ℝ) : (x - (7.76 - α) / (7.77 - α) * y) / (1 - (7.76 - α) / (7.77 - α)) = x - 100 * (y - x) * (7.76 - α) := by
      have : (7.77 : ℝ) - α ≠ 0 := by linarith
      rw [div_eq_iff (by linarith)]; field_simp; ring
    rw [f, f]; nlinarith
  · exact le_term hα d1 d2 (by nlinarith)
  · have e : (7.76 : ℝ) = (α - 7.76) / (α - 7.75) * 7.75 + (1 - (α - 7.76) / (α - 7.75)) * α := by
      have : α - (7.75 : ℝ) ≠ 0 := by linarith
      field_simp; ring
    have t0 : 0 < (α - 7.76) / (α - 7.75) := div_pos (by linarith) (by linarith)
    have t1 : (α - 7.76) / (α - 7.75) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    refine le_term hα (moment_ge (by norm_num) (by linarith) t0 t1 e d1 u1) (moment_ge (by norm_num) (by linarith) t0 t1 e d2 u2) ?_
    have f (x y : ℝ) : (x - (α - 7.76) / (α - 7.75) * y) / (1 - (α - 7.76) / (α - 7.75)) = x + 100 * (x - y) * (α - 7.76) := by
      have : α - (7.75 : ℝ) ≠ 0 := by linarith
      rw [div_eq_iff (by linarith)]; field_simp; ring
    rw [f, f]; nlinarith
end Ml87.Pingo.Lift.Size
