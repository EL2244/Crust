import Ml87.Glaze.Centred.Game.Proof.Figures.OneCheater
import Ml87.Glaze.Centred.Game.Proof.Figures.Tables
import Ml87.Glaze.Centred.Game.Proof.Premises.Rows
-- A copy of `Glaze.Centred.Game.Proof.Figures.Covered` at the constants of ML-DSA-87.
/-! # The cheaters' totals lie below the covering measure -/
noncomputable section
namespace Glaze.Game.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical Function JointTest
open Finset hiding image
open scoped ENNReal NNReal RealInnerProductSpace
variable {ρ : Row} {R : Rotation}

/-- The integer vector that the relation pairs with the rotated direction. -/
def keyOf (ρ : Row) (x : Entry) (c : Chal) : Fin 257 → ℤ :=
  Fin.snoc (α := fun _ => ℤ) (polyMul (selfAdjoint x.κ) c) (x.room ρ c).sqrt
theorem keyOf_sq (x : Entry) (c : Chal) (h : 0 ≤ x.room ρ c) : ∑ i, keyOf ρ x c i ^ 2 ≤ ρ.b ^ 2 := by
  have s : (x.room ρ c).sqrt ^ 2 ≤ x.room ρ c := by
    have := Int.ofNat_le.2 (Nat.sqrt_le' (x.room ρ c).toNat)
    rwa [Nat.cast_pow, Int.toNat_of_nonneg h] at this
  have e : ∑ i, keyOf ρ x c i ^ 2 = ∑ t, polyMul (selfAdjoint x.κ) c t ^ 2 + (x.room ρ c).sqrt ^ 2 := by
    rw [Fin.sum_univ_castSucc (n := 256)]
    simp only [keyOf, Fin.snoc_castSucc, Fin.snoc_last]
  rw [e]
  unfold Entry.room at s ⊢
  linarith
/-- Key and direction on the real scale, with the sign of the side. -/
def keyVec (ρ : Row) (σ : ℤ) (x : Entry) (c : Chal) : Vec 257 := WithLp.toLp 2 fun i => -σ * keyOf ρ x c i / ρ.scale
def dirVec (x : Entry) : Vec 257 := WithLp.toLp 2 fun t => x.a t / 2 ^ 12
theorem norm_mul_le (h : ρ ∈ rows) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (x : Entry) (c : Chal) (h1 : ∑ t, x.a t ^ 2 ≤ 4101 ^ 2)
    (h2 : 0 ≤ x.room ρ c) : ‖keyVec ρ σ x c‖ * ‖dirVec x‖ ≤ 4101 / 4096 * ρ.B := by
  have s := (Prem.rowFacts h).scale
  have B := (Prem.rowFacts h).B.1
  have k : ‖keyVec ρ σ x c‖ ≤ ρ.B := by
    refine (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 ?_
    have : ((∑ i, keyOf ρ x c i ^ 2 : ℤ) : ℝ) ≤ (ρ.b ^ 2 : ℤ) := Int.cast_le.2 (keyOf_sq x c h2)
    have σ2 : (σ : ℝ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    push_cast at this
    simp only [EuclideanSpace.real_norm_sq_eq, keyVec, Row.B, div_pow, mul_pow, neg_sq, σ2, one_mul, ← sum_div]
    gcongr
  have a : ‖dirVec x‖ ≤ 4101 / 4096 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    have : ((∑ t, x.a t ^ 2 : ℤ) : ℝ) ≤ (4101 ^ 2 : ℤ) := Int.cast_le.2 h1
    push_cast at this
    simp only [EuclideanSpace.real_norm_sq_eq, dirVec, div_pow, ← sum_div]
    linarith
  rw [mul_comm]
  gcongr
/-- The inner product of the relation is the one with the computed matrix, plus the errors of the last rounding. -/
theorem split (σ : ℤ) (x : Entry) (c : Chal) (w : Twist R) :
    ⟪keyVec ρ σ x c, R.mean w.word (dirVec x)⟫ +
      ∑ i, ∑ t, keyVec ρ σ x c i * dirVec x t / 2 ^ 14 * slip (2 ^ 26) (R.computed w.word i t) (w.coins i t) =
    -σ * (∑ i, keyOf ρ x c i * ∑ t, w.rounded i t * x.a t : ℤ) / (2 ^ 26 * ρ.scale) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Rotation.mean, keyVec, dirVec, slip, Twist.rounded, Int.cast_sum,
    Int.cast_mul, mul_sum, sum_mul, sum_div, ← sum_add_distrib, Nat.cast_pow, Nat.cast_ofNat]
  refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
  ring

/-- A cheater's score at the radius r, short of the slack. -/
def scoreOf (ρ : Row) (c : Chal) (e : Option Entry) (w : Twist R) (r : ℕ → ℤ) : ℤ :=
  e.elim 0 fun x => -ρ.half - ρ.m₀ * r (x.shell w) * x.top ρ w c
/-- A cheater's extreme score on one side, in nats and short of half the square of B. -/
def side (ρ : Row) (c : Chal) (σ : ℤ) (e : Option Entry) (w : Twist R) : ℝ :=
  (max (σ * scoreOf ρ c e w lowEnd) (σ * scoreOf ρ c e w highEnd) + slack : ℤ) * unit + σ * (ρ.B ^ 2 / 2)
theorem score_le (h : ρ ∈ rows) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (S r : ℤ) (r0 : 0 ≤ r) (r1 : r ≤ 24163) :
    (σ * (-ρ.half - ρ.m₀ * r * ((S + 265720) / 9 ^ 6)) + slack : ℤ) * unit + σ * (ρ.B ^ 2 / 2) ≤
      0.0036003 + r / 1024 * (-σ * S / (2 ^ 26 * ρ.scale)) := by
  obtain ⟨-, -, -, ⟨m1, m2⟩, -⟩ := Prem.rows_nat ρ h
  have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  have m1 : (1 : ℝ) ≤ ρ.m₀ := by exact_mod_cast m1
  have m2 : (ρ.m₀ : ℝ) ≤ 12 := by exact_mod_cast m2
  have r0 : (0 : ℝ) ≤ r := by exact_mod_cast r0
  have r1 : (r : ℝ) ≤ 24163 := by exact_mod_cast r1
  have u0 : 0 < unit := by unfold unit; positivity
  have u1 : 2141595939 * unit ≤ 0.0036003 := by unfold unit; linarith
  have n1 : (S : ℝ) / 9 ^ 6 - ((S + 265720) / 9 ^ 6 : ℤ) ≤ 1 / 2 := by
    have : (S : ℝ) ≤ 531441 * ((S + 265720) / 9 ^ 6 : ℤ) + 265720 := by exact_mod_cast (by omega : S ≤ 531441 * ((S + 265720) / 9 ^ 6) + 265720)
    linarith
  have n2 : (((S + 265720) / 9 ^ 6 : ℤ) : ℝ) - S / 9 ^ 6 ≤ 1 / 2 := by
    have : 531441 * (((S + 265720) / 9 ^ 6 : ℤ) : ℝ) ≤ S + 265720 := by exact_mod_cast (by omega : 531441 * ((S + 265720) / 9 ^ 6) ≤ S + 265720)
    linarith
  have half : |ρ.B ^ 2 / 2 - ρ.half * unit| ≤ unit / 2 := by
    have := mul_le_mul_of_nonneg_right (abs_sub_round (ρ.B ^ 2 / 2 / unit)) u0.le
    rw [← abs_of_pos u0, ← abs_mul, abs_of_pos u0, sub_mul, div_mul_cancel₀ _ u0.ne'] at this
    exact this.trans_eq (by ring)
  have e : r / 1024 * (-σ * S / (2 ^ 26 * ρ.scale)) = -σ * (ρ.m₀ * r * unit * (S / 9 ^ 6)) := by
    rw [Row.scale, unit]
    field_simp
    ring
  have p0 : 0 ≤ ρ.m₀ * r * unit := by positivity
  have p1 : ρ.m₀ * r * unit ≤ 12 * 24163 * unit := by gcongr
  have q1 := mul_le_mul_of_nonneg_left n1 p0
  have q2 := mul_le_mul_of_nonneg_left n2 p0
  obtain ⟨h1, h2⟩ := abs_le.1 half
  rw [e]
  generalize (S + 265720) / 9 ^ 6 = n at *
  rcases hσ with rfl | rfl <;> (simp only [slack]; push_cast; linarith)
theorem side_below (hT : Tables) (hR : R.NearHaar) (h : ρ ∈ rows) {b : ℝ} (hb : 4101 / 4096 * ρ.B ≤ b) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (x : Entry) (c : Chal) (h1 : ∑ t, x.a t ^ 2 ≤ 4101 ^ 2) (h2 : 0 ≤ x.room ρ c) :
    Below Tame R.twist (side ρ c σ (some x)) (cover b) := fun F hF => by
  refine (mean_mono _ fun w _ => hF.le ?_).trans
    (one_real hR (keyVec ρ σ x c) (dirVec x) ((norm_mul_le h hσ x c h1 h2).trans hb) x.j x.j' F hF)
  have s := shell_lt (x.j + w.shift) (x.j' + w.shift')
  obtain ⟨t1, t2⟩ := hT _ s
  obtain ⟨-, e2, e3, -⟩ := ends s
  have b2 : (highTable.getD (shell (x.j + w.shift) (x.j' + w.shift')) 0 : ℤ) ≤ 24163 := by
    unfold hi at e3
    exact_mod_cast (by linarith : (highTable.getD (shell (x.j + w.shift) (x.j' + w.shift')) 0 : ℝ) ≤ 24163)
  have b1 : (lowTable.getD (shell (x.j + w.shift) (x.j' + w.shift')) 0 : ℤ) ≤ 24163 := by
    unfold lo hi at *
    exact_mod_cast (by linarith : (lowTable.getD (shell (x.j + w.shift) (x.j' + w.shift')) 0 : ℝ) ≤ 24163)
  have a1 := score_le h hσ (∑ i, keyOf ρ x c i * ∑ t, w.rounded i t * x.a t) _ (Nat.cast_nonneg _) b1
  have a2 := score_le h hσ (∑ i, keyOf ρ x c i * ∑ t, w.rounded i t * x.a t) _ (Nat.cast_nonneg _) b2
  rw [split, excess_max e2, side]
  simp only [scoreOf, Option.elim, Entry.shell, t1, t2]
  rw [max_def]
  split_ifs
  · exact a2.trans (add_le_add le_rfl (le_max_right ..))
  · exact a1.trans (add_le_add le_rfl (le_max_left ..))

/-- The sum of n independent values with the measure μ. -/
def power (μ : Measure ℝ) (n : ℕ) : Measure ℝ := (Measure.pi fun _ : Fin n => μ).map fun y => ∑ i, y i
theorem power_zero (μ : Measure ℝ) : power μ 0 = .dirac 0 := by
  rw [power, Measure.pi_of_empty, Measure.map_dirac' (by fun_prop), Fin.sum_univ_zero]
theorem power_succ (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) : power μ (n + 1) = μ.conv (power μ n) := by
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).map_eq
  rw [Measure.conv, power, power, ← Measure.map_id (μ := μ), Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, ← e,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  exact congrArg (Measure.map · _) (funext fun y => Fin.sum_univ_succ y)
theorem sides (hT : Tables) (hR : R.NearHaar) (h : ρ ∈ rows) {b : ℝ} (hb : 4101 / 4096 * ρ.B ≤ b) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (C : Finset (Party ρ)) (e : Party ρ → Option Entry) (c : Chal) {F : ℝ → ℝ} (hF : Tame F) :
    mean (tossed ρ R) (fun ω => ind (Provable C e ω c) * .ofReal (F (∑ l ∈ C, side ρ c σ (e l) (ω l)))) ≤
      ∫⁻ y, .ofReal (F (∑ i, y i)) ∂Measure.pi fun _ : Fin #C => cover b := by
  by_cases p : ∃ ω : Party ρ → Twist R, Provable C e ω c
  swap
  · exact (mean_le _ fun ω _ => by rw [ind_neg fun q => p ⟨ω, q⟩, zero_mul]).trans zero_le
  obtain ⟨ω₀, p⟩ := p
  have : ∀ n, SFinite (power (cover b) n) := fun n => by unfold power; infer_instance
  refine (mean_mono _ fun ω _ => mul_le_of_le_one_left' (ind_le_one _)).trans
    ((below_sum Tame.shift Tame.meas (redraws_indep _) (fun l => side ρ c σ (e l)) (fun _ => cover b) (fun s => power (cover b) #s)
      (power_zero _) (fun i s hi => by rw [card_insert_of_notMem hi, power_succ]) C (fun l hl => ?_) F hF).trans_eq
      (lintegral_map hF.meas.ennreal_ofReal (by fun_prop)))
  obtain ⟨x, hx, q⟩ := p l hl
  rw [Option.mem_def.1 hx]
  exact side_below hT hR h hb hσ x c q.2.2.1 q.2.2.2.1
/-- **Lemma 3**, from the printed ends. -/
theorem covered_of (hT : Tables) : Covered := by
  intro R hR ρ h b hb C e c F hF
  refine ⟨le_of_eq_of_le (mean_congr _ fun ω _ => ?_) (sides hT hR h hb (.inl rfl) C e c hF),
    le_of_eq_of_le (mean_congr _ fun ω _ => ?_) (sides hT hR h hb (.inr rfl) C e c hF)⟩
  · congr 3
    simp only [side, most, sum_add_distrib, sum_const, nsmul_eq_mul, one_mul, Int.cast_one, ← sum_mul, ← Int.cast_sum]
    rfl
  · congr 3
    have m (l) : max (-1 * scoreOf ρ c (e l) (ω l) lowEnd) (-1 * scoreOf ρ c (e l) (ω l) highEnd) + slack =
        -(min (scoreAt e ω c l lowEnd) (scoreAt e ω c l highEnd) - slack) := by
      rw [neg_one_mul, neg_one_mul, max_neg_neg, neg_sub', sub_neg_eq_add]
      rfl
    simp only [side, m]
    rw [least, sum_add_distrib, sum_const, ← sum_mul, ← Int.cast_sum, sum_neg_distrib]
    push_cast
    rw [nsmul_eq_mul]
    ring
/-- **Lemma 3.** -/
theorem covered : Covered := covered_of tables

end Glaze.Game.Qty
