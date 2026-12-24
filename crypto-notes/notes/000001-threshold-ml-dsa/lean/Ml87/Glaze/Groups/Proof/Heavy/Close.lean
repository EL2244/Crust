import Ml87.Glaze.Groups.Statement.Heavy
import Ml87.Glaze.Centred.Game.Proof.Heavy.Close
import Ml87.Glaze.Centred.Game.Proof.Figures.FailsMgf
import Ml87.Glaze.Groups.Proof.Ripple.Lines
import Ml87.Glaze.Groups.Proof.Check.Meet
-- A copy of `Ml87.Glaze.Joined.Proof.Heavy.Close` for keys on small groups.
/-! # The rounding of the matrix rarely takes a score past its bound -/
noncomputable section
namespace Glaze.Game.Joined.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
open Pingo.Squares (err)
variable {L : Line}

/-- What the toss does not change in the range of an entry. -/
def Sized (L : Line) (c : Chal) (x : Entry) : Prop := 1 ≤ x.d ∧ ∑ t, x.a t ^ 2 ≤ x.d ^ 2 * 4101 ^ 2 ∧ 0 ≤ x.room L c
def keyOf (L : Line) (x : Entry) (c : Chal) : Fin 257 → ℤ := Fin.snoc (α := fun _ => ℤ) (polyMul (selfAdjoint x.κ) c) (x.room L c).sqrt
theorem keyOf_sq (x : Entry) (c : Chal) (h : 0 ≤ x.room L c) : ∑ i, keyOf L x c i ^ 2 ≤ L.b ^ 2 := by
  have s : (x.room L c).sqrt ^ 2 ≤ x.room L c := by
    have := Int.ofNat_le.2 (Nat.sqrt_le' (x.room L c).toNat)
    rwa [Nat.cast_pow, Int.toNat_of_nonneg h] at this
  have e : ∑ i, keyOf L x c i ^ 2 = ∑ t, polyMul (selfAdjoint x.κ) c t ^ 2 + (x.room L c).sqrt ^ 2 := by
    rw [Fin.sum_univ_castSucc (n := 256)]
    simp only [keyOf, Fin.snoc_castSucc, Fin.snoc_last]
  rw [e]
  unfold Entry.room at s ⊢
  linarith
theorem norm_mul_le (h : L ∈ lines) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {x : Entry} {c : Chal} (hx : Sized L c x) : ‖padded L c σ x‖ * ‖dir x‖ ≤ 4101 / 4096 * L.B := by
  have s := (Rip.lineFacts h).scale
  have B := (Rip.lineFacts h).B.1
  have k : ‖padded L c σ x‖ ≤ L.B := by
    refine (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 ?_
    have : ((∑ i, keyOf L x c i ^ 2 : ℤ) : ℝ) ≤ (L.b ^ 2 : ℤ) := Int.cast_le.2 (keyOf_sq x c hx.2.2)
    have σ2 : (σ : ℝ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    push_cast at this
    simp only [EuclideanSpace.real_norm_sq_eq, padded, Line.B, div_pow, mul_pow, neg_sq, σ2, one_mul, ← sum_div]
    gcongr
    exact this
  have a : ‖dir x‖ ≤ 4101 / 4096 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    have : ((∑ t, x.a t ^ 2 : ℤ) : ℝ) ≤ (x.d ^ 2 * 4101 ^ 2 : ℤ) := Int.cast_le.2 hx.2.1
    have d : (0 : ℝ) < x.d := by exact_mod_cast hx.1
    push_cast at this
    simp only [EuclideanSpace.real_norm_sq_eq, dir, div_pow, ← sum_div]
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [mul_comm]
  gcongr
/-- The inner product of the relation is the one with the computed matrix, plus the errors of the last rounding. -/
theorem split (σ : ℤ) (x : Entry) (c : Chal) (w : Twist .spec) :
    ⟪padded L c σ x, Rotation.spec.mean w.1.word (dir x)⟫ +
      ∑ i, ∑ t, padded L c σ x i * dir x t / 2 ^ 13 * err (2 ^ 27) (Rotation.spec.computed w.1.word i t) (w.1.coins i t) =
    -σ * (∑ i, keyOf L x c i * ∑ t, w.1.rounded i t * x.a t : ℤ) / (2 ^ 25 * x.d * L.scale) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Rotation.mean, padded, keyOf, dir, err, Turn.rounded, Int.cast_sum,
    Int.cast_mul, mul_sum, sum_mul, sum_div, ← sum_add_distrib, Nat.cast_pow, Nat.cast_ofNat]
  refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
  ring
theorem score_le (h : L ∈ lines) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (S r : ℤ) {d : ℕ} (d1 : 1 ≤ d) (r0 : 0 ≤ r) (r1 : r ≤ 24163) :
    (σ * (L.C - L.m₀ * r * ((S + 2 ^ 19 * d) / (2 ^ 20 * d)) - L.m₁ * r ^ 2) : ℤ) * unit ≤
      σ * L.Ct + 2 / 10 ^ 6 + (r / 2 ^ 10 * (-σ * S / (2 ^ 25 * d * L.scale)) - σ * L.t * (r / 2 ^ 10) ^ 2 / 2) := by
  obtain ⟨-, -, ⟨m1, m2⟩, -⟩ := Rip.lines_nat L h
  have l1 := log_two_gt_d9
  have m1 : (11 : ℝ) ≤ L.m₀ := by exact_mod_cast m1
  have m2 : (L.m₀ : ℝ) ≤ 45 := by exact_mod_cast m2
  have r0 : (0 : ℝ) ≤ r := by exact_mod_cast r0
  have r1 : (r : ℝ) ≤ 24163 := by exact_mod_cast r1
  have d0 : (0 : ℤ) < 2 ^ 20 * d := by positivity
  have d2 : (0 : ℝ) < d := by exact_mod_cast d1
  obtain ⟨u0, u1⟩ := Qty.unit_mem
  have q := Int.mul_ediv_add_emod (S + 2 ^ 19 * d) (2 ^ 20 * d)
  have q0 := Int.emod_nonneg (S + 2 ^ 19 * d) d0.ne'
  have q1 := Int.emod_lt_of_pos (S + 2 ^ 19 * d) d0
  generalize (S + 2 ^ 19 * d) / (2 ^ 20 * d) = n at *
  have n1 : (S : ℝ) / (2 ^ 20 * d) - n ≤ 1 / 2 := by
    have : (S : ℝ) ≤ 2 ^ 20 * d * n + 2 ^ 19 * d := by exact_mod_cast (by linarith : S ≤ 2 ^ 20 * d * n + 2 ^ 19 * d)
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
  have n2 : (n : ℝ) - S / (2 ^ 20 * d) ≤ 1 / 2 := by
    have : 2 ^ 20 * d * (n : ℝ) ≤ S + 2 ^ 19 * d := by exact_mod_cast (by linarith : 2 ^ 20 * d * n ≤ S + 2 ^ 19 * d)
    rw [sub_le_comm, le_div_iff₀ (by positivity)]; linarith
  obtain ⟨h1, h2⟩ := Qty.Honest.units_near L.Ct
  have e : r / 2 ^ 10 * (-σ * S / (2 ^ 25 * d * L.scale)) = -σ * (L.m₀ * r * unit * (S / (2 ^ 20 * d))) := by
    rw [Line.scale, unit]
    field_simp
    ring
  have p0 : 0 ≤ L.m₀ * r * unit := by positivity
  have p1 : L.m₀ * r * unit ≤ 45 * 24163 * unit := by gcongr
  have q1 := mul_le_mul_of_nonneg_left n1 p0
  have q2 := mul_le_mul_of_nonneg_left n2 p0
  rw [e, Line.t, Line.C]
  rcases hσ with rfl | rfl <;> push_cast <;> linarith
/-- The part of the bound that reads the shell. -/
def peak (τ t l h ξ : ℝ) : ℝ := max (l * ξ - τ * l ^ 2 / 2) (h * ξ - τ * h ^ 2 / 2) + t * (h - l) ^ 2 / 8
theorem le_peak {τ t l h r : ℝ} (a : τ ≤ t) (t0 : 0 ≤ t) (lr : l ≤ r) (rh : r ≤ h) (ξ : ℝ) : r * ξ - τ * r ^ 2 / 2 ≤ peak τ t l h ξ := by
  have a1 := le_max_left (l * ξ - τ * l ^ 2 / 2) (h * ξ - τ * h ^ 2 / 2)
  have a2 := le_max_right (l * ξ - τ * l ^ 2 / 2) (h * ξ - τ * h ^ 2 / 2)
  rw [peak]
  generalize max (l * ξ - τ * l ^ 2 / 2) (h * ξ - τ * h ^ 2 / 2) = M at *
  rcases (lr.trans rh).eq_or_lt with rfl | c
  · obtain rfl := le_antisymm lr rh
    simpa using a1
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 c)
  have b1 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 rh)
  have b2 := mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 lr)
  have p : 0 ≤ (r - l) * (h - r) := mul_nonneg (sub_nonneg.2 lr) (sub_nonneg.2 rh)
  have b3 : τ * ((r - l) * (h - r)) ≤ t * ((h - l) ^ 2 / 4) :=
    (mul_le_mul_of_nonneg_right a p).trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (h + l - 2 * r)]) t0)
  have b4 := mul_le_mul_of_nonneg_left b3 (sub_pos.2 c).le
  linarith
theorem peak_add {τ t l h ξ ξ' d : ℝ} (l0 : 0 ≤ l) (lh : l ≤ h) (d0 : 0 ≤ d) (e : ξ' ≤ ξ + d) : peak τ t l h ξ' ≤ peak τ t l h ξ + h * d := by
  have a := mul_le_mul_of_nonneg_left e l0
  have b := mul_le_mul_of_nonneg_left e (l0.trans lh)
  have c := mul_le_mul_of_nonneg_right lh d0
  have a1 := le_max_left (l * ξ - τ * l ^ 2 / 2) (h * ξ - τ * h ^ 2 / 2)
  have a2 := le_max_right (l * ξ - τ * l ^ 2 / 2) (h * ξ - τ * h ^ 2 / 2)
  rw [peak, peak, add_right_comm]
  exact add_le_add_left (max_le (by linarith) (by linarith)) _
theorem ends_int {s : ℕ} (hs : s < 63) : 0 ≤ lowEnd s ∧ lowEnd s ≤ highEnd s ∧ highEnd s ≤ 24163 := by
  obtain ⟨t1, t2⟩ := Qty.tables _ hs
  obtain ⟨a, b⟩ := (by decide +kernel : ∀ s < 63, lowTable.getD s 0 ≤ highTable.getD s 0 ∧ highTable.getD s 0 ≤ 24163) s hs
  rw [t1, t2]; omega
/-- The extreme score is taken at a radius of the shell. -/
theorem utmost_at (c : Chal) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (x : Entry) (w : Twist .spec) :
    ∃ r ∈ Set.Icc (lowEnd (x.shell w)) (highEnd (x.shell w)), utmost L c σ x w = σ * x.score L w c r + L.slack := by
  have ne : (x.score L w c '' Set.Icc (lowEnd (x.shell w)) (highEnd (x.shell w))).Nonempty := (Set.nonempty_Icc.2 (ends_int (Qty.shell_lt ..)).2.1).image _
  have fin := (Set.finite_Icc (lowEnd (x.shell w)) (highEnd (x.shell w))).image (x.score L w c)
  rcases hσ with rfl | rfl
  · obtain ⟨r, hr, e⟩ := ne.csSup_mem fin
    exact ⟨r, hr, by rw [utmost, if_pos rfl, ← e, one_mul]⟩
  · obtain ⟨r, hr, e⟩ := ne.csInf_mem fin
    exact ⟨r, hr, by rw [utmost, if_neg (by norm_num), ← e, neg_one_mul]⟩
theorem boundAt_eq (σ : ℤ) (x : Entry) (j : Shifts) (ξ : ℝ) : boundAt L σ x j ξ = peak (σ * L.t) L.t (lowEnd (shell (x.j + j.1) (x.j' + j.2)) / 2 ^ 10)
    (highEnd (shell (x.j + j.1) (x.j' + j.2)) / 2 ^ 10) ξ + σ * L.Ct + L.slack * unit + 2 / 10 ^ 6 + L.B / 12 := rfl
theorem utmost_le (h : L ∈ lines) (c : Chal) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {x : Entry} (d1 : 1 ≤ x.d) (w : Twist .spec) :
    utmost L c σ x w * unit + L.B / 12 ≤ boundAt L σ x w.2 (⟪padded L c σ x, Rotation.spec.mean w.1.word (dir x)⟫ +
      ∑ i, ∑ t, padded L c σ x i * dir x t / 2 ^ 13 * err (2 ^ 27) (Rotation.spec.computed w.1.word i t) (w.1.coins i t)) := by
  obtain ⟨r, ⟨r0, r1⟩, e⟩ := utmost_at (L := L) c hσ x w
  obtain ⟨e0, -, e1⟩ := ends_int (s := x.shell w) (Qty.shell_lt ..)
  have t0 := Check.t_nonneg L
  have a := score_le h hσ (∑ i, keyOf L x c i * ∑ t, w.1.rounded i t * x.a t) r d1 (e0.trans r0) (r1.trans e1)
  have b := le_peak (τ := σ * L.t) (l := lowEnd (x.shell w) / 2 ^ 10) (h := highEnd (x.shell w) / 2 ^ 10) (r := r / 2 ^ 10)
    (by rcases hσ with rfl | rfl <;> push_cast <;> linarith) t0 (by gcongr) (by gcongr)
    (-σ * (∑ i, keyOf L x c i * ∑ t, w.1.rounded i t * x.a t : ℤ) / (2 ^ 25 * x.d * L.scale))
  rw [split, boundAt_eq, e, Int.cast_add, add_mul]
  have a : ((σ * x.score L w c r : ℤ) : ℝ) * unit ≤ _ := a
  simp only [Entry.shell] at b
  exact add_le_add_left (by linarith) _

theorem slips (h : L ∈ lines) (c : Chal) {σ : ℤ} {s : ℝ} {x : Entry} (hσ : σ = 1 ∨ σ = -1) (t0 : 0 ≤ s) (t1 : s ≤ 110) (hx : Sized L c x)
    (ω : Rotation.spec.Word) (j : Shifts) (ξ : ℝ) (hξ : |⟪padded L c σ x, Rotation.spec.mean ω (dir x)⟫ - ξ| ≤ 2.2 / 10 ^ 3 * (‖padded L c σ x‖ * ‖dir x‖)) :
    mean (Common.unif (Fin 257 → Fin 257 → Fin (2 ^ 27)))
      (fun k => .ofReal (exp (s * (utmost L c σ x (⟨ω, k⟩, j) * unit - boundAt L σ x j ξ))) - 1) ≤ 2⁻¹ ^ 215 := by
  obtain ⟨B0, B1⟩ := (Rip.lineFacts h).B
  have β := norm_mul_le h hσ hx
  have B : 0 < L.B := by linarith
  have weights : ∑ i, ∑ t, (10 ^ 4 / L.B * 23.6 * (padded L c σ x i * dir x t / 2 ^ 13)) ^ 2 ≤ (10 ^ 4 / L.B * 23.6) ^ 2 * (4101 / 4096 * L.B / 2 ^ 13) ^ 2 := by
    simp only [mul_pow (10 ^ 4 / L.B * 23.6), div_pow _ (2 ^ 13 : ℝ), mul_pow (padded L c σ x _), ← sum_div, ← mul_sum, ← sum_mul, ← EuclideanSpace.real_norm_sq_eq]
    rw [← mul_pow ‖_‖]
    gcongr
  have coins := mul_le_mul_left (Qty.Gap.mean_coins (N := 2 ^ 27) (Rotation.spec.computed ω) fun i t => 10 ^ 4 / L.B * 23.6 * (padded L c σ x i * dir x t / 2 ^ 13)) (.ofReal (exp (-313)))
  rw [← mean_mul_const] at coins
  refine (mean_mono _ fun k _ => ?_).trans (coins.trans ?_)
  · have u := utmost_le h c hσ hx.1 (⟨ω, k⟩, j)
    obtain ⟨e0, e1, e2⟩ := ends_int (Qty.shell_lt (x.j + j.1) (x.j' + j.2))
    simp only [mul_assoc (10 ^ 4 / L.B * 23.6), ← mul_sum]
    generalize ∑ i, ∑ t, padded L c σ x i * dir x t / 2 ^ 13 * err (2 ^ 27) (Rotation.spec.computed ω i t) (k i t) = y at u ⊢
    have d : 0 ≤ 2.2 / 10 ^ 3 * (4101 / 4096 * L.B) + max y 0 := by positivity
    have e2 : (highEnd (shell (x.j + j.1) (x.j' + j.2)) / 2 ^ 10 : ℝ) ≤ 23.6 := by
      have : (highEnd (shell (x.j + j.1) (x.j' + j.2)) : ℝ) ≤ 24163 := by exact_mod_cast e2
      linarith
    have m := peak_add (τ := σ * L.t) (t := L.t) (l := lowEnd (shell (x.j + j.1) (x.j' + j.2)) / 2 ^ 10) (h := highEnd (shell (x.j + j.1) (x.j' + j.2)) / 2 ^ 10)
      (by positivity) (by gcongr) d (show ⟪padded L c σ x, Rotation.spec.mean ω (dir x)⟫ + y ≤
        ξ + (2.2 / 10 ^ 3 * (4101 / 4096 * L.B) + max y 0) by linarith [(abs_le.1 hξ).2, le_max_left y 0])
    have z : utmost L c σ x (⟨ω, k⟩, j) * unit - boundAt L σ x j ξ ≤ 23.6 * max y 0 - 0.0313 * L.B := by
      have := mul_le_mul_of_nonneg_right e2 d
      rw [boundAt_eq] at u ⊢; linarith
    generalize utmost L c σ x (⟨ω, k⟩, j) * unit - boundAt L σ x j ξ = E at z
    rcases le_total E 0 with n | p
    · exact (tsub_eq_zero_of_le (ENNReal.ofReal_le_one.2 (exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos t0 n)))).trans_le zero_le
    have y0 : 0 ≤ y := by
      by_contra n
      rw [max_eq_right (not_le.1 n).le] at z
      linarith
    rw [max_eq_left y0] at z
    have ts : s ≤ 10 ^ 4 / L.B := by rw [le_div_iff₀ B]; nlinarith
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    refine tsub_le_self.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ((mul_le_mul ts z p (by positivity)).trans_eq ?_)))
    field_simp; ring
  · have e : (10 ^ 4 / L.B * 23.6) ^ 2 * (4101 / 4096 * L.B / 2 ^ 13) ^ 2 / 8 + -313 ≤ 215 * -log 2 := by
      rw [← mul_pow, show 10 ^ 4 / L.B * 23.6 * (4101 / 4096 * L.B / 2 ^ 13) = 10 ^ 4 * 23.6 * (4101 / 4096) / 2 ^ 13 by field_simp]
      linarith [log_two_lt_d9]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    refine (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (le_trans (by linarith) e))).trans_eq ?_
    rw [show (215 : ℝ) = (215 : ℕ) by norm_num, exp_nat_mul, exp_neg, exp_log two_pos, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end Glaze.Game.Joined.Heavy
