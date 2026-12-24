import CorrelatedParts.Proof.Tables.Whole
import CorrelatedParts.Proof.Rows
/-! # From the checks of a row to its figures and its loss -/
noncomputable section
namespace CorrelatedParts.Tables
open Finset Real MomentMatching RoomLocal.Tables.Proof
open AllLive (εs es)
open scoped ENNReal

def base (r : Row) (plo phi var : ℕ) : Base := ⟨r.V, r.bnd, r.m, r.tab, plo, phi, var⟩
def room (r : Row) : ℚ := r.lost / 100 - 128 + (1 - 1 / 2 ^ 14) * (1 - 1 / r.α) * 128
/-- `ln (1/p)` at the slope `s`. -/
def cost (r : Row) (s : ℚ) : ℚ := r.bnd / 10 ^ 4 * s + (r.bnd / 10 ^ 4) ^ 2 / 2
/-- The printed figures against the bounds of the base and the bound `x / 2¹²⁸` on `Ξ`. -/
def printedOk (r : Row) (b : Base) (jobs : List Job) (x : ℕ) : Bool := let qa : ℚ := 2 ^ 64 * r.K
  let lo := cost r (r.slope / 100 - 0.0051); let hi := cost r (r.slope / 100 + 0.0051)
  jobs.map (·.g) = List.range' r.h (r.N - r.h + 1) ∧ r.h ≤ r.N ∧ 0 ≤ lo ∧ lo ≤ 1 ∧ 0 ≤ hi ∧ b.phi ≤ S1 * ∑ l ∈ range 6, (-lo) ^ l / l.factorial ∧
  S1 ≤ b.plo * ∑ l ∈ range 6, hi ^ l / l.factorial ∧ 1 ≤ r.xi ∧ x ^ 20 * 2 ^ (2 * r.xi - 1) ≤ 2 ^ 2560 ∧ 0 ≤ room r ∧ 0.029559 + 0.04 +
    (1 - 1 / 2 ^ 14) * ((2 * 2 ^ 64 * (x / 2 ^ 128) + r.N * qa * (1 / 2 ^ 90)) / r.α + (1 - 1 / r.α) * ((r.N + 2) * qa / 2 ^ 108 + (1 / 2 ^ 14 + 1 / 2 ^ 101))) ≤
    room r * 0.6931471803
/-- What the two claims ask of a row. -/
def Holds (r : Row) : Prop := |(log (1 / r.live.p) - r.live.B ^ 2 / 2) / r.live.B - r.slope / 100| ≤ 0.0051 ∧ ∃ ξ : ℝ, 0 ≤ ξ ∧ ξ ≤ 2 ^ (-(r.xi : ℝ) / 10 + 0.05) ∧
  ∀ g ∈ Icc r.h r.N, (∃ F : Figures r g r.α, F.release ≤ .ofReal ξ ∧ F.bit ≤ 1 / 2 ^ 90) ∧
    r.carried g ξ (1 / 2 ^ 90) (1 / 2 ^ 128) ≤ 2 ^ (r.lost / 100 : ℝ) / 2 ^ 128

theorem carried_le (r : Row) {g : ℕ} (hg : g ≤ r.N) {x : ℝ} (a2 : 2 ≤ r.α) (hs : r.Λs ≤ 0.04) (he : Λemb r.N r.h r.common r.own < 1 / 2 ^ 101)
    (h0 : (0 : ℝ) ≤ room r) (h : 0.029559 + 0.04 + (1 - 1 / 2 ^ 14) * ((2 * 2 ^ 64 * x + r.N * r.qa * (1 / 2 ^ 90)) / r.α +
      (1 - 1 / r.α) * ((r.N + 2) * r.qa / 2 ^ 108 + (1 / 2 ^ 14 + 1 / 2 ^ 101))) ≤ room r * 0.6931471803) :
    r.carried g x (1 / 2 ^ 90) (1 / 2 ^ 128) ≤ 2 ^ (r.lost / 100 : ℝ) / 2 ^ 128 := by
  have q0 : 0 ≤ r.qa := by unfold Row.qa; positivity
  have a : (2 : ℝ) ≤ r.α := by exact_mod_cast a2
  have a1 : (0 : ℝ) ≤ 1 - 1 / r.α := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have c1 : (1.03 : ℝ) ≤ exp 0.029559 := le_trans (by simp [sum_range_succ, Nat.factorial]; norm_num) (sum_le_exp_of_nonneg (by norm_num) 4)
  have c2 : es ^ ((r.N + 2) * r.qa) ≤ exp ((r.N + 2) * r.qa / 2 ^ 108) := by
    refine (rpow_le_rpow (by linarith [es_le.1]) (show es ≤ exp (1 / 2 ^ 108) by linarith [es_le.2, add_one_le_exp (1 / 2 ^ 108 : ℝ)]) (by positivity)).trans_eq ?_
    rw [← exp_mul]; congr 1; ring
  have c3 : (1 + 1 / 2 ^ 14) * exp (Λemb r.N r.h r.common r.own) * (1 / 2 ^ 128) ≤ exp (1 / 2 ^ 14 + 1 / 2 ^ 101 + -128 * log 2) := by
    rw [exp_add, exp_add, show exp (-128 * log 2) = 1 / 2 ^ 128 by rw [neg_mul, exp_neg, show (128 : ℝ) = (128 : ℕ) by norm_num, exp_nat_mul, exp_log two_pos, one_div]]
    gcongr; linarith [add_one_le_exp (1 / 2 ^ 14 : ℝ)]
  have c5 : (2 * 2 ^ 64 * x + g * r.qa * (1 / 2 ^ 90)) / r.α ≤ (2 * 2 ^ 64 * x + r.N * r.qa * (1 / 2 ^ 90)) / r.α := by gcongr
  have e0 : 0 ≤ es := by linarith [es_le.1]
  unfold Row.carried
  calc _ ≤ exp _ * exp _ * (exp _ * (exp _ * exp _) ^ (1 - 1 / r.α : ℝ)) ^ (1 - 1 / 2 ^ 14 : ℝ) :=
        mul_le_mul (mul_le_mul c1 (exp_le_exp.2 hs) (exp_pos _).le (exp_pos _).le) (rpow_le_rpow (by positivity)
          (mul_le_mul (exp_le_exp.2 c5) (rpow_le_rpow (by positivity) (mul_le_mul c2 c3 (by positivity) (exp_pos _).le) a1)
            (by positivity) (exp_pos _).le) (by norm_num)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, ← exp_mul, ← exp_add, ← exp_mul, ← exp_add, ← rpow_natCast 2 128, ← rpow_sub two_pos, rpow_def_of_pos two_pos]
      refine exp_le_exp.2 ?_
      have l := mul_le_mul_of_nonneg_left log_two_gt_d9.le h0
      have : (room r : ℝ) = r.lost / 100 - 128 + (1 - 1 / 2 ^ 14) * (1 - 1 / r.α) * 128 := by unfold room; push_cast; rfl
      rw [this] at l h
      push_cast; linarith

set_option exponentiation.threshold 2600 in
theorem holds_of {r : Row} (hr : r ∈ rows) {plo phi var R w J n x : ℕ} {jobs : List Job} (h1 : baseOk (base r plo phi var) R = true)
    (h2 : mainOk (base r plo phi var) w J n (targets jobs) = true) (h3 : ∀ j ∈ jobs, j.ok (base r plo phi var) R r.α x = true)
    (h4 : printedOk r (base r plo phi var) jobs x = true) : Holds r := by
  have f := fit_of h1
  obtain ⟨-, -, -, -, -, a2, -, -, -, he, hs, -⟩ := Proof.rowsFit.2 r hr
  simp only [printedOk, decide_eq_true_eq] at h4
  obtain ⟨c, nf, l0, l1, u0, p1, p2, x1, x2, r0, l⟩ := h4
  have x3 := (Nat.cast_le (α := ℝ)).2 x2
  clear x2
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at x3
  have p := f.p_mem
  refine ⟨?_, x / 2 ^ 128, by positivity, ?_, fun g hg => ⟨?_, carried_le r (mem_Icc.1 hg).2 a2 hs he (by exact_mod_cast r0) ?_⟩⟩
  · have a := (Rat.cast_le (K := ℝ)).2 p1; have c := (Rat.cast_le (K := ℝ)).2 p2
    have e (s : ℚ) : (cost r s : ℝ) = r.live.B * s + r.live.B ^ 2 / 2 := by unfold cost; push_cast; rfl
    have e1 := e (r.slope / 100 - 0.0051); have e2 := e (r.slope / 100 + 0.0051)
    have b0 : 0 < r.live.B := f.B_mem.1
    have q1 : (S1 : ℝ) * r.live.p ≤ (base r plo phi var).phi := f.phi
    have q2 : ((base r plo phi var).plo : ℝ) ≤ S1 * r.live.p := f.plo
    have p0 : 0 < r.live.p := f.p_pos
    generalize cost r (r.slope / 100 - 0.0051) = lo at *
    generalize cost r (r.slope / 100 + 0.0051) = hi at *
    push_cast at a c e1 e2
    have m1 : r.live.p ≤ exp (-lo) := le_of_mul_le_mul_left (q1.trans (a.trans (mul_le_mul_of_nonneg_left
      (exp_neg_ge (by exact_mod_cast l0) (by exact_mod_cast l1)) S1_real.le))) S1_real
    have m2 : 1 ≤ r.live.p * exp hi := le_of_mul_le_mul_left (by
      rw [mul_one, ← mul_assoc]
      exact c.trans (mul_le_mul q2 (sum_le_exp_of_nonneg (by exact_mod_cast u0) 6) (sum_nonneg fun _ _ => by have : (0 : ℝ) ≤ hi := by exact_mod_cast u0
                                                                                                             positivity) (mul_pos S1_real p0).le)) S1_real
    have n1 : (lo : ℝ) ≤ log (1 / r.live.p) := by
      rw [one_div, log_inv]; linarith [(log_le_iff_le_exp p0).2 m1]
    have n2 : log (1 / r.live.p) ≤ hi := (log_le_iff_le_exp (by positivity)).2 ((div_le_iff₀' p0).2 m2)
    rw [abs_le, le_sub_iff_add_le, le_div_iff₀ b0, sub_le_iff_le_add, div_le_iff₀ b0]
    constructor <;> norm_num at * <;> linarith
  · refine (pow_le_pow_iff_left₀ (by positivity) (rpow_nonneg zero_le_two _) (n := 20) (by norm_num)).1 ?_
    rw [← rpow_natCast ((2 : ℝ) ^ _), ← rpow_mul zero_le_two, show (-(r.xi : ℝ) / 10 + 0.05) * (20 : ℕ) = -((2 * r.xi - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring, rpow_neg zero_le_two, rpow_natCast, div_pow, ← pow_mul, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact x3
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (c ▸ List.mem_range'_1.2 ⟨(mem_Icc.1 hg).1, by have := (mem_Icc.1 hg).2; omega⟩ : g ∈ jobs.map (·.g))
    obtain ⟨a1, a3, X, ok, m, xi⟩ := whole f h2 (List.mem_map_of_mem (f := fun j : Job => (j.g, j.L)) hj) (h3 j hj)
    exact ⟨⟨_, env f.toShape, X, rfl, ⟨f.p_pos, p.2.trans_lt (by norm_num)⟩, (D0_mem f).2.trans (by norm_num), m, ok⟩, xi,
      bit_le f (by exact_mod_cast a1) (by exact_mod_cast a3)⟩
  · have := (Rat.cast_le (K := ℝ)).2 l
    unfold Row.qa
    push_cast at this ⊢; exact this
end CorrelatedParts.Tables
