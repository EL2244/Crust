import RoomLocal.Tables.Statement
import RoomLocal.Tables.Proof.Whole
import RoomLocal.Proof.LiftSize
import AllLive.Proof.Facts.Rule
/-! # From the checks of a row to its figures and its loss -/
noncomputable section
namespace RoomLocal.Tables.Proof
open Finset Real MomentMatching
open AllLive (εs es)
open scoped ENNReal

def base (r : Row) (plo phi var : ℕ) : Base := ⟨r.test.V, r.test.bnd, r.test.m, r.test.tab, plo, phi, var⟩
/-- A count of honest signers, the parts of a cell for one, for some and for all summands, the cuts and a bound on `2¹⁰⁰ 𝖫'`. -/
structure Job where (g n1 n2 n3 k : ℕ) (ks : List ℕ) (L : ℕ)
def Job.ok (b : Base) (R α x : ℕ) (j : Job) : Bool := tailOk b R α j.g j.n1 j.n2 j.n3 j.k j.ks j.L x
def targets (jobs : List Job) : List (ℕ × ℕ) := jobs.map fun j => (j.g, j.L)
/-- The exponent of the lift in bits, and the other part of the factor of the ending in nats. -/
def liftBits (r : Row) : ℚ := if r.width = .wide then 0.225 else 0
def endNats (r : Row) : ℚ := if r.width = .narrow then 1 / 2 ^ 14 + 1 / 2 ^ 101 else 1 / 2 ^ 101
def room (r : Row) : ℚ := (r.lost + 1) / 100 - 128 + (1 - 1 / 2 ^ 14) * (1 - 1 / r.α) * (128 - liftBits r)
/-- The stored figures against the bounds of the base and the bound `x / 2¹²⁸` on `Ξ`. -/
def printedOk (r : Row) (b : Base) (jobs : List Job) (x : ℕ) : Bool := let qa : ℚ := r.K * 2 ^ 64
  jobs.map (·.g) = List.range' (r.n - r.f) (r.f + 1) ∧ r.f ≤ r.n ∧ (2 * r.rate - 1) * S1 ≤ 20000 * b.plo ∧ 20000 * b.phi ≤ (2 * r.rate + 1) * S1 ∧ 1 ≤ r.rate ∧
  1 ≤ r.xi ∧ x ^ 20 * 2 ^ (2 * r.xi - 1) ≤ 2 ^ 2560 ∧ 0 ≤ room r ∧ (if r.kind = 1 then 0 else 0.029559) +
    (r.n * qa * (2820 * (0.7423 / 2 ^ 92) + 3 / 2 ^ 118) + 2 ^ 22 * (2816 * (0.7423 / 2 ^ 92) + 1 / 2 ^ 118) + (2560 * r.n ^ 2 * 2 ^ 64 + 768 * r.N ^ 2) * (0.9331 / 2 ^ 105)) +
    (1 - 1 / 2 ^ 14) * ((2 * 2 ^ 64 * (x / 2 ^ 128) + r.n * qa * (1 / 2 ^ 90 + r.α / 2 ^ 108)) / r.α + (1 - 1 / r.α) * ((r.n + 2) * qa / 2 ^ 108 + endNats r)) ≤
    room r * 0.6931471803
/-- What the two claims ask of a row. -/
def Holds (r : Row) : Prop := |r.test.p - r.rate / 10 ^ 4| ≤ 0.00005 ∧ ∃ ξ : ℝ, ξ ≤ r.Ξ ∧
  (∀ g ∈ Icc (r.n - r.f) r.n, ∃ F : Figures r.test g r.α, F.release ≤ .ofReal ξ ∧ F.bit ≤ 1 / 2 ^ 90) ∧
  r.carried ξ (1 / 2 ^ 90) (1 / 2 ^ 128) ≤ 2 ^ ((r.lost + 1 : ℝ) / 100) / 2 ^ 128

theorem two_rpow_le {a b : ℕ} {c x : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (e : x = -(a / b)) (h : 1 / 2 ^ a ≤ c ^ b) : 2 ^ x ≤ c := by
  refine (pow_le_pow_iff_left₀ (by positivity) hc hb.ne').1 (le_trans (le_of_eq ?_) h)
  have : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [← rpow_natCast, ← rpow_mul zero_le_two, e, neg_mul, div_mul_cancel₀ _ this, rpow_neg zero_le_two, rpow_natCast, one_div]
theorem shifted {a : ℕ} {x y c : ℝ} (e : x = y - a) (h : 2 ^ y ≤ c) : (2 : ℝ) ^ x ≤ c / 2 ^ a := by
  rw [e, rpow_sub two_pos, rpow_natCast]; gcongr
theorem es_le : 1 ≤ es ∧ es ≤ 1 + 1 / 2 ^ 108 := by
  unfold es e1r εs; exact ⟨by rw [le_div_iff₀ (by norm_num)]; norm_num, by rw [div_le_iff₀ (by norm_num)]; norm_num⟩
theorem ending_le (r : Row) : 0 ≤ r.ending (1 / 2 ^ 128) ∧ r.ending (1 / 2 ^ 128) ≤ exp (endNats r + (liftBits r - 128) * log 2) := by
  have e (y : ℝ) : exp (y * log 2) = 2 ^ y := by rw [rpow_def_of_pos two_pos, mul_comm]
  have z : (2 : ℝ) ^ (0 - 128 : ℝ) = 1 / 2 ^ 128 := by rw [zero_sub, rpow_neg zero_le_two, one_div]; norm_num
  unfold Row.ending endNats liftBits
  rcases r.width with _ | _ | _ <;> refine ⟨by positivity, ?_⟩ <;> simp only [reduceCtorEq, if_true, if_false] <;> push_cast <;> rw [exp_add, e]
  · rw [z, exp_add]; gcongr; linarith [add_one_le_exp (1 / 2 ^ 14 : ℝ)]
  · have := ENNReal.toReal_mono (by finiteness) RoomLocal.Proof.liftSize
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_div, ENNReal.toReal_div, ← ENNReal.toReal_rpow] at this
    rw [mul_assoc, rpow_sub two_pos]
    exact mul_le_mul_of_nonneg_left (by simpa using this) (exp_pos _).le
  · rw [z]; exact le_mul_of_one_le_left (by positivity) (one_le_exp (by positivity))
theorem carried_le (r : Row) {x : ℝ} (x0 : 0 ≤ x) (a2 : 2 ≤ r.α) (h0 : (0 : ℝ) ≤ room r) (h : (if r.kind = 1 then 0 else 0.029559) +
    (r.n * r.qa * (2820 * (0.7423 / 2 ^ 92) + 3 / 2 ^ 118) + 2 ^ 22 * (2816 * (0.7423 / 2 ^ 92) + 1 / 2 ^ 118) + (2560 * r.n ^ 2 * 2 ^ 64 + 768 * r.N ^ 2) * (0.9331 / 2 ^ 105)) +
    (1 - 1 / 2 ^ 14) * ((2 * 2 ^ 64 * x + r.n * r.qa * (1 / 2 ^ 90 + r.α / 2 ^ 108)) / r.α + (1 - 1 / r.α) * ((r.n + 2) * r.qa / 2 ^ 108 + endNats r)) ≤
    room r * 0.6931471803) : r.carried x (1 / 2 ^ 90) (1 / 2 ^ 128) ≤ 2 ^ ((r.lost + 1 : ℝ) / 100) / 2 ^ 128 := by
  have q0 : 0 ≤ r.qa := by unfold Row.qa; positivity
  have a : (2 : ℝ) ≤ r.α := by exact_mod_cast a2
  have a1 : (0 : ℝ) ≤ 1 - 1 / r.α := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have s1 : (2 : ℝ) ^ (-92.43 : ℝ) ≤ 0.7423 / 2 ^ 92 := shifted (y := -0.43) (by norm_num) (two_rpow_le (a := 43) (b := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have s2 : (2 : ℝ) ^ (-118.1 : ℝ) ≤ 1 / 2 ^ 118 := shifted (y := -0.1) (by norm_num) (rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num))
  have s3 : (2 : ℝ) ^ (-105.1 : ℝ) ≤ 0.9331 / 2 ^ 105 := shifted (y := -0.1) (by norm_num) (two_rpow_le (a := 1) (b := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have c1 : (if r.kind = 1 then 1 else 1.03 : ℝ) ≤ exp (if r.kind = 1 then 0 else 0.029559) := by
    split_ifs
    · exact exp_zero.ge
    · exact le_trans (by simp [sum_range_succ, Nat.factorial]; norm_num) (sum_le_exp_of_nonneg (by norm_num) 4)
  have c2 : es ^ ((r.n + 2) * r.qa) ≤ exp ((r.n + 2) * r.qa / 2 ^ 108) := by
    refine (rpow_le_rpow (by linarith [es_le.1]) (show es ≤ exp (1 / 2 ^ 108) by linarith [es_le.2, add_one_le_exp (1 / 2 ^ 108 : ℝ)]) (by positivity)).trans_eq ?_
    rw [← exp_mul]; congr 1; ring
  have c3 := ending_le r
  have c4 : r.Λs ≤ r.n * r.qa * (2820 * (0.7423 / 2 ^ 92) + 3 / 2 ^ 118) + 2 ^ 22 * (2816 * (0.7423 / 2 ^ 92) + 1 / 2 ^ 118) +
      (2560 * r.n ^ 2 * 2 ^ 64 + 768 * r.N ^ 2) * (0.9331 / 2 ^ 105) := by
    unfold Row.Λs
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by linarith)) (mul_le_mul_of_nonneg_left s3 (by positivity))
  have c5 : (2 * 2 ^ 64 * x + r.n * r.qa * (1 / 2 ^ 90 + r.α * (es - 1))) / r.α ≤ (2 * 2 ^ 64 * x + r.n * r.qa * (1 / 2 ^ 90 + r.α / 2 ^ 108)) / r.α := by
    rw [div_eq_mul_one_div (r.α : ℝ) (2 ^ 108)]; gcongr; linarith [es_le.2]
  have e0 : 0 ≤ es := by linarith [es_le.1]
  unfold Row.carried
  calc _ ≤ exp _ * exp _ * (exp _ * (exp _ * exp _) ^ (1 - 1 / r.α : ℝ)) ^ (1 - 1 / 2 ^ 14 : ℝ) :=
        mul_le_mul (mul_le_mul c1 (exp_le_exp.2 c4) (exp_pos _).le (exp_pos _).le) (rpow_le_rpow (by have := c3.1; positivity)
          (mul_le_mul (exp_le_exp.2 c5) (rpow_le_rpow (by have := c3.1; positivity) (mul_le_mul c2 c3.2 c3.1 (exp_pos _).le) a1)
            (by have := c3.1; positivity) (exp_pos _).le) (by norm_num)) (by have := c3.1; positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, ← exp_mul, ← exp_add, ← exp_mul, ← exp_add, ← rpow_natCast 2 128, ← rpow_sub two_pos, rpow_def_of_pos two_pos]
      refine exp_le_exp.2 ?_
      have l := mul_le_mul_of_nonneg_left log_two_gt_d9.le h0
      have : (room r : ℝ) = (r.lost + 1) / 100 - 128 + (1 - 1 / 2 ^ 14) * (1 - 1 / r.α) * (128 - liftBits r) := by unfold room; push_cast; rfl
      rw [this] at l h
      push_cast; linarith

set_option exponentiation.threshold 2600 in
theorem holds_of {r : Row} {plo phi var R w J n x : ℕ} {jobs : List Job} (h1 : baseOk (base r plo phi var) R = true)
    (h2 : mainOk (base r plo phi var) w J n (targets jobs) = true) (h3 : ∀ j ∈ jobs, j.ok (base r plo phi var) R r.α x = true)
    (h4 : printedOk r (base r plo phi var) jobs x = true) : Holds r := by
  have f := fit_of h1
  have W : (base r plo phi var).row.W = r.test.W := funext fun θ => AllLive.Proof.W_eq _ θ
  have P : (base r plo phi var).row.p = r.test.p := congrArg pr W
  simp only [printedOk, decide_eq_true_eq] at h4
  obtain ⟨c, nf, p1, p2, p3, x1, x2, r0, l⟩ := h4
  have x3 := (Nat.cast_le (α := ℝ)).2 x2
  clear x2
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at x3
  have one (g : ℕ) (hg : g ∈ Icc (r.n - r.f) r.n) : 2 ≤ r.α ∧ ∃ F : Figures r.test g r.α, F.release ≤ .ofReal (x / 2 ^ 128) ∧ F.bit ≤ 1 / 2 ^ 90 := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (c ▸ List.mem_range'_1.2 ⟨(mem_Icc.1 hg).1, by have := (mem_Icc.1 hg).2; omega⟩ : g ∈ jobs.map (·.g))
    obtain ⟨a1, a2, X, ok, m, xi⟩ := whole f h2 (List.mem_map_of_mem (f := fun j : Job => (j.g, j.L)) hj) (h3 j hj)
    have p := f.p_mem
    have t := bit_le f (α := r.α) (by exact_mod_cast a1) (by exact_mod_cast a2)
    rw [P] at p t
    exact ⟨a1, ⟨_, env f.toShape, X, W, ⟨by linarith, by linarith⟩, (D0_mem f).2.trans (by norm_num), m, ok⟩, xi, t⟩
  refine ⟨?_, x / 2 ^ 128, ?_, fun g hg => (one g hg).2, carried_le r (by positivity) (one r.n (mem_Icc.2 ⟨Nat.sub_le .., le_rfl⟩)).1 (by exact_mod_cast r0) ?_⟩
  · have a := (Nat.cast_le (α := ℝ)).2 p1; have c := (Nat.cast_le (α := ℝ)).2 p2
    have := f.plo; have := f.phi; have := S1_real
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at a; push_cast at a c
    rw [← P, abs_le]; constructor <;> refine le_of_mul_le_mul_left ?_ S1_real <;> nlinarith
  · refine (pow_le_pow_iff_left₀ (by positivity) (rpow_nonneg zero_le_two _) (n := 20) (by norm_num)).1 ?_
    rw [← rpow_natCast ((2 : ℝ) ^ _), ← rpow_mul zero_le_two, show (-(r.xi : ℝ) / 10 + 0.05) * (20 : ℕ) = -((2 * r.xi - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring, rpow_neg zero_le_two, rpow_natCast, div_pow, ← pow_mul, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact x3
  · have := (Rat.cast_le (K := ℝ)).2 l
    unfold Row.qa
    split_ifs at this ⊢ <;> push_cast at this ⊢ <;> exact this
end RoomLocal.Tables.Proof
