import Ml87.Glaze.Pingo.Scores.Proof.Twist.Plan
import Pingo.Coin.Proof.Log
-- A copy of `Pingo.Scores.Proof.Twist.Pair`, cut to what is used here, with no constant changed.
/-! # Lemma R: the errors of the integer programs for one pair of normal values -/
noncomputable section
namespace Pingo.Scores.Twist
open Real Finset Glaze.Game.Spec

theorem times_err (a b : ℤ) : |(times a b : ℝ) - a * b / 2 ^ 48| ≤ 1 / 2 := by
  have h1 := Int.ediv_mul_le (a * b + 2 ^ 47) (b := 2 ^ 48) (by norm_num)
  have h2 := Int.lt_ediv_add_one_mul_self (a * b + 2 ^ 47) (b := 2 ^ 48) (by norm_num)
  have h1' := (Int.cast_le (R := ℝ)).2 h1
  have h2' := (Int.cast_lt (R := ℝ)).2 h2
  rw [times]
  generalize (a * b + 2 ^ 47) / 2 ^ 48 = z at *
  push_cast at h1' h2'
  rw [abs_le]; constructor <;> linarith

theorem tdiv_err (a b : ℤ) (hb : 0 < b) : |(a.tdiv b : ℝ) - a / b| ≤ 1 := by
  have h := Int.mul_tdiv_add_tmod a b
  have h1 := Int.tmod_lt_of_pos a hb
  have h2 := Int.lt_tmod_of_pos a hb
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have e : (a : ℝ) = b * a.tdiv b + a.tmod b := by exact_mod_cast h.symm
  have h1' : (a.tmod b : ℝ) < b := by exact_mod_cast h1
  have h2' : -(b : ℝ) < a.tmod b := by exact_mod_cast h2
  generalize a.tdiv b = z at *
  rw [show (z : ℝ) - a / b = -(a.tmod b) / b by rw [e]; field_simp; ring, abs_div, abs_of_pos b0, div_le_one b0, abs_le]
  constructor <;> linarith

/-! ## The logarithm -/

/-- The loop of `lnf`. -/
def lnLoop (t : ℤ) (n : ℕ) : ℤ × ℤ :=
  (List.range n).foldl (fun (s, u) (i : ℕ) => (s + u.tdiv (2 * i + 1), times u (times t t))) ((0, t) : ℤ × ℤ)

theorem lnLoop_err {t : ℤ} {T : ℝ} (ht : (t : ℝ) = 2 ^ 48 * T) (T0 : 0 ≤ T) (T1 : T ≤ 1 / 3) (n : ℕ) :
    |((lnLoop t n).1 : ℝ) - 2 ^ 48 * ∑ k ∈ range n, T ^ (2 * k + 1) / (2 * k + 1)| ≤ ∑ k ∈ range n, (1 + 0.76 / (2 * k + 1) : ℝ) ∧
      |((lnLoop t n).2 : ℝ) - 2 ^ 48 * T ^ (2 * n + 1)| ≤ 0.76 := by
  induction n with
  | zero => simp [lnLoop, ht]; norm_num
  | succ n ih =>
    have e : lnLoop t (n + 1) = ((lnLoop t n).1 + (lnLoop t n).2.tdiv (2 * n + 1), times (lnLoop t n).2 (times t t)) := by
      rw [lnLoop, List.range_succ, List.foldl_append]; rfl
    obtain ⟨a, b⟩ := ih
    rw [e, sum_range_succ, sum_range_succ]
    generalize (lnLoop t n).1 = s at *
    generalize (lnLoop t n).2 = u at *
    have d := tdiv_err u (2 * n + 1) (by positivity)
    have p : (0 : ℝ) < 2 * n + 1 := by positivity
    have c : |(u : ℝ) / (2 * n + 1) - 2 ^ 48 * (T ^ (2 * n + 1) / (2 * n + 1))| ≤ (0.76 : ℝ) / (2 * n + 1) := by
      rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos p]; exact div_le_div_of_nonneg_right b p.le
    constructor
    · push_cast at d ⊢
      rw [abs_le] at a c d ⊢
      constructor <;> linarith [a.1, a.2, c.1, c.2, d.1, d.2]
    · have f := abs_le.1 (times_err u (times t t))
      have g := abs_le.1 (times_err t t)
      rw [ht] at g
      generalize (times t t : ℝ) = v at *
      set P := T ^ (2 * n + 1)
      have P0 : 0 ≤ P := by positivity
      have P1 : P ≤ 1 / 3 := (pow_le_of_le_one T0 (by linarith) (by omega)).trans T1
      have T2 : T ^ 2 ≤ 1 / 9 := by nlinarith
      have e2 : T ^ (2 * (n + 1) + 1) = P * T ^ 2 := by rw [← pow_add]; congr 1
      obtain ⟨η, hη⟩ : ∃ η, v = 2 ^ 48 * T ^ 2 + η := ⟨v - 2 ^ 48 * T ^ 2, by ring⟩
      obtain ⟨ζ, hζ⟩ : ∃ ζ, (u : ℝ) = 2 ^ 48 * P + ζ := ⟨u - 2 ^ 48 * P, by ring⟩
      have η1 : |η| ≤ 1 / 2 := abs_le.2 ⟨by nlinarith [g.1], by nlinarith [g.2]⟩
      have ζ1 : |ζ| ≤ 0.76 := by rwa [hζ, add_sub_cancel_left] at b
      have k : (u : ℝ) * v / 2 ^ 48 - 2 ^ 48 * (P * T ^ 2) = P * η + ζ * T ^ 2 + ζ * η / 2 ^ 48 := by rw [hη, hζ]; ring
      have k1 : |P * η| ≤ 1 / 3 * (1 / 2) := by rw [abs_mul, abs_of_nonneg P0]; gcongr
      have k2 : |ζ * T ^ 2| ≤ 0.76 * (1 / 9) := by rw [abs_mul, abs_of_nonneg (sq_nonneg T)]; gcongr
      have k3 : |ζ * η / 2 ^ 48| ≤ 0.76 * (1 / 2) / 2 ^ 48 := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]; gcongr
      rw [e2]
      rw [abs_le] at k1 k2 k3 ⊢
      constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, f.1, f.2]

theorem log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : 0 ≤ log b - log a ∧ log b - log a ≤ (b - a) / a := by
  refine ⟨sub_nonneg.2 (log_le_log ha hab), ?_⟩
  rw [← log_div (ha.trans_le hab).ne' ha.ne', sub_div, div_self ha.ne']
  exact log_le_sub_one_of_pos (div_pos (ha.trans_le hab) ha)

theorem log_real {μ M τ T S : ℝ} (μ2 : μ < 2) (M1 : 1 ≤ M) (Mμ : M ≤ μ ∧ μ - M ≤ 1 / 2 ^ 48) (hτ : τ = (M - 1) / (M + 1))
    (T0 : 0 ≤ T) (Tτ : T ≤ τ ∧ τ - T ≤ 1 / 2 ^ 48) (hS : S = ∑ k ∈ range 16, T ^ (2 * k + 1) / (2 * k + 1)) :
    T ≤ 1 / 3 ∧ |2 * S - log μ| ≤ 3.64 / 2 ^ 48 := by
  have τ1 : τ ≤ 1 / 3 := by rw [hτ, div_le_iff₀ (by linarith)]; linarith [Mμ.1]
  have T1 : T ≤ 1 / 3 := Tτ.1.trans τ1
  have s1 := sum_range_le_log_div T0 (by linarith) 16
  have s2 := log_div_le_sum_range_add T0 (by linarith) 16
  have rest : T ^ (2 * 16 + 1) / (1 - T ^ 2) ≤ 0.07 / 2 ^ 48 := by
    have a : T ^ 2 ≤ 1 / 9 := by nlinarith
    calc _ ≤ (1 / 3 : ℝ) ^ (2 * 16 + 1) / (1 - 1 / 9) := by gcongr
      _ ≤ _ := by norm_num
  rw [log_div (by linarith) (by linarith), ← hS] at s1 s2
  have lM : log M = log (1 + τ) - log (1 - τ) := by
    rw [← log_div (by linarith [Tτ.1]) (by linarith)]; congr 1; rw [hτ]; field_simp; ring
  have a1 := log_sub_le (a := 1 + T) (b := 1 + τ) (by linarith) (by linarith [Tτ.1])
  have a2 := log_sub_le (a := 1 - τ) (b := 1 - T) (by linarith) (by linarith [Tτ.1])
  have a3 := log_sub_le (a := M) (b := μ) (by linarith) Mμ.1
  have b1 : (1 + τ - (1 + T)) / (1 + T) ≤ 1 / 2 ^ 48 := by rw [div_le_iff₀ (by linarith)]; nlinarith [Tτ.2]
  have b2 : (1 - T - (1 - τ)) / (1 - τ) ≤ 1.5 / 2 ^ 48 := by rw [div_le_iff₀ (by linarith)]; nlinarith [Tτ.2]
  have b3 : (μ - M) / M ≤ 1 / 2 ^ 48 := by rw [div_le_iff₀ (by linarith)]; nlinarith [Mμ.2]
  refine ⟨T1, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem log_core {μ : ℝ} {m : ℤ} (μ2 : μ < 2) (m0 : 2 ^ 48 ≤ m) (m1 : (m : ℝ) ≤ 2 ^ 48 * μ) (m2 : 2 ^ 48 * μ < m + 1) :
    |2 * ((lnLoop ((m - 2 ^ 48) * 2 ^ 48 / (m + 2 ^ 48)) 16).1 : ℝ) - 2 ^ 48 * log μ| ≤ 39.3 := by
  have pm : (0 : ℤ) < m + 2 ^ 48 := by omega
  have t1 := Int.ediv_mul_le ((m - 2 ^ 48) * 2 ^ 48) pm.ne'
  have t2 := Int.lt_ediv_add_one_mul_self ((m - 2 ^ 48) * 2 ^ 48) pm
  have t0 := Int.ediv_nonneg (mul_nonneg (sub_nonneg.2 m0) (show (0 : ℤ) ≤ 2 ^ 48 by positivity)) pm.le
  generalize (m - 2 ^ 48) * 2 ^ 48 / (m + 2 ^ 48) = t at *
  have m0' : (2 : ℝ) ^ 48 ≤ m := by exact_mod_cast m0
  have t0' : (0 : ℝ) ≤ t := by exact_mod_cast t0
  have t1' : (t : ℝ) * (m + 2 ^ 48) ≤ (m - 2 ^ 48) * 2 ^ 48 := by exact_mod_cast t1
  have t2' : ((m : ℝ) - 2 ^ 48) * 2 ^ 48 < (t + 1) * (m + 2 ^ 48) := by exact_mod_cast t2
  have pm' : (0 : ℝ) < m + 2 ^ 48 := by linarith
  have eτ : ((m : ℝ) / 2 ^ 48 - 1) / (m / 2 ^ 48 + 1) = (m - 2 ^ 48) / (m + 2 ^ 48) := by field_simp
  have a : (t : ℝ) / 2 ^ 48 ≤ (m - 2 ^ 48) / (m + 2 ^ 48) := by rw [div_le_div_iff₀ (by positivity) pm']; exact t1'
  have b : ((m : ℝ) - 2 ^ 48) / (m + 2 ^ 48) < (t + 1) / 2 ^ 48 := by rw [div_lt_div_iff₀ pm' (by positivity)]; exact t2'
  obtain ⟨T1, k⟩ := log_real (M := m / 2 ^ 48) (T := t / 2 ^ 48) μ2 (by linarith) ⟨by linarith, by linarith⟩ eτ.symm
    (by positivity) ⟨a, by linarith⟩ rfl
  have loop := (lnLoop_err (t := t) (T := t / 2 ^ 48) (by ring) (by positivity) T1 16).1
  have sum : ∑ k ∈ range 16, (1 + 0.76 / (2 * k + 1) : ℝ) ≤ 17.81 := by
    simp only [sum_range_succ, sum_range_zero]; norm_num
  generalize ∑ k ∈ range 16, ((t : ℝ) / 2 ^ 48) ^ (2 * k + 1) / (2 * k + 1) = S at *
  rw [abs_le] at loop k ⊢
  constructor <;> linarith [loop.1, loop.2, k.1, k.2]

theorem lnf_err {x : ℕ} (h0 : x ≠ 0) (h1 : x.log2 ≤ 64) :
    |(lnf x : ℝ) - 2 ^ 48 * log (x / 2 ^ 64)| ≤ 39.3 + ((64 : ℝ) - x.log2) / 2 := by
  have e1 : 2 ^ x.log2 ≤ x := Nat.log2_self_le h0
  have e2 : x < 2 ^ (x.log2 + 1) := Nat.lt_log2_self
  have def_ : lnf x = 2 * (lnLoop ((((x * 2 ^ 48 / 2 ^ x.log2 : ℕ) : ℤ) - 2 ^ 48) * 2 ^ 48 /
    ((x * 2 ^ 48 / 2 ^ x.log2 : ℕ) + 2 ^ 48)) 16).1 + (x.log2 - 64) * 195103586505167 := rfl
  generalize x.log2 = e at *
  have E : (0 : ℝ) < 2 ^ e := by positivity
  have n1 := Nat.div_mul_le_self (x * 2 ^ 48) (2 ^ e)
  have n2 := Nat.lt_div_mul_add (a := x * 2 ^ 48) (b := 2 ^ e) (by positivity)
  have n0 : 2 ^ 48 ≤ x * 2 ^ 48 / 2 ^ e := (Nat.le_div_iff_mul_le (by positivity)).2 (by rw [mul_comm]; gcongr)
  generalize x * 2 ^ 48 / 2 ^ e = m at *
  have n1' : (m : ℝ) * 2 ^ e ≤ x * 2 ^ 48 := by exact_mod_cast n1
  have n2' : (x : ℝ) * 2 ^ 48 < m * 2 ^ e + 2 ^ e := by exact_mod_cast n2
  have core := log_core (μ := x / 2 ^ e) (m := m) (by rw [div_lt_iff₀ E, mul_comm, ← pow_succ]; exact_mod_cast e2)
    (by exact_mod_cast n0) (by rw [← mul_div_assoc, le_div_iff₀ E]; push_cast; linarith)
    (by rw [← mul_div_assoc, div_lt_iff₀ E]; push_cast; linarith)
  have lx : log (x / 2 ^ 64) = log (x / 2 ^ e) + (e - 64) * log 2 := by
    have x0 : (x : ℝ) ≠ 0 := by exact_mod_cast h0
    rw [log_div x0 (by positivity), log_div x0 E.ne', log_pow, log_pow]; push_cast; ring
  have l1 := Coin.Proof.logLo_lt; have l2 := Coin.Proof.lt_logHi
  simp only [Coin.Proof.logLo, Coin.Proof.logHi] at l1 l2
  push_cast at l1 l2
  have e64 : (e : ℝ) ≤ 64 := by exact_mod_cast h1
  have c1 : |((e : ℝ) - 64) * 195103586505167 - 2 ^ 48 * ((e - 64) * log 2)| ≤ ((64 : ℝ) - e) / 2 := by
    rw [show ((e : ℝ) - 64) * 195103586505167 - 2 ^ 48 * ((e - 64) * log 2) = (64 - e) * (2 ^ 48 * log 2 - 195103586505167) by ring,
      abs_mul, abs_of_nonneg (by linarith), div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by linarith) <;> linarith
  rw [def_, lx]
  generalize (lnLoop _ 16).1 = s at *
  push_cast
  rw [abs_le] at core c1 ⊢
  constructor <;> linarith [core.1, core.2, c1.1, c1.2]

/-! ## Cosine and sine -/

/-- The loop of `cossin`. -/
def csLoop (a : ℤ) (n : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  (List.range' 1 n).foldl (fun (c, s, tc, ts) (j : ℕ) =>
    let tc := (-times tc (times a a)).tdiv ((2 * j - 1) * (2 * j)); let ts := (-times ts (times a a)).tdiv (2 * j * (2 * j + 1))
    (c + tc, s + ts, tc, ts)) ((2 ^ 48, a, 2 ^ 48, a) : ℤ × ℤ × ℤ × ℤ)

theorem term_err {a z d : ℤ} {α X : ℝ} (ha : (a : ℝ) = 2 ^ 48 * α) (α0 : 0 ≤ α) (α1 : α ≤ 0.786) (hd : 2 ≤ d) (hX : |X| ≤ 1)
    (h : |(z : ℝ) - 2 ^ 48 * X| ≤ 2.2) : |((-times z (times a a)).tdiv d : ℝ) - 2 ^ 48 * (-X * α ^ 2 / d)| ≤ 2.2 := by
  have t := abs_le.1 (tdiv_err (-times z (times a a)) d (by omega))
  have f := abs_le.1 (times_err z (times a a))
  have g := abs_le.1 (times_err a a)
  rw [ha] at g
  have d2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  push_cast at t
  generalize (times z (times a a) : ℝ) = w at *
  generalize (times a a : ℝ) = v at *
  obtain ⟨η, hη⟩ : ∃ η, v = 2 ^ 48 * α ^ 2 + η := ⟨v - 2 ^ 48 * α ^ 2, by ring⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, (z : ℝ) = 2 ^ 48 * X + ζ := ⟨z - 2 ^ 48 * X, by ring⟩
  have η1 : |η| ≤ 1 / 2 := abs_le.2 ⟨by nlinarith [g.1], by nlinarith [g.2]⟩
  have ζ1 : |ζ| ≤ 2.2 := by rwa [hζ, add_sub_cancel_left] at h
  have α2 : α ^ 2 ≤ 0.62 := by nlinarith
  have k : (z : ℝ) * v / 2 ^ 48 - 2 ^ 48 * (X * α ^ 2) = X * η + ζ * α ^ 2 + ζ * η / 2 ^ 48 := by rw [hη, hζ]; ring
  have k1 : |X * η| ≤ 1 * (1 / 2) := by rw [abs_mul]; gcongr
  have k2 : |ζ * α ^ 2| ≤ 2.2 * 0.62 := by rw [abs_mul, abs_of_nonneg (sq_nonneg α)]; gcongr
  have k3 : |ζ * η / 2 ^ 48| ≤ 2.2 * (1 / 2) / 2 ^ 48 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]; gcongr
  have q : |w - 2 ^ 48 * (X * α ^ 2)| ≤ 2.4 := by
    rw [abs_le] at k1 k2 k3 ⊢
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, f.1, f.2]
  have r : |-w / d - 2 ^ 48 * (-X * α ^ 2 / d)| ≤ 1.2 := by
    rw [show -w / d - 2 ^ 48 * (-X * α ^ 2 / d) = -(w - 2 ^ 48 * (X * α ^ 2)) / d by ring, abs_div, abs_neg,
      abs_of_pos (by linarith : (0 : ℝ) < d), div_le_iff₀ (by linarith)]
    linarith
  rw [abs_le] at r ⊢
  constructor <;> linarith [r.1, r.2, t.1, t.2]

/-- The terms of the two series. -/
def cosTerm (α : ℝ) (j : ℕ) : ℝ := (-1) ^ j * α ^ (2 * j) / (2 * j).factorial
def sinTerm (α : ℝ) (j : ℕ) : ℝ := (-1) ^ j * α ^ (2 * j + 1) / (2 * j + 1).factorial

theorem term_le {α : ℝ} (α0 : 0 ≤ α) (α1 : α ≤ 1) (j k : ℕ) : |(-1) ^ j * α ^ k / (k.factorial : ℝ)| ≤ 1 := by
  have f : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity),
    abs_of_pos (by linarith), div_le_one (by linarith)]
  exact (pow_le_one₀ α0 α1).trans f

theorem csLoop_err {a : ℤ} {α : ℝ} (ha : (a : ℝ) = 2 ^ 48 * α) (α0 : 0 ≤ α) (α1 : α ≤ 0.786) (n : ℕ) :
    |((csLoop a n).1 : ℝ) - 2 ^ 48 * ∑ j ∈ range (n + 1), cosTerm α j| ≤ 2.2 * (n : ℝ) ∧
      |((csLoop a n).2.1 : ℝ) - 2 ^ 48 * ∑ j ∈ range (n + 1), sinTerm α j| ≤ 2.2 * (n : ℝ) ∧
      |((csLoop a n).2.2.1 : ℝ) - 2 ^ 48 * cosTerm α n| ≤ 2.2 ∧ |((csLoop a n).2.2.2 : ℝ) - 2 ^ 48 * sinTerm α n| ≤ 2.2 := by
  induction n with
  | zero => simp [csLoop, cosTerm, sinTerm, ha]; norm_num
  | succ n ih =>
    obtain ⟨a1, a2, a3, a4⟩ := ih
    have e : csLoop a (n + 1) =
        let tc := (-times (csLoop a n).2.2.1 (times a a)).tdiv ((2 * (1 + n : ℕ) - 1) * (2 * (1 + n : ℕ)))
        let ts := (-times (csLoop a n).2.2.2 (times a a)).tdiv (2 * (1 + n : ℕ) * (2 * (1 + n : ℕ) + 1))
        ((csLoop a n).1 + tc, (csLoop a n).2.1 + ts, tc, ts) := by
      rw [csLoop, List.range'_1_concat, List.foldl_append]; rfl
    have b3 := term_err (d := (2 * (1 + n : ℕ) - 1) * (2 * (1 + n : ℕ))) ha α0 α1 (by push_cast; nlinarith)
      (term_le α0 (by linarith) n _) a3
    have b4 := term_err (d := 2 * (1 + n : ℕ) * (2 * (1 + n : ℕ) + 1)) ha α0 α1 (by push_cast; nlinarith)
      (term_le α0 (by linarith) n _) a4
    have c3 : -((-1) ^ n * α ^ (2 * n) / ((2 * n).factorial : ℝ)) * α ^ 2 / ((2 * (1 + n : ℕ) - 1) * (2 * (1 + n : ℕ)) : ℤ) =
        cosTerm α (n + 1) := by
      rw [cosTerm, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      have : (2 * (1 + n) - 1 : ℝ) = 2 * n + 1 := by ring
      push_cast; rw [this]; field_simp; ring
    have c4 : -((-1) ^ n * α ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) * α ^ 2 / (2 * (1 + n : ℕ) * (2 * (1 + n : ℕ) + 1) : ℤ) =
        sinTerm α (n + 1) := by
      rw [sinTerm, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * n + 1 + 1), Nat.factorial_succ (2 * n + 1)]
      push_cast; field_simp; ring
    rw [c3] at b3; rw [c4] at b4
    rw [e, sum_range_succ _ (n + 1), sum_range_succ _ (n + 1)]
    refine ⟨?_, ?_, b3, b4⟩
    · rw [abs_le] at a1 b3 ⊢; simp only [Int.cast_add, Nat.cast_add, Nat.cast_one] at b3 ⊢
      constructor <;> linarith [a1.1, a1.2, b3.1, b3.2]
    · rw [abs_le] at a2 b4 ⊢; simp only [Int.cast_add, Nat.cast_add, Nat.cast_one] at b4 ⊢
      constructor <;> linarith [a2.1, a2.2, b4.1, b4.2]

theorem sum_exp (α : ℝ) (n : ℕ) : ∑ m ∈ range (2 * n), (α * Complex.I) ^ m / m.factorial =
    (∑ j ∈ range n, cosTerm α j : ℝ) + (∑ j ∈ range n, sinTerm α j : ℝ) * Complex.I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ, cosTerm, sinTerm,
      pow_succ (α * Complex.I), mul_pow, pow_mul Complex.I, Complex.I_sq]
    push_cast; ring

theorem series_err {α : ℝ} (α0 : 0 ≤ α) (α1 : α ≤ 0.786) :
    |cos α - ∑ j ∈ range 9, cosTerm α j| ≤ 0.1 / 2 ^ 48 ∧ |sin α - ∑ j ∈ range 9, sinTerm α j| ≤ 0.1 / 2 ^ 48 := by
  have n : ‖(α * Complex.I : ℂ)‖ = α := by simp [abs_of_nonneg α0]
  have b := Complex.exp_bound (x := α * Complex.I) (by rw [n]; linarith) (n := 2 * 9) (by norm_num)
  rw [sum_exp, n] at b
  have c : α ^ (2 * 9) * (((2 * 9 : ℕ).succ : ℝ) * (((2 * 9 : ℕ).factorial : ℝ) * (2 * 9 : ℕ))⁻¹) ≤ 0.1 / 2 ^ 48 := by
    calc _ ≤ 1 * (((2 * 9 : ℕ).succ : ℝ) * (((2 * 9 : ℕ).factorial : ℝ) * (2 * 9 : ℕ))⁻¹) := by
          gcongr; exact pow_le_one₀ α0 (by linarith)
      _ ≤ _ := by norm_num [Nat.factorial]
  have r := (Complex.abs_re_le_norm _).trans (b.trans c)
  have i := (Complex.abs_im_le_norm _).trans (b.trans c)
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add] at r i
  exact ⟨r, i⟩

theorem core_err {w : ℤ} (w0 : 0 ≤ w) (w1 : w ≤ 2 ^ 45) : let r := csLoop (times w 1768559438007110) 8
    |(r.1 : ℝ) - 2 ^ 48 * cos (2 * π * w / 2 ^ 48)| ≤ 19 ∧ |(r.2.1 : ℝ) - 2 ^ 48 * sin (2 * π * w / 2 ^ 48)| ≤ 19 := by
  intro r
  have w0' : (0 : ℝ) ≤ w := by exact_mod_cast w0
  have w1' : (w : ℝ) ≤ 2 ^ 45 := by exact_mod_cast w1
  have t := abs_le.1 (times_err w 1768559438007110)
  have a0 : (0 : ℝ) ≤ times w 1768559438007110 := by exact_mod_cast Int.ediv_nonneg (by positivity) (by positivity)
  push_cast at t
  set α : ℝ := times w 1768559438007110 / 2 ^ 48 with hα
  have p1 := pi_gt_d20; have p2 := pi_lt_d20
  have near : |α - 2 * π * w / 2 ^ 48| ≤ 0.7 / 2 ^ 48 := by
    rw [hα, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (by positivity) <;> nlinarith [t.1, t.2]
  have α0 : 0 ≤ α := by positivity
  have α1 : α ≤ 0.786 := by rw [hα]; linarith [t.2]
  obtain ⟨c, s, -⟩ := csLoop_err (a := times w 1768559438007110) (α := α) (by rw [hα]; ring) α0 α1 8
  obtain ⟨c', s'⟩ := series_err α0 α1
  have c'' := (abs_cos_sub_cos_le _ _).trans near
  have s'' := (abs_sin_sub_sin_le _ _).trans near
  rw [abs_le] at c s c' s' c'' s''
  norm_num only at c s
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith [c.1, c.2, s.1, s.2, c'.1, c'.2, s'.1, s'.2, c''.1, c''.2, s''.1, s''.2]

theorem cossin_err {v : ℕ} (h : v < 2 ^ 48) : |((cossin v).1 : ℝ) - 2 ^ 48 * cos (2 * π * v / 2 ^ 48)| ≤ 19 ∧
    |((cossin v).2 : ℝ) - 2 ^ 48 * sin (2 * π * v / 2 ^ 48)| ≤ 19 := by
  obtain ⟨o, ρ, hρ, rfl⟩ : ∃ o ρ : ℕ, ρ < 2 ^ 45 ∧ v = 2 ^ 45 * o + ρ :=
    ⟨v / 2 ^ 45, v % 2 ^ 45, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ _).symm⟩
  have o8 : o < 8 := by omega
  have d : (2 ^ 45 * o + ρ) / 2 ^ 45 = o := by omega
  have m : (2 ^ 45 * o + ρ) % 2 ^ 45 = ρ := by omega
  obtain ⟨ec, es⟩ := core_err (w := ρ) (by omega) (by omega)
  obtain ⟨oc, os⟩ := core_err (w := 2 ^ 45 - ρ) (by omega) (by omega)
  set E := csLoop (times ρ 1768559438007110) 8
  set O := csLoop (times (2 ^ 45 - ρ) 1768559438007110) 8
  set φ : ℝ := 2 * π * (ρ : ℤ) / 2 ^ 48 with hφ
  set ψ : ℝ := 2 * π * ((2 : ℤ) ^ 45 - ρ : ℤ) / 2 ^ 48 with hψ
  have a1 : 2 * π * (2 ^ 45 * o + ρ : ℕ) / 2 ^ 48 = φ + o * (π / 4) := by rw [hφ]; push_cast; ring
  have a2 : 2 * π * (2 ^ 45 * o + ρ : ℕ) / 2 ^ 48 = (o + 1) * (π / 4) - ψ := by rw [hψ]; push_cast; ring
  have neg : ∀ {z : ℤ} {x : ℝ}, |(z : ℝ) - 2 ^ 48 * x| ≤ 19 → |((-z : ℤ) : ℝ) - 2 ^ 48 * -x| ≤ 19 := fun h => by
    rw [← abs_neg]; push_cast; convert h using 2; ring
  have k : cossin (2 ^ 45 * o + ρ) = (let (c, s) := if o % 2 = 1 then (O.2.1, O.1) else (E.1, E.2.1)
      match o / 2 with | 0 => (c, s) | 1 => (-s, c) | 2 => (-c, -s) | _ => (s, -c)) := by
    rw [cossin]; simp only [d, m]
    split_ifs <;> rfl
  rw [k]
  interval_cases o
  · rw [a1, Nat.cast_zero, zero_mul, add_zero]; exact ⟨ec, es⟩
  · rw [a2, show ((1 : ℕ) + 1 : ℝ) * (π / 4) = π / 2 by push_cast; ring, cos_pi_div_two_sub, sin_pi_div_two_sub]; exact ⟨os, oc⟩
  · rw [a1, show ((2 : ℕ) : ℝ) * (π / 4) = π / 2 by push_cast; ring, cos_add_pi_div_two, sin_add_pi_div_two]; exact ⟨neg es, ec⟩
  · rw [a2, show ((3 : ℕ) + 1 : ℝ) * (π / 4) = π by push_cast; ring, cos_pi_sub, sin_pi_sub]; exact ⟨neg oc, os⟩
  · rw [a1, show ((4 : ℕ) : ℝ) * (π / 4) = π by push_cast; ring, cos_add_pi, sin_add_pi]; exact ⟨neg ec, neg es⟩
  · rw [a2, show ((5 : ℕ) + 1 : ℝ) * (π / 4) - ψ = π / 2 - ψ + π by push_cast; ring, cos_add_pi, sin_add_pi, cos_pi_div_two_sub,
      sin_pi_div_two_sub]; exact ⟨neg os, neg oc⟩
  · rw [a1, show φ + ((6 : ℕ) : ℝ) * (π / 4) = φ + π / 2 + π by push_cast; ring, cos_add_pi, sin_add_pi, cos_add_pi_div_two,
      sin_add_pi_div_two, neg_neg]; exact ⟨es, neg ec⟩
  · rw [a2, show ((7 : ℕ) + 1 : ℝ) * (π / 4) = 2 * π by push_cast; ring, cos_two_pi_sub, sin_two_pi_sub]; exact ⟨oc, neg os⟩

/-! ## One pair -/

theorem root_err (A : ℤ) : 0 ≤ A.sqrt ∧ A.sqrt ^ 2 ≤ max A 0 ∧ max A 0 < (A.sqrt + 1) ^ 2 := by
  rw [← Int.ofNat_toNat, Int.sqrt]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.sqrt_le' A.toNat, by exact_mod_cast Nat.lt_succ_sqrt' A.toNat⟩

theorem sub_le_of_sq {r ρ D : ℝ} (r0 : 0 ≤ r) (ρ0 : 0 < ρ) (h : |r ^ 2 - ρ ^ 2| ≤ D) :
    |r - ρ| ≤ D / ρ ∧ ∀ s, 0 ≤ s → D ≤ s ^ 2 → |r - ρ| ≤ s := by
  rw [sq_sub_sq, abs_mul, abs_of_pos (by linarith : 0 < r + ρ)] at h
  have a := abs_nonneg (r - ρ)
  have b : |r - ρ| ≤ r + ρ := abs_le.2 ⟨by linarith, by linarith⟩
  exact ⟨by rw [le_div_iff₀ ρ0]; nlinarith, fun s s0 hs => (abs_le_of_sq_le_sq' (by nlinarith) s0).2⟩

theorem floor_mem {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : (Fin.ofNat (2 ^ 64) ⌊2 ^ 64 * y⌋₊).val = ⌊2 ^ 64 * y⌋₊ ∧
    (⌊2 ^ 64 * y⌋₊ : ℝ) ≤ 2 ^ 64 * y ∧ 2 ^ 64 * y < ⌊2 ^ 64 * y⌋₊ + 1 ∧ ⌊2 ^ 64 * y⌋₊ < 2 ^ 64 := by
  have l : ⌊2 ^ 64 * y⌋₊ < 2 ^ 64 := (Nat.floor_lt (by positivity)).2 (by push_cast; linarith)
  exact ⟨Nat.mod_eq_of_lt l, Nat.floor_le (by positivity), Nat.lt_floor_add_one _, l⟩

theorem sq_ge {y : ℝ} (y0 : 0 < y) {k : ℕ} (h : y ≤ 2⁻¹ ^ k) : 1.386 * k ≤ -2 * log y := by
  have := log_le_log y0 h
  rw [log_pow, log_inv] at this
  nlinarith [log_two_gt_d9, (k.cast_nonneg : (0 : ℝ) ≤ k)]

theorem far_le {D ρ a b : ℝ} (a0 : 0 < a) (h : a ^ 2 ≤ ρ ^ 2) (ρ0 : 0 < ρ) (hD : D ≤ 2⁻¹ ^ 41 * a + b) (hb : b ≤ 2⁻¹ ^ 32 * ρ ^ 2) :
    D / ρ ≤ 2⁻¹ ^ 41 + 2⁻¹ ^ 32 * ρ := by
  have := (abs_le_of_sq_le_sq' h ρ0.le).2
  rw [div_le_iff₀ ρ0]
  linarith

/-- The radius. -/
theorem radius_err {y : ℝ} {x : ℕ} (x0 : 2 ^ 28 ≤ x) (x1 : x < 2 ^ 64) (h0 : (x : ℝ) ≤ 2 ^ 64 * y) (h1 : 2 ^ 64 * y < x + 1) :
    let ρ := √(-2 * log y); let r : ℝ := (-2 * lnf (x + 1) * 2 ^ 48).sqrt / 2 ^ 48
    0 < ρ ∧ 0 ≤ r ∧ r ≤ 7.1 ∧ |r - ρ| ≤ root * min 1 (root / ρ) + 2⁻¹ ^ 41 + 2⁻¹ ^ 32 * ρ ∧
      |r ^ 2 - ρ ^ 2| ≤ 2⁻¹ ^ 40 + 2⁻¹ ^ 32 * ρ ^ 2 := by
  have e0 : 28 ≤ (x + 1).log2 := (Nat.le_log2 (by omega)).2 (by omega)
  have e1 : (x + 1).log2 ≤ 64 := Nat.lt_succ_iff.1 ((Nat.log2_lt (by omega)).2 (by omega))
  have e63 : 2 ^ 63 ≤ x → 63 ≤ (x + 1).log2 := fun h => (Nat.le_log2 (by omega)).2 (by omega)
  have l := lnf_err (x := x + 1) (by omega) e1
  obtain ⟨R0, R1, R2⟩ := root_err (-2 * lnf (x + 1) * 2 ^ 48)
  have up : ∀ k : ℕ, k ≤ 64 → x < 2 ^ (64 - k) → y ≤ 2⁻¹ ^ k := fun k hk h => by
    have : (x : ℝ) + 1 ≤ 2 ^ (64 - k) := by exact_mod_cast h
    have e : (2 : ℝ) ^ (64 - k) = 2 ^ 64 * 2⁻¹ ^ k := by rw [pow_sub₀ _ two_ne_zero hk, inv_pow]
    nlinarith
  generalize (x + 1).log2 = e at *
  generalize (-2 * lnf (x + 1) * 2 ^ 48).sqrt = R at *
  generalize lnf (x + 1) = L at *
  intro ρ r
  have X0 : (2 : ℝ) ^ 28 ≤ x := by exact_mod_cast x0
  have X1 : (x : ℝ) + 1 ≤ 2 ^ 64 := by exact_mod_cast x1
  have y0 : 0 < y := by linarith
  have y1 : y < 1 := by linarith
  have P0 : 0 < -2 * log y := by linarith [log_neg y0 y1]
  have ρ0 : 0 < ρ := sqrt_pos.2 P0
  have ρ2 : ρ ^ 2 = -2 * log y := sq_sqrt P0.le
  have r0 : 0 ≤ r := div_nonneg (by exact_mod_cast R0) (by positivity)
  have hR : (R : ℝ) = 2 ^ 48 * r := by simp only [r]; ring
  clear_value ρ r
  have R1' : (R : ℝ) ^ 2 ≤ max (-2 * L * 2 ^ 48 : ℝ) 0 := by exact_mod_cast R1
  have R2' : max (-2 * L * 2 ^ 48 : ℝ) 0 < (R + 1) ^ 2 := by exact_mod_cast R2
  rw [hR] at R1' R2'
  have cell := log_sub_le (a := y) (b := (x + 1) / 2 ^ 64) y0 (by linarith)
  have xp : (0 : ℝ) < x := by linarith
  have c2 : ((x + 1) / 2 ^ 64 - y) / y ≤ 1 / x := by rw [div_le_div_iff₀ y0 xp]; nlinarith
  have i0 : (0 : ℝ) < 1 / x := by positivity
  have inv : ∀ k : ℕ, 2 ^ k ≤ x → (1 : ℝ) / x ≤ 2⁻¹ ^ k := fun k h => by
    rw [inv_pow, ← one_div]; exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
  have i28 := inv 28 x0
  push_cast at l
  have e0' : (28 : ℝ) ≤ e := by exact_mod_cast e0
  have e1' : (e : ℝ) ≤ 64 := by exact_mod_cast e1
  generalize log ((x + 1) / 2 ^ 64) = l' at *
  generalize (1 : ℝ) / x = i at *
  obtain ⟨l1, l2⟩ := abs_le.1 l
  have top : -2 * log y ≤ 49.91 := by
    have := log_le_log (x := 2⁻¹ ^ 36) (by positivity) (show _ ≤ y by linarith)
    rw [log_pow, log_inv] at this
    push_cast at this; linarith [log_two_lt_d9]
  have hi : r ^ 2 - ρ ^ 2 ≤ (78.6 + (64 - e)) / 2 ^ 48 := by
    rcases le_total (-2 * L * 2 ^ 48 : ℝ) 0 with c | c
    · rw [max_eq_right c] at R1'; linarith
    · rw [max_eq_left c] at R1'; linarith [cell.1]
  have r7 : r ≤ 7.1 := (abs_le_of_sq_le_sq' (by linarith) (by norm_num)).2
  have lo : ρ ^ 2 - r ^ 2 ≤ (78.6 + (64 - e) + 2 * r + 0.01) / 2 ^ 48 + 2 * i := by
    have := (le_max_left _ _).trans_lt R2'
    linarith [cell.2]
  have D : |r ^ 2 - ρ ^ 2| ≤ (78.6 + (64 - e) + 2 * r + 0.01) / 2 ^ 48 + 2 * i := abs_le.2 ⟨by linarith, by linarith⟩
  have g0 : 0 ≤ root * min 1 (root / ρ) := by unfold root; positivity
  have far : x < 2 ^ 56 → 11 ≤ ρ ^ 2 ∧ 2 * i ≤ 2⁻¹ ^ 32 * ρ ^ 2 := fun h => by
    have a := sq_ge y0 (up 8 (by norm_num) h)
    refine ⟨by push_cast at a; linarith, ?_⟩
    rcases lt_or_ge x (2 ^ 40) with c | c
    · have := sq_ge y0 (up 24 (by norm_num) c); push_cast at this; linarith
    · have := inv 40 c; push_cast at a; linarith
  refine ⟨ρ0, r0, r7, ?_, ?_⟩
  · obtain ⟨k1, k2⟩ := sub_le_of_sq r0 ρ0 D
    rcases lt_or_ge x (2 ^ 56) with c | c
    · obtain ⟨a, b⟩ := far c
      have := k1.trans (far_le (a := 3.3) (by norm_num) (by linarith) ρ0 (by linarith) b)
      linarith
    have i56 := inv 56 c
    rcases lt_or_ge x (2 ^ 63) with c' | c'
    · have a := sq_ge y0 (up 1 (by norm_num) c')
      push_cast at a
      have := k1.trans (far_le (a := 1.17) (b := 0) (by norm_num) (by linarith) ρ0 (by linarith) (by positivity))
      linarith
    · have e63' : (63 : ℝ) ≤ e := by exact_mod_cast e63 c'
      have c'' : (2 : ℝ) ^ 63 ≤ x := by exact_mod_cast c'
      have small : -2 * log y ≤ 1.39 := by
        have := log_le_log (x := 2⁻¹) (by positivity) (show _ ≤ y by linarith)
        rw [log_inv] at this; linarith [log_two_lt_d9]
      have r1 : r ≤ 1.2 := (abs_le_of_sq_le_sq' (by linarith) (by norm_num)).2
      have d : (78.6 + (64 - e) + 2 * r + 0.01) / 2 ^ 48 + 2 * i ≤ root ^ 2 := by unfold root; linarith
      have rp : 0 ≤ root := by unfold root; positivity
      have m : |r - ρ| ≤ root * min 1 (root / ρ) := by
        rw [mul_min_of_nonneg _ _ rp, mul_one, ← mul_div_assoc, ← sq]
        exact le_min (k2 _ rp d) (k1.trans (div_le_div_of_nonneg_right d ρ0.le))
      have : (0 : ℝ) ≤ 2⁻¹ ^ 41 + 2⁻¹ ^ 32 * ρ := by positivity
      linarith
  · refine D.trans ?_
    rcases lt_or_ge x (2 ^ 56) with c | c
    · linarith [(far c).2]
    · have := inv 56 c
      have : (0 : ℝ) ≤ 2⁻¹ ^ 32 * ρ ^ 2 := by positivity
      linarith

theorem scaled_err {R c : ℤ} {r z z' : ℝ} (hR : r = R / 2 ^ 48) (r0 : 0 ≤ r) (r7 : r ≤ 7.1) (h : |(c : ℝ) - 2 ^ 48 * z'| ≤ 19)
    (h' : |z' - z| ≤ 7 / 2 ^ 48) : |(times R c : ℝ) / 2 ^ 48 - r * z| ≤ 2⁻¹ ^ 40 := by
  have t := abs_le.1 (times_err R c)
  have k : |r * (c - 2 ^ 48 * z)| ≤ 7.1 * 26 := by
    rw [abs_mul, abs_of_nonneg r0]
    refine mul_le_mul r7 ?_ (abs_nonneg _) (by norm_num)
    rw [abs_le] at h h' ⊢; constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  rw [show (R : ℝ) * c / 2 ^ 48 = r * c by rw [hR]; ring] at t
  rw [abs_le] at k ⊢
  constructor <;> linarith [k.1, k.2, t.1, t.2]

theorem pairErr : PairErr := by
  rintro ⟨y, z⟩ ⟨⟨y0 : 0 ≤ y, y1 : y < 1⟩, z0 : 0 ≤ z, z1 : z < 1⟩ hb
  obtain ⟨a0, a1, a2, a3⟩ := floor_mem y0 y1
  obtain ⟨b0, b1, b2, b3⟩ := floor_mem z0 z1
  have w1 : (word (y, z)).1.val = ⌊2 ^ 64 * y⌋₊ := a0
  have w2 : (word (y, z)).2.val = ⌊2 ^ 64 * z⌋₊ := b0
  have hb' : 2 ^ 28 ≤ ⌊2 ^ 64 * y⌋₊ := w1 ▸ hb
  obtain ⟨ρ0, r0, r7, k1, k2⟩ := radius_err hb' a3 a1 a2
  simp only [pair, w1, w2]
  generalize ⌊2 ^ 64 * z⌋₊ = n at *
  obtain ⟨c, s⟩ := cossin_err (v := n / 2 ^ 16) (by omega)
  have v1 : ((n / 2 ^ 16 : ℕ) : ℝ) * 2 ^ 16 ≤ n := by exact_mod_cast Nat.div_mul_le_self n (2 ^ 16)
  have v2 : (n : ℝ) + 1 ≤ ((n / 2 ^ 16 : ℕ) + 1) * 2 ^ 16 := by exact_mod_cast (show n + 1 ≤ (n / 2 ^ 16 + 1) * 2 ^ 16 by omega)
  have ang : |2 * π * (n / 2 ^ 16 : ℕ) / 2 ^ 48 - 2 * π * z| ≤ 7 / 2 ^ 48 := by
    generalize ((n / 2 ^ 16 : ℕ) : ℝ) = v at *
    have p := pi_pos; have p' := pi_lt_d2
    rw [show 2 * π * v / 2 ^ 48 - 2 * π * z = -(2 * π * (z - v / 2 ^ 48)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    have h1 : 2 * π ≤ 7 := by linarith
    have h2 : z - v / 2 ^ 48 ≤ 1 / 2 ^ 48 := by linarith
    exact (mul_le_mul h1 h2 (by linarith) (by norm_num)).trans_eq (by ring)
  exact ⟨ρ0, _, r0, r7, k1, k2, scaled_err rfl r0 r7 c ((abs_cos_sub_cos_le _ _).trans ang),
    scaled_err rfl r0 r7 s ((abs_sin_sub_sin_le _ _).trans ang)⟩

end Pingo.Scores.Twist
