import Graupel.Lopsided.Proof.Facts
import Graupel.Proof.HeadPolyCurve
import Graupel.Proof.HeadWinBase
/-! # The mean of the model's polynomial along a run

Along exact steps the sum telescopes, by kernel checks on rational coefficients. Moving each step by at most 2e-10
changes a term by at most 1e-19 of its weight. -/
noncomputable section
namespace Graupel.Lopsided.Win
open Finset Real Graupel.Rejection Mldsa.LawG.VG Graupel.Proof.Head
open Graupel.Proof.Head.Win (tau_lo tau_hi tt_real nat_eq)
open Graupel.Proof.Head.Cells (cells cells_spec dv ev ev_range lipschitz)

theorem exp_far : exp (-3.6) ≤ 1 / 33 := by
  have h := sum_le_exp_of_nonneg (x := 3.6) (by norm_num) 8
  rw [exp_neg, one_div]
  refine inv_anti₀ (by norm_num) (le_trans ?_ h)
  norm_num [sum_range_succ, Nat.factorial]
theorem weights_lo {o : ℕ → ℝ} (h : ∀ j < 2944, |o j - j * tau| ≤ 2 / 10 ^ 10) {n : ℕ} (hn : 2680 ≤ n) :
    700 ≤ ∑ j ∈ range n, exp (-o j) := by
  have step : ∀ j ∈ range 2680, 0.999 * (0.998646 : ℝ) ^ j ≤ exp (-o j) := fun j hj => by
    have a := (abs_le.1 (h j (by have := mem_range.1 hj; omega))).2
    have b : (0.998646 : ℝ) ^ j ≤ exp (j * -tau) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-tau), tau_hi]) j
    calc _ ≤ exp (-(2 / 10 ^ 10)) * exp (j * -tau) :=
          mul_le_mul (by linarith [add_one_le_exp (-(2 / 10 ^ 10 : ℝ))]) b (by positivity) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have last : (0.998646 : ℝ) ^ 2680 ≤ 1 / 33 :=
    calc _ ≤ exp (-0.001354) ^ 2680 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-0.001354)]) _
      _ ≤ exp (-3.6) := by rw [← exp_nat_mul]; exact exp_le_exp.2 (by norm_num)
      _ ≤ _ := exp_far
  have geo := mul_neg_geom_sum (0.998646 : ℝ) 2680
  have a := sum_le_sum step
  have b : ∑ j ∈ range 2680, exp (-o j) ≤ ∑ j ∈ range n, exp (-o j) :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hn) fun _ _ _ => (exp_pos _).le
  rw [← mul_sum] at a
  generalize (0.998646 : ℝ) ^ 2680 = z at last geo
  generalize ∑ j ∈ range 2680, (0.998646 : ℝ) ^ j = y at a geo
  linarith

def value (c : ℕ → ℚ) (x : ℝ) : ℝ := ∑ i ∈ range 11, (c i : ℝ) * x ^ i
def moved (c : ℕ → ℚ) (s : ℚ) (i : ℕ) : ℚ := ∑ j ∈ range 11, c j * (s ^ (j - i) * j.choose i)
def size (c : ℕ → ℚ) (R : ℚ) : ℚ := ∑ i ∈ range 11, |c i| * R ^ i
theorem value_moved (c : ℕ → ℚ) (s : ℚ) (x : ℝ) : value c (x + s) = value (moved c s) x := by
  simp only [value, moved, Rat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [add_pow, sum_subset (range_subset_range.2 (mem_range.1 hj)) fun i _ hi => by
    rw [Nat.choose_eq_zero_of_lt (by simpa using hi), Nat.cast_zero, mul_zero], mul_sum]
  exact sum_congr rfl fun i _ => by push_cast; ring
theorem value_le {c : ℕ → ℚ} {R B : ℚ} (h : size c R ≤ B) {x : ℝ} (hx : |x| ≤ R) : |value c x| ≤ B := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (Rat.cast_le.2 h))
  rw [size, Rat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_pow]; push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx i) (abs_nonneg _)
theorem value_mix (a b c : ℕ → ℚ) (p q r : ℚ) (x : ℝ) :
    value (fun i => p * a i + q * b i + r * c i) x = p * value a x + q * value b x + r * value c x := by
  simp only [value, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by push_cast; ring

def tauQ : ℚ := 349707832321 / (4096 * natUnits)
def ratio : ℚ := 998647892816077 / 10 ^ 15
def last : ℚ := 186241327598 / 10 ^ 13
def excess (i : ℕ) : ℚ := co gam i / i.factorial - if i = 0 then 1 else 0
def stepCheck (ph : List ℤ) (B : ℚ) : Bool :=
  decide (size (fun i => 1 * excess i + -1 * co ph i + ratio * moved (co ph) tauQ i) (545 / 100) ≤ B)
def meanCheck (ph av : List ℤ) (B : ℚ) : Bool := decide (size (fun i => (1 - ratio) * co ph i +
  -((1 - ratio) * last) * moved (co ph) (2944 * tauQ) i + -(1 - last) * co av i) (145 / 100) ≤ B)
def lastCheck (W : ℚ) : Bool :=
  decide (W - 1 / 10 ^ 11 ≤ (ratio - 1 / 10 ^ 15) ^ 2944) && decide ((ratio + 1 / 10 ^ 15) ^ 2944 ≤ W + 1 / 10 ^ 11)
theorem step_ok : stepCheck phi (1 / 10 ^ 19) = true := by decide +kernel
theorem mean_ok : meanCheck phi avg (1 / 10 ^ 19) = true := by decide +kernel
theorem last_ok : lastCheck last = true := by decide +kernel
theorem phi_size : size (co phi) (55 / 10) ≤ 3 / 10 ^ 7 := by decide +kernel
theorem avg_size : size (co avg) (145 / 100) ≤ 12 / 10 ^ 12 := by decide +kernel

theorem tau_cast : (tauQ : ℝ) = tau := by rw [tau, tt_real, tauQ]; push_cast; rfl
theorem plain_eq (x : ℝ) : plain x - 1 = value excess x := by
  simp only [plain, value, excess, Rat.cast_sub, sub_mul, sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => by push_cast; ring
  · simp [sum_range_succ]
theorem ratio_near : |exp (-tau) - ratio| ≤ 1 / 10 ^ 15 := by
  have h := exp_bound (x := -tau) (by rw [abs_neg, abs_of_nonneg] <;> linarith [tau_lo, tau_hi]) (n := 6) (by norm_num)
  have t : |-tau| ^ 6 ≤ 0.0014 ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_neg, abs_of_nonneg] <;> linarith [tau_lo, tau_hi]) 6
  have s : |∑ m ∈ range 6, (-tau) ^ m / m.factorial - ratio| ≤ 9 / 10 ^ 16 := by
    rw [tau, tt_real, nat_eq, abs_le]
    constructor <;> norm_num [sum_range_succ, Nat.factorial, ratio]
  rw [abs_le] at h s ⊢
  norm_num [Nat.factorial] at h t ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]
theorem last_near : |exp (-tau) ^ 2944 - last| ≤ 1 / 10 ^ 11 := by
  have r := abs_le.1 ratio_near
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 last_ok
  have a : ((last - 1 / 10 ^ 11 : ℚ) : ℝ) ≤ _ := Rat.cast_le.2 (of_decide_eq_true a)
  have b : _ ≤ ((last + 1 / 10 ^ 11 : ℚ) : ℝ) := Rat.cast_le.2 (of_decide_eq_true b)
  rw [Rat.cast_pow] at a b
  have c := pow_le_pow_left₀ (a := ((ratio - 1 / 10 ^ 15 : ℚ) : ℝ)) (b := exp (-tau)) (by norm_num [ratio])
    (by push_cast; linarith [r.1]) 2944
  have d := pow_le_pow_left₀ (b := ((ratio + 1 / 10 ^ 15 : ℚ) : ℝ)) (exp_pos (-tau)).le (by push_cast; linarith [r.2]) 2944
  have a := a.trans c
  have b := d.trans b
  push_cast at a b
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem phi_le {x : ℝ} (h : |x| ≤ 5.5) : |poly phi x| ≤ 3 / 10 ^ 7 := by
  have := value_le phi_size (x := x) (by push_cast; linarith)
  push_cast at this; exact this
theorem avg_le {x : ℝ} (h : |x| ≤ 1.45) : |poly avg x| ≤ 12 / 10 ^ 12 := by
  have := value_le avg_size (x := x) (by push_cast; linarith)
  push_cast at this; exact this
theorem step_le {x : ℝ} (h : |x| ≤ 5.45) : |plain x - 1 - poly phi x + ratio * poly phi (x + tau)| ≤ 1 / 10 ^ 19 := by
  have := value_le (of_decide_eq_true step_ok) (x := x) (by push_cast; linarith)
  rw [value_mix, ← value_moved, tau_cast, ← plain_eq] at this
  push_cast at this
  rwa [one_mul, neg_one_mul] at this
theorem mean_le {x : ℝ} (h : |x| ≤ 1.45) :
    |(1 - ratio) * (poly phi x - last * poly phi (x + 2944 * tau)) - (1 - last) * poly avg x| ≤ 1 / 10 ^ 19 := by
  have := value_le (of_decide_eq_true mean_ok) (x := x) (by push_cast; linarith)
  rw [value_mix, ← value_moved] at this
  push_cast at this
  rw [tau_cast] at this
  refine le_of_eq_of_le (congrArg _ ?_) this
  show _ = _ * poly phi x + _ * poly phi _ + _ * poly avg x
  ring

def avgL : List ℚ := (List.range 11).map (co avg)
theorem avg_eq (x : ℝ) : poly avg x = ev avgL x := (ev_range ..).symm
theorem rate_ok : cells (dv avgL) 0.0466 0.001 698 (-377 / 10 ^ 14) (377 / 10 ^ 14) = true := by decide +kernel
theorem least_ok : cells avgL 0.4758 0.001 91 (130 / 10 ^ 14) 1 = true := by decide +kernel
theorem most_ok : cells avgL (-0.32) 0.001 489 (-1) (173 / 10 ^ 14) = true := by decide +kernel
theorem kept_ok : cells avgL 0.0439 0.0005 613 (-1 / 10 ^ 14) 1 = true := by decide +kernel
theorem shape_ok : Shape := by
  simp only [Shape, avg_eq]
  refine ⟨fun v hv w hw => lipschitz (fun z hz => ?_) hw hv, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · have d := cells_spec rate_ok (x := z) (by push_cast; linarith [hz.1]) (by push_cast; linarith [hz.2])
    push_cast at d
    exact abs_le.2 ⟨by linarith [d.1], by linarith [d.2]⟩
  · have d := cells_spec least_ok (x := v) (by push_cast; linarith [hv.1]) (by push_cast; linarith [hv.2])
    push_cast at d; linarith [d.1]
  · have d := cells_spec most_ok (x := v) (by push_cast; linarith [hv.1]) (by push_cast; linarith [hv.2])
    push_cast at d; linarith [d.2]
  · have d := cells_spec kept_ok (x := v) (by push_cast; linarith [hv.1]) (by push_cast; linarith [hv.2])
    push_cast at d; linarith [d.1]

theorem step_real {x : ℝ} (h : |x| ≤ 5.45) :
    |plain x - 1 - (poly phi x - exp (-tau) * poly phi (x + tau))| ≤ 2 / 10 ^ 19 := by
  have a := abs_le.1 (step_le h)
  have hx := abs_le.1 h
  have b := mul_le_mul ratio_near (phi_le (x := x + tau) (abs_le.2 ⟨by linarith [tau_lo], by linarith [tau_hi]⟩))
    (abs_nonneg _) (by norm_num)
  rw [← abs_mul, abs_le] at b
  exact abs_le.2 ⟨by linarith [a.1, b.1], by linarith [a.2, b.2]⟩
theorem mean_real {x : ℝ} (h : |x| ≤ 1.45) : |(1 - exp (-tau)) * (poly phi x - exp (-tau) ^ 2944 *
    poly phi (x + 2944 * tau)) - (1 - exp (-tau) ^ 2944) * poly avg x| ≤ 2 / 10 ^ 19 := by
  have a := abs_le.1 (mean_le h)
  have hx := abs_le.1 h
  have p := phi_le (x := x) (by linarith)
  have q := phi_le (x := x + 2944 * tau) (abs_le.2 ⟨by linarith [tau_lo], by linarith [tau_hi]⟩)
  have w := last_near
  have w1 : |exp (-tau) ^ 2944| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (exp_pos _).le (exp_le_one_iff.2 (by linarith [tau_lo]))
  have r : |1 - (ratio : ℝ)| ≤ 2 / 10 ^ 3 := by norm_num [ratio, abs_le]
  generalize exp (-tau) ^ 2944 = W at *
  have b := mul_le_mul ratio_near p (abs_nonneg _) (by norm_num)
  have c := mul_le_mul ratio_near (mul_le_mul w1 q (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
  have d := mul_le_mul r (mul_le_mul w q (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
  have e := mul_le_mul w (avg_le h) (abs_nonneg _) (by norm_num)
  simp only [← abs_mul] at b c d e
  rw [abs_le] at b c d e ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2, e.1, e.2]

theorem exact_sum {v : ℝ} (h : v ∈ Set.Icc (-0.32 : ℝ) 1.45) :
    |∑ j ∈ range 2944, exp (-tau) ^ j * (plain (v + j * tau) - 1 - poly avg v)| ≤
      5 / 10 ^ 19 * ∑ j ∈ range 2944, exp (-tau) ^ j := by
  have m := mean_real (x := v) (abs_le.2 ⟨by linarith [h.1], h.2⟩)
  have geo := mul_neg_geom_sum (exp (-tau)) 2944
  have tele := sum_range_sub' (fun j => exp (-tau) ^ j * poly phi (v + j * tau)) 2944
  have small : exp (-tau) ^ 2944 ≤ 0.02 := by have := (abs_le.1 last_near).2; norm_num [last] at this ⊢; linarith
  have pos : 0 < 1 - exp (-tau) := sub_pos.2 (exp_lt_one_iff.2 (by linarith [tau_lo]))
  have slip : |∑ j ∈ range 2944, (exp (-tau) ^ j * (plain (v + j * tau) - 1) - (exp (-tau) ^ j * poly phi (v + j * tau) -
      exp (-tau) ^ (j + 1) * poly phi (v + (j + 1 : ℕ) * tau)))| ≤ 2 / 10 ^ 19 * ∑ j ∈ range 2944, exp (-tau) ^ j := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have j1 : (j : ℝ) ≤ 2944 := by exact_mod_cast (mem_range.1 hj).le
    have j0 : (0 : ℝ) ≤ j * tau := mul_nonneg j.cast_nonneg (by linarith [tau_lo])
    have j2 : j * tau ≤ 2944 * 0.0013531 := mul_le_mul j1 tau_hi (by linarith [tau_lo]) (by norm_num)
    have := mul_le_mul_of_nonneg_left (step_real (x := v + j * tau) (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩))
      (pow_pos (exp_pos (-tau)) j).le
    rw [← abs_of_pos (pow_pos (exp_pos (-tau)) j), ← abs_mul, abs_of_pos (pow_pos (exp_pos (-tau)) j), mul_comm _ (2 / _),
      show v + j * tau + tau = v + (j + 1 : ℕ) * tau by push_cast; ring] at this
    exact le_of_eq_of_le (congrArg _ (by ring)) this
  rw [sum_sub_distrib, tele] at slip
  simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, one_mul, Nat.cast_ofNat] at slip
  have ends : |poly phi v - exp (-tau) ^ 2944 * poly phi (v + 2944 * tau) - (∑ j ∈ range 2944, exp (-tau) ^ j) *
      poly avg v| ≤ 3 / 10 ^ 19 * ∑ j ∈ range 2944, exp (-tau) ^ j := by
    refine le_of_mul_le_mul_left ?_ pos
    rw [← geo, mul_assoc, ← mul_sub, abs_mul, abs_of_pos pos] at m
    rw [mul_left_comm, geo]
    linarith
  simp only [mul_sub _ (_ - 1) (poly avg v), sum_sub_distrib, ← sum_mul]
  rw [abs_le] at slip ends ⊢
  constructor <;> linarith [slip.1, slip.2, ends.1, ends.2]

theorem moved_term (C : Curve) {v o t : ℝ} (h : v ∈ Set.Icc (-0.32 : ℝ) 1.45) (t0 : 0 ≤ t) (t1 : t ≤ 4)
    (d : |o - t| ≤ 2 / 10 ^ 10) : exp (-t) ≤ 2 * exp (-o) ∧
      |exp (-o) * (plain (v + o) - 1 - poly avg v) - exp (-t) * (plain (v + t) - 1 - poly avg v)| ≤
        1 / 10 ^ 19 * exp (-o) := by
  have hd := abs_le.1 d
  obtain ⟨p, s, -, q⟩ := C (v + t) ⟨by linarith [h.1], by linarith [h.2]⟩
  have q := q (v + o) ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [add_sub_add_left_eq_sub] at q
  have sq : (o - t) ^ 2 ≤ (2 / 10 ^ 10) ^ 2 := sq_le_sq' hd.1 hd.2
  have a := abs_le.1 (avg_le (x := v) (abs_le.2 ⟨by linarith [h.1], h.2⟩))
  have e : |exp (o - t) - 1| ≤ 4 / 10 ^ 10 := (abs_exp_sub_one_le (by linarith)).trans (by linarith)
  have split : exp (-t) = exp (-o) * exp (o - t) := by rw [← exp_add]; congr 1; ring
  have x := mul_le_mul d s (abs_nonneg _) (by norm_num)
  have y := mul_le_mul e (abs_le.2 ⟨by linarith [(abs_le.1 p).1], by linarith [(abs_le.1 p).2]⟩ :
    |plain (v + t) - 1 - poly avg v| ≤ 5 / 10 ^ 11) (abs_nonneg _) (by norm_num)
  rw [← abs_mul, abs_le] at x y
  rw [split, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (exp_pos _), mul_comm 2, mul_comm (1 / _)]
  rw [abs_le] at q e
  exact ⟨mul_le_mul_of_nonneg_left (by linarith [e.2]) (exp_pos _).le, mul_le_mul_of_nonneg_left
    (abs_le.2 ⟨by linarith [q.1, x.1, y.2], by linarith [q.2, x.2, y.1]⟩) (exp_pos _).le⟩

theorem average_of : Curve → Shape → Average := by
  intro C H o v z
  have along {j : ℕ} (hj : j < 2944) : 0 ≤ j * tau ∧ j * tau ≤ 4 :=
    ⟨mul_nonneg j.cast_nonneg (by linarith [tau_lo]), (mul_le_mul (by exact_mod_cast hj.le : (j : ℝ) ≤ 2944) tau_hi
      (by linarith [tau_lo]) (by norm_num)).trans (by norm_num)⟩
  have full (h : v ∈ Set.Icc (-0.32 : ℝ) 1.45) : |∑ j ∈ range 2944, exp (-o j) * (plain (v + o j) - 1 - poly avg v)| ≤
      1 / 10 ^ 17 * ∑ j ∈ range 2944, exp (-o j) := by
    have term (j : ℕ) (hj : j ∈ range 2944) :=
      moved_term C h (along (mem_range.1 hj)).1 (along (mem_range.1 hj)).2 (z j (mem_range.1 hj))
    have a := sum_le_sum fun j hj => (term j hj).1
    have b := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => (term j hj).2)
    have c := exact_sum h
    simp only [← exp_nat_mul, mul_neg] at c
    have p : 0 ≤ ∑ j ∈ range 2944, exp (-o j) := sum_nonneg fun _ _ => (exp_pos _).le
    rw [← mul_sum] at a b
    rw [sum_sub_distrib] at b
    rw [abs_le] at b c ⊢
    constructor <;> linarith [b.1, b.2, c.1, c.2]
  refine ⟨full, fun n lo hi h => ?_⟩
  have a := (abs_le.1 (full ⟨by linarith [h.1], by linarith [h.2]⟩)).1
  have p : 0 ≤ ∑ j ∈ range 2944, exp (-o j) := sum_nonneg fun _ _ => (exp_pos _).le
  have b := mul_le_mul_of_nonneg_left (H.2.2.2 v h) p
  have w := weights_lo z lo
  have far (j : ℕ) (hj : j ∈ range (2944 - n)) : exp (-o (n + j)) ≤ 1 / 33 ∧
      exp (-o (n + j)) * (plain (v + o (n + j)) - 1) ≤ 1 / 10 ^ 12 := by
    have hj : n + j < 2944 := by have := mem_range.1 hj; omega
    have d := abs_le.1 (z _ hj)
    have t := along hj
    have u : 2680 * 0.001353 ≤ (n + j : ℕ) * tau :=
      mul_le_mul (by exact_mod_cast (by omega : 2680 ≤ n + j)) tau_lo (by norm_num) (Nat.cast_nonneg _)
    have e : exp (-o (n + j)) ≤ 1 / 33 := (exp_le_exp.2 (by linarith [d.1])).trans exp_far
    have c := (abs_le.1 (C (v + o (n + j)) ⟨by linarith [h.1, d.1], by linarith [h.2, d.2]⟩).1).2
    exact ⟨e, (mul_le_mul_of_nonneg_left c (exp_pos _).le).trans (by linarith)⟩
  have f1 := sum_le_card_nsmul _ _ _ fun j hj => (far j hj).1
  have f2 := sum_le_card_nsmul _ _ _ fun j hj => (far j hj).2
  have count : ((2944 - n : ℕ) : ℝ) ≤ 264 := by exact_mod_cast (by omega : 2944 - n ≤ 264)
  rw [card_range, nsmul_eq_mul] at f1 f2
  simp only [mul_sub _ (_ - 1) (poly avg v), sum_sub_distrib, ← sum_mul] at a
  rw [show range 2944 = range (n + (2944 - n)) by congr 1; omega] at a b
  simp only [sum_range_add] at a b
  linarith
end Graupel.Lopsided.Win
