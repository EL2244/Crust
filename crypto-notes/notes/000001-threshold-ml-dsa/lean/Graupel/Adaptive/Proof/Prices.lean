import Graupel.Adaptive.Proof.Smooth
import Graupel.Adaptive.Proof.Wired
/-! # The prices of one sum at the protocol's widths -/
noncomputable section
namespace Graupel.Adaptive
open Classical Real Finset Function Common Common.Gauss
open scoped ENNReal
variable {N G : ℕ} [NeZero G] {σ υ : ℝ} {d : NoiseDraw} {x : Value N}

theorem factor_le {α d : ℝ} (h : delta α ≤ d) (hd : d ≤ 1 / 100) : (1 + delta α) / (1 - delta α) ≤ 1 + 2.1 * d := by
  have := delta_nonneg α
  rw [div_le_iff₀ (by linarith)]
  nlinarith
theorem prod_le_pow {s : Finset ℕ} {f : ℕ → ℝ} {r : ℝ} {k : ℕ} (h0 : ∀ j ∈ s, 0 ≤ f j) (h : ∀ j ∈ s, f j ≤ r) (r1 : 1 ≤ r)
    (hk : #s ≤ k) : ∏ j ∈ s, f j ≤ r ^ k :=
  (prod_le_prod₀ h0 h).trans (by rw [prod_const]; exact pow_le_pow_right₀ r1 hk)
theorem second_le {κ ε : ℝ} (h1 : 1 ≤ κ) (h : κ ≤ 1 + ε) (hε : ε ≤ 1 / 2 ^ 30) :
    second 65536 κ ≤ exp (65535 * (32834 * ε ^ 2)) := by
  have a : κ ^ 65536 ≤ 1.002 := by
    refine (pow_le_pow_left₀ (by linarith) (h.trans ((add_comm ..).le.trans (add_one_le_exp ε))) _).trans ?_
    rw [← exp_nat_mul]
    refine (exp_le_exp.2 (show ((65536 : ℕ) : ℝ) * ε ≤ 1 / 1000 by push_cast; linarith)).trans ?_
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have b : (κ - 1) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  refine le_trans ?_ (add_one_le_exp _)
  have c := mul_le_mul b a (by positivity) (sq_nonneg ε)
  rw [second, mul_assoc]
  push_cast
  nlinarith [sq_nonneg ε]

theorem slope_le {α s : ℝ} (hs : 1 ≤ s) (hα : 1 ≤ α) (h : 2 * π ^ 2 * s ^ 2 + 1 ≤ 2 * π ^ 2 * α ^ 2) : slope α ≤ 7 * delta s := by
  let f (n : ℤ) : ℝ := |(n : ℝ)| * exp (-2 * π ^ 2 * α ^ 2 * n ^ 2)
  have sf : Summable f := summable_slope hα
  have term (y : ℝ) : |y| * exp (-2 * π ^ 2 * α ^ 2 * y ^ 2) ≤ exp (-2 * π ^ 2 * s ^ 2 * y ^ 2) := by
    have h1 : |y| ≤ exp (y ^ 2) := by nlinarith [add_one_le_exp (y ^ 2), sq_abs y, sq_nonneg (|y| - 1), abs_nonneg y]
    refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.2 (by nlinarith [sq_nonneg y])
  have s1 : Summable fun n : ℕ => f (n + 1) := sf.comp_injective fun a b h => by simpa using h
  have s2 : Summable fun n : ℕ => f (-(n + 1)) := sf.comp_injective fun a b h => by simpa using h
  have g := summable_delta (s := s) (by linarith)
  have b1 := s1.tsum_le_tsum (fun n => by simpa [f] using term (n + 1)) g
  have b2 := s2.tsum_le_tsum (fun n => by
    have := term (n + 1)
    simp only [f]; push_cast; rwa [abs_neg, neg_sq]) g
  have t : tsum f ≤ delta s := by
    rw [tsum_of_add_one_of_neg_add_one s1 s2, delta, show f 0 = 0 by simp [f]]; linarith
  have d1 : delta α ≤ 1 / 2 ^ 11 := delta_le_pow 11 0 1 (by linarith) le_rfl (by norm_num) le_rfl (by push_cast; nlinarith)
  have := delta_nonneg s
  have := pi_lt_d2
  have := pi_pos
  rw [slope, div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 2 * π)]

theorem link_ge (h0 : 0 ≤ υ) (h : υ < σ) {w : ℝ} (w0 : 0 ≤ w) {m : ℕ} (hm : 1 ≤ m)
    (hw : w ^ 2 * ((m + 1) * σ ^ 2 - υ ^ 2) ≤ σ ^ 2 * (m * σ ^ 2 - υ ^ 2)) : w ≤ σ * left σ υ m / left σ υ (m + 1) := by
  have p1 := left_pos h0 h hm
  have p2 := left_pos h0 h (by omega : 1 ≤ m + 1)
  have : 0 < σ := by linarith
  rw [le_div_iff₀ p2]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, left_sq h0 h hm, left_sq h0 h (by omega : 1 ≤ m + 1)]
  exact_mod_cast hw

theorem Value.Is.least (h : x.Is G d) : least d ≤ x.σ ^ 2 := h.2.1 ▸ least_le h.1
theorem Value.Is.four (h : x.Is G d) : 4.0068 ≤ x.σ ^ 2 := by
  refine le_trans ?_ h.least
  have := h.1
  cases d <;> first | contradiction | norm_num [Adaptive.least]
theorem Value.Is.nonneg (h : x.Is G d) : 0 ≤ x.σ := h.2.1 ▸ deviation_nonneg d
theorem Value.Is.fits (h : x.Is G d) : x.Fits := ⟨sqrt_le_iff.2 ⟨h.nonneg, by linarith [h.four]⟩, h.2.2.1⟩
theorem Value.Is.hidden (h : x.Is G d) : x.υ = 0 ∨ (x.υ = 2 ^ 11 * 1.5 / 769 ∧ 18.0705 ≤ x.σ ^ 2) := by
  by_cases e : d = .place
  · subst e; exact .inr ⟨((if_pos rfl).mp h.2.2.2).1, h.least⟩
  · exact .inl ((if_neg e).mp h.2.2.2).1
theorem Value.Is.smooth (h : x.Is G d) (hG : 8 ≤ G) : x.Smooth (1 + 1 / 2 ^ 59) := by
  by_cases e : d = .place
  · subst e; exact lockSmooth_holds N G x hG h
  obtain ⟨a, b⟩ := (if_neg e).mp h.2.2.2
  have p := sigma_pos h.fits.1
  have := h.four
  rw [Value.Smooth, a, b]
  refine ⟨le_rfl, p, link_ge le_rfl p zero_le_one le_rfl (by push_cast; nlinarith), fun m u _ => ?_⟩
  simp only [PMF.pure_bind, add_zero, and_self]
  exact .of_eq rfl (ENNReal.one_le_ofReal.2 (by norm_num))

/-! ## From the real draws to chains -/
theorem band_le {a b : ℝ} (hσ : √2 ≤ σ) (ha : ∀ s, σ ^ 2 / 2 ≤ s ^ 2 → 0 < s → delta s ≤ a) (a1 : a ≤ 1 / 100)
    (hb : ∀ s, σ ^ 2 * 2 / 3 ≤ s ^ 2 → 0 < s → delta s ≤ b) (b1 : b ≤ 1 / 100) (h1 : 1 ≤ N) (hN : N ≤ 128) :
    band σ N ≤ (1 + 2.1 * b) ^ 126 * (1 + 2.1 * a) := by
  have p := sigma_pos hσ
  have e (i : ℕ) : (σ * √(((i : ℝ) + 1) / (i + 2))) ^ 2 = σ ^ 2 * ((i + 1) / (i + 2)) := by rw [mul_pow, sq_sqrt (by positivity)]
  have b0 : 0 ≤ b := (delta_nonneg _).trans (hb σ (by nlinarith) p)
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  refine (band_mono hσ hN).trans ?_
  rw [band, show 128 - 1 = 126 + 1 from rfl, prod_range_succ']
  refine mul_le_mul (prod_le_pow (fun i _ => zero_le_one.trans (one_le_factor (one_le_width hσ (i + 1))))
    (fun i _ => factor_le (hb _ ?_ (by positivity)) b1) (by linarith) (card_range _).le)
    (factor_le (ha _ (by rw [e]; norm_num; linarith) (by positivity)) a1)
    (zero_le_one.trans (one_le_factor (one_le_width hσ 0))) (by positivity)
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [e, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]; push_cast; linarith

def α₁ (d : NoiseDraw) : ℝ := if d = .two then 4.02 / 2 ^ 86 else 1 / 2 ^ 170
theorem Value.Is.draws (h : x.Is G d) (hN : N ≤ 128) : second 65536 (band x.σ N ^ 2) ^ N ≤ exp (65535 * α₁ d) := by
  have h1 : 1 ≤ N := le_trans (card_pos.2 h.2.2.1) (card_le x.H)
  have b1 := one_le_band h.fits.1 N
  have key {c ε : ℝ} (hc : band x.σ N ≤ c) (e : c ^ 2 ≤ 1 + ε) (e' : ε ≤ 1 / 2 ^ 30) (t : 128 * (32834 * ε ^ 2) ≤ α₁ d) :
      second 65536 (band x.σ N ^ 2) ^ N ≤ exp (65535 * α₁ d) := by
    have s := second_le (one_le_pow₀ b1) ((pow_le_pow_left₀ (by linarith) hc 2).trans e) e'
    refine (pow_le_pow_left₀ (zero_le_one.trans (one_le_second (one_le_pow₀ b1) (by norm_num))) s N).trans ?_
    rw [← exp_nat_mul]
    have : (N : ℝ) ≤ 128 := by exact_mod_cast hN
    exact exp_le_exp.2 (by nlinarith [sq_nonneg ε])
  by_cases e : d = .two
  · have := h.four
    refine key (ε := 2.001 / 2 ^ 54) ((band_le (a := 1 / 2 ^ 56) (b := 1 / 2 ^ 75) h.fits.1
      (fun s hs p => delta_le_pow 56 0 1 p le_rfl (by norm_num) (by norm_num) (by push_cast; linarith)) (by norm_num)
      (fun s hs p => delta_le_pow 75 0 1 p le_rfl (by norm_num) (by norm_num) (by push_cast; linarith)) (by norm_num) h1 hN).trans
      (show _ ≤ 1 + 1 / 2 ^ 54 by norm_num)) (by norm_num) (by norm_num) (by norm_num [α₁, e])
  · have : 18 ≤ x.σ ^ 2 := by
      refine le_trans ?_ h.least
      have := h.1
      cases d <;> first | contradiction | norm_num [Adaptive.least]
    have w (s : ℝ) (hs : 9 ≤ s ^ 2) (p : 0 < s) : delta s ≤ 1 / 2 ^ 200 :=
      delta_le_pow 200 0 1 p le_rfl (by norm_num) (by norm_num) (by push_cast; linarith)
    refine key (ε := 1 / 2 ^ 100) ((band_le h.fits.1 (fun s hs p => w s (by linarith) p) (by norm_num)
      (fun s hs p => w s (by linarith) p) (by norm_num) h1 hN).trans
      (show _ ≤ 1 + 1 / 2 ^ 102 by norm_num)) (by norm_num) (by norm_num) (by norm_num [α₁, e])

/-! ## The shift -/
def rounding (r : Bool) (d : NoiseDraw) : ℝ := if r then 2 * 128 / 2 ^ d.bits else 0
def split (r : Bool) (d : NoiseDraw) : ℝ := if d = .place then if r then 0.1934 else 0.001 else 1000
def steep (d : NoiseDraw) : ℝ := if d = .two then 7 / 2 ^ 54 else 7 / 2 ^ 112
def α₂ (r : Bool) (d : NoiseDraw) : ℝ :=
  2341 * (1 + 1 / split r d) * rounding r d ^ 2 / least d + 257 * steep d * (1 / 2 ^ 45 + rounding r d)
def β₂ (r : Bool) (d : NoiseDraw) : ℝ := 2341 * (1 + split r d) / least d + 257 * steep d * 2 ^ 43
theorem rounding_nonneg (r d) : 0 ≤ rounding r d := by unfold rounding; split_ifs <;> positivity
theorem split_pos (r d) : 0 < split r d := by unfold split; split_ifs <;> norm_num
theorem steep_pos (d) : 0 < steep d := by unfold steep; split_ifs <;> norm_num
theorem least_pos (d) : 0 < least d := by cases d <;> norm_num [least]

theorem Value.Is.slope (h : x.Is G d) : slope (x.σ / √2) ≤ steep d := by
  have q : (x.σ / √2) ^ 2 = x.σ ^ 2 / 2 := by rw [div_pow, sq_sqrt (by norm_num)]
  have w : 1 ≤ x.σ / √2 := (one_le_div (by positivity)).2 h.fits.1
  have := pi_sq_gt
  have := h.four
  by_cases e : d = .two
  · have a := slope_le (s := 1.39) (by norm_num) w (by rw [q]; nlinarith)
    have b : delta 1.39 ≤ 1 / 2 ^ 54 := delta_le_pow 54 0 1 (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    rw [steep, if_pos e]; linarith
  · have : 18 ≤ x.σ ^ 2 := by
      refine le_trans ?_ h.least
      have := h.1
      cases d <;> first | contradiction | norm_num [Adaptive.least]
    have a := slope_le (s := 2) (by norm_num) w (by rw [q]; nlinarith)
    have b : delta 2 ≤ 1 / 2 ^ 112 := delta_le_pow 112 0 1 (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    rw [steep, if_neg e]; linarith

theorem Value.Is.shift (h : x.Is G d) (hN : N ≤ 128) (r : Bool) :
    4682 * (4682 - 1) * x.e ^ 2 / (2 * x.σ ^ 2) + N * (2 * 4682 * |x.e| * Adaptive.slope (x.σ / √2)) ≤
      4681 * α₂ r d + 4681 * β₂ r d * x.excess r d ^ 2 := by
  have e0 : 0 ≤ x.excess r d := le_max_left ..
  have e1 : |x.e| ≤ x.excess r d + rounding r d := sub_le_iff_le_add.1 (le_max_right ..)
  have n : (N : ℝ) ≤ 128 := by exact_mod_cast hN
  have s0 := slope_nonneg ((one_le_div (by positivity)).2 h.fits.1)
  have s1 := h.slope
  have l0 := least_pos d
  have l1 := h.least
  have r0 := rounding_nonneg r d
  have t0 := split_pos r d
  have u0 := steep_pos d
  rw [α₂, β₂]
  generalize x.excess r d = E at *
  generalize rounding r d = ρ at *
  generalize split r d = t at *
  have a : x.e ^ 2 ≤ (1 + t) * E ^ 2 + (1 + 1 / t) * ρ ^ 2 := by
    have : 2 * E * ρ ≤ t * E ^ 2 + 1 / t * ρ ^ 2 := by
      have : t * E ^ 2 + 1 / t * ρ ^ 2 - 2 * E * ρ = (t * E - ρ) ^ 2 / t := by field_simp; ring
      linarith [div_nonneg (sq_nonneg (t * E - ρ)) t0.le]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) e1 2, sq_abs x.e]
  have b : |x.e| ≤ 2 ^ 43 * E ^ 2 + (1 / 2 ^ 45 + ρ) := by nlinarith [sq_nonneg (E - 1 / 2 ^ 44)]
  have c : 4682 * (4682 - 1) * x.e ^ 2 / (2 * x.σ ^ 2) ≤
      4682 * (4682 - 1) * ((1 + t) * E ^ 2 + (1 + 1 / t) * ρ ^ 2) / (2 * Adaptive.least d) := by gcongr
  have f : N * (2 * 4682 * |x.e| * Adaptive.slope (x.σ / √2)) ≤
      128 * (2 * 4682 * (2 ^ 43 * E ^ 2 + (1 / 2 ^ 45 + ρ)) * steep d) := by gcongr
  have g : 0 ≤ (2 ^ 43 * E ^ 2 + (1 / 2 ^ 45 + ρ)) * steep d := by positivity
  refine (add_le_add c f).trans ?_
  have i : 4682 * (4682 - 1) * ((1 + t) * E ^ 2 + (1 + 1 / t) * ρ ^ 2) / (2 * Adaptive.least d) =
      4681 * (2341 * (1 + 1 / t) * ρ ^ 2 / Adaptive.least d) + 4681 * (2341 * (1 + t) / Adaptive.least d) * E ^ 2 := by
    field_simp; ring
  rw [i]
  nlinarith

/-! ## The hidden part -/
theorem Value.Is.hides (h : x.Is G d) (hG : 8 ≤ G) (hN : N ≤ 128) :
    second 65536 (1 + 1 / 2 ^ 59) * ∏ m ∈ Ico 1 N, second 65536 ((drift x.σ x.υ N m * (1 + 1 / 2 ^ 59)) ^ 2) ≤
      exp (65535 * (7.6 / 2 ^ 89)) := by
  have sm := h.smooth hG
  obtain ⟨h0, h1, hw, -⟩ := id sm
  have s4 := h.four
  have g {s c : ℝ} (hs : delta s ≤ c) (c1 : c ≤ 1 / 100) : gap s ≤ 1 + 2.1 * c := factor_le hs c1
  have d74 {s : ℝ} (hs : 1.63 ≤ s) : gap s ≤ 1 + 2.1 * (1 / 2 ^ 74) :=
    g (delta_le_pow 74 0 1 (by linarith) le_rfl (by norm_num) (by norm_num) (by push_cast; nlinarith)) (by norm_num)
  have l2 {j : ℕ} (hj : 2 ≤ j) : 1.63 ≤ left x.σ x.υ j :=
    le_trans (by nlinarith [h.nonneg]) ((le_left_two h0 h1).trans (left_mono _ _ hj))
  have k2 {j : ℕ} (hj : 2 ≤ j) : 1.63 ≤ x.σ * left x.σ x.υ j / left x.σ x.υ (j + 1) := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    refine link_ge h0 h1 (by norm_num) (by omega) ?_
    rcases h.hidden with e | ⟨e, s⟩ <;> rw [e]
    · nlinarith [mul_le_mul_of_nonneg_left s4 (by positivity : 0 ≤ j * x.σ ^ 2)]
    · nlinarith [mul_le_mul_of_nonneg_left s (by nlinarith : 0 ≤ j * x.σ ^ 2 - (2 ^ 11 * 1.5 / 769) ^ 2)]
  have gp {j : ℕ} (hj : 1 ≤ j) := one_le_gap (one_le_left h0 h1 hw hj)
  have gk {j : ℕ} (hj : 1 ≤ j) := one_le_gap (one_le_link h0 h1 hw hj)
  have tri {a b c a' b' c' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (a0 : 1 ≤ a) (b0 : 1 ≤ b) (c0 : 1 ≤ c) :
      a * b * c ≤ a' * b' * c' :=
    mul_le_mul (mul_le_mul ha hb (by linarith) (by linarith)) hc (by linarith) (mul_nonneg (by linarith) (by linarith))
  have late {m : ℕ} (hm : 2 ≤ m) : drift x.σ x.υ N m ≤ 1 + 1 / 2 ^ 64 := by
    refine (prod_le_pow (r := 1 + 6.4 / 2 ^ 74) (k := 128) (fun j hj => ?_) (fun j hj => ?_) (by norm_num)
      (by rw [Nat.card_Ico]; omega)).trans (by norm_num)
    all_goals have := hm.trans (mem_Ico.1 hj).1
    · exact mul_nonneg (mul_nonneg (by linarith [gp (j := j) (by omega)]) (by linarith [gp (j := j + 1) (by omega)]))
        (by linarith [gk (j := j) (by omega)])
    · exact (tri (d74 (l2 this)) (d74 (l2 (by omega))) (d74 (k2 this)) (gp (by omega)) (gp (by omega)) (gk (by omega))).trans
        (by norm_num)
  have s0 := second_le (κ := 1 + 1 / 2 ^ 59) (by norm_num) le_rfl (by norm_num)
  by_cases n1 : N ≤ 1
  · rw [Ico_eq_empty_of_le n1, prod_empty, mul_one]
    exact s0.trans (exp_le_exp.2 (by norm_num))
  have l1 : gap (left x.σ x.υ 1) ≤ 1 + 2.1 * (0.92 / 2 ^ 59) := by
    refine g (delta_le_pow 59 0.14 _ (left_pos h0 h1 le_rfl) (by norm_num) (by norm_num) (by norm_num) ?_) (by norm_num)
    rw [left_sq h0 h1 le_rfl]
    rcases h.hidden with e | ⟨e, s⟩ <;> rw [e] <;> push_cast <;> linarith
  have k1 : gap (x.σ * left x.σ x.υ 1 / left x.σ x.υ (1 + 1)) ≤ 1 + 2.1 * (0.64 / 2 ^ 52) := by
    have : 1.375 ≤ x.σ * left x.σ x.υ 1 / left x.σ x.υ (1 + 1) := by
      rcases h.hidden with e | ⟨e, s⟩
      · exact link_ge h0 h1 (by norm_num) le_rfl (by rw [e]; push_cast; nlinarith)
      · rw [e]; exact lock_link h.nonneg s
    exact g (delta_le_pow 52 0.83 _ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by push_cast; nlinarith)) (by norm_num)
  have first : drift x.σ x.υ N 1 ≤ 1 + 1.3595 / 2 ^ 52 := by
    rw [drift, prod_eq_prod_Ico_succ_bot (by omega), ← drift]
    exact (mul_le_mul (tri l1 (d74 (l2 le_rfl)) k1 (gp le_rfl) (gp (by omega)) (gk le_rfl)) (late le_rfl)
      (zero_le_one.trans (one_le_drift h0 h1 hw N (by omega))) (by positivity)).trans (by norm_num)
  have sq {m : ℕ} (hm : 1 ≤ m) {c ε : ℝ} (hc : drift x.σ x.υ N m ≤ c) (e : (c * (1 + 1 / 2 ^ 59)) ^ 2 ≤ 1 + ε)
      (e' : ε ≤ 1 / 2 ^ 30) := second_le (sm.square (N := N) hm) ((pow_le_pow_left₀ (mul_nonneg
        (zero_le_one.trans (one_le_drift h0 h1 hw N hm)) (by norm_num)) (mul_le_mul_of_nonneg_right hc (by norm_num)) 2).trans e) e'
  have pos {m : ℕ} (hm : 1 ≤ m) := zero_le_one.trans (one_le_second (n := 65536) (sm.square (N := N) hm) (by norm_num))
  have rest := prod_le_pow (s := Ico (1 + 1) N) (k := 126) (fun m hm => pos (by have := (mem_Ico.1 hm).1; omega))
    (fun m hm => sq (ε := 2.07 / 2 ^ 59) (by have := (mem_Ico.1 hm).1; omega) (late (mem_Ico.1 hm).1) (by norm_num) (by norm_num))
    (one_le_exp (by norm_num)) (by rw [Nat.card_Ico]; omega)
  rw [prod_eq_prod_Ico_succ_bot (by omega)]
  refine (mul_le_mul s0 (mul_le_mul (sq (ε := 2.735 / 2 ^ 52) le_rfl first (by norm_num) (by norm_num)) rest
    (prod_nonneg fun m hm => pos (by have := (mem_Ico.1 hm).1; omega)) (exp_pos _).le)
    (mul_nonneg (pos le_rfl) (prod_nonneg fun m hm => pos (by have := (mem_Ico.1 hm).1; omega))) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_add]
  exact exp_le_exp.2 (by norm_num)

end Graupel.Adaptive
