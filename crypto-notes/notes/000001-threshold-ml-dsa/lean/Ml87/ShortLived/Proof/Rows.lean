import Ml87.ShortLived.Statement.Rows
import Ml87.ShortLived.Proof.Draw.Near
import Ml87.ShortLived.Proof.Mass
import Ml87.Common.Ladder.Proof.Wide
-- A copy of `ShortLived.Proof.Rows` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The rows meet the premises of the one-signer bound -/
noncomputable section
namespace ShortLived.Rows
open Common Common.Ladder ShortLived.Draw Classical Finset Real
open scoped ENNReal

/-- The posterior width from the squared norms of the weights, by a test on integers: `a = n/d`. -/
theorem post_ge {s y : List ℕ} {B n d : ℕ} (hs : 1 ≤ norm2 s) (hy : 1 ≤ norm2 y) (hd : 0 < d)
    (h : 25 * n ^ 2 * (4096 * norm2 y + B * (4096 * norm2 s)) + 100 * d ^ 2 * (4096 * norm2 s) ≤
      d ^ 2 * (4096 * norm2 s) * (4096 * norm2 y) + 2500 * n ^ 2) :
    (n : ℝ) / d ≤ Widths.post B (spread s) (spread y) := by
  unfold Widths.post Widths.cont
  rw [spread_sq, spread_sq]
  have hs' : (1 : ℝ) ≤ norm2 s := by exact_mod_cast hs
  have hy' : (1 : ℝ) ≤ norm2 y := by exact_mod_cast hy
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h' : (25 * n ^ 2 * (4096 * norm2 y + B * (4096 * norm2 s)) + 100 * d ^ 2 * (4096 * norm2 s) : ℝ) ≤
      d ^ 2 * (4096 * norm2 s) * (4096 * norm2 y) + 2500 * n ^ 2 := by exact_mod_cast h
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  generalize (norm2 s : ℝ) = a at *
  generalize (norm2 y : ℝ) = c at *
  have hc : 0 < 4096 / 25 * c - 4 := by linarith
  refine Real.le_sqrt_of_sq_le ?_
  have e : (1 / (4096 / 25 * a) + B / (4096 / 25 * c - 4))⁻¹ =
      (4096 / 25 * a) * (4096 / 25 * c - 4) / ((4096 / 25 * c - 4) + B * (4096 / 25 * a)) := by
    rw [div_add_div _ _ (by positivity) hc.ne', inv_div]; congr 1; ring
  rw [e, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- A coefficient whose weights give a deviation of 64 or more puts at most `1/8` on each residue. -/
theorem value_residue {l : List ℕ} (h : Good l 5) (h25 : 25 ≤ norm2 l) (c : Fq) :
    mean (value l) (fun x => ind ((x : Fq) = c)) ≤ 1 / 8 := by
  have D0 : 0 ≤ D := by unfold D; positivity
  have J0 : 0 ≤ J := by unfold J; positivity
  have near := value_cons D0 draw_near l.tail h.2.1
  rw [← h.1] at near
  have hσ : 64 ≤ spread l := by
    rw [spread_eq]
    have : (5 : ℝ) ≤ √(norm2 l) := Real.le_sqrt_of_sq_le (by exact_mod_cast h25)
    linarith
  have hF : D * (D * J) ^ l.tail.length ≤ 2 := by
    have h1 : (1 : ℝ) ≤ D * J := by unfold D J; norm_num
    calc _ ≤ D * (D * J) ^ 5 := by gcongr; exact h.2.2
      _ ≤ 2 := by unfold D J; norm_num
  calc _ ≤ .ofReal (D * (D * J) ^ l.tail.length) * (1 / 16) :=
        (mean_law_le near _).trans (mul_le_mul_right (Entropy.residue hσ c) _)
    _ ≤ .ofReal 2 * (1 / 16) := by gcongr
    _ = 1 / 8 := by
      rw [ENNReal.ofReal_ofNat, ← mul_div_assoc, mul_one, ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp)]
      norm_num

/-- The tests on weights and sizes under which a rounded signer meets the premises. -/
def Ok (s1 s2 y1 y2 : List ℕ) (b B : ℕ) : Prop :=
  Good s1 5 ∧ Good s2 4 ∧ Good y1 5 ∧ Good y2 4 ∧ 25 ≤ norm2 y1 ∧ 7 ≤ b ∧ 0 < B

theorem norm2_pos {l : List ℕ} {n : ℕ} (h : Good l n) : 1 ≤ norm2 l := by
  rw [h.1]; simp [norm2]

/-- A rounded signer on the specification's sampler meets the premises, at any cap and radius. -/
theorem fit_of {s1 s2 y1 y2 : List ℕ} {b B : ℕ} (h : Ok s1 s2 y1 y2 b B) (cap : ℕ) (R : ℤ)
    (p1 : 4 ≤ Widths.post B (spread s1) (spread y1)) (p2 : 4 ≤ Widths.post B (spread s2) (spread y2)) :
    (rounded (pair s1 s2) (pair y1 y2) B cap b R).Fit ⟨spread s1, spread s2, spread y1, spread y2⟩
      (1 / 2 ^ 77) (16 / 2 ^ 1000) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  have wide : ∀ {l : List ℕ} {n : ℕ}, Good l n → 2 < spread l := fun {l n} g => by
    rw [spread_eq]
    have : (1 : ℝ) ≤ √(norm2 l) := Real.le_sqrt_of_sq_le (by rw [one_pow]; exact_mod_cast norm2_pos g)
    linarith
  exact
    { share := pair_ratio a1 a2
      nonce := pair_ratio a3 a4
      widths := ⟨by positivity, by linarith [wide a1], by linarith [wide a2], wide a3, wide a4, a7⟩
      posterior := ⟨p1, p2⟩
      mass := Mass.rounded_mass (value y1) _ (value_residue a3 a5) a6 R
      mass_nonneg := by positivity }

theorem exp_edge : exp (-13.92) ≤ 0.903 / 10 ^ 6 := by
  have h1 : (2.7182818283 : ℝ) ^ 13 ≤ exp 13 := by
    rw [show (13 : ℝ) = (13 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _
  have h2 := Real.sum_le_exp_of_nonneg (x := 0.92) (by norm_num) 6
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h2
  have h3 : exp 13.92 = exp 13 * exp 0.92 := by rw [← exp_add]; norm_num
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num), h3]
  refine le_trans ?_ (mul_le_mul h1 h2 (by norm_num) (exp_pos _).le)
  norm_num

theorem slack_part2 {a : ℝ} (ha : 4.2 ≤ a) : slack a ≤ 1.82 / 10 ^ 6 := by
  refine (slack_le_mul (by linarith)).trans ?_
  have h : exp (-2 * π ^ 2 * a ^ 2 / 25) ≤ exp (-13.92) := by
    apply exp_le_exp.2
    have : (17.64 : ℝ) ≤ a ^ 2 := by nlinarith
    nlinarith [Gauss.pi_sq_gt]
  nlinarith [exp_edge]

theorem slack_part1 {a : ℝ} (ha : 6.5 ≤ a) : slack a ≤ 3 / 10 ^ 12 := by
  refine (slack_le_mul (by linarith)).trans ?_
  have h : exp (-2 * π ^ 2 * a ^ 2 / 25) ≤ exp (-13.92) * exp (-13.92) := by
    rw [← exp_add]
    apply exp_le_exp.2
    have : (42.25 : ℝ) ≤ a ^ 2 := by nlinarith
    nlinarith [Gauss.pi_sq_gt]
  nlinarith [exp_edge, exp_pos (-13.92), mul_le_mul exp_edge exp_edge (exp_pos _).le (by norm_num)]

/-- Both factors of the bound, for posteriors of 6.5 and 4.2 and at most `2^20` sessions. -/
theorem factors (S : Signer) (W : Widths) (hc : S.cap ≤ 2 ^ 20) (p1 : 6.5 ≤ Widths.post S.B W.s1 W.y1)
    (p2 : 4.2 ≤ Widths.post S.B W.s2 W.y2) : keyFactor S W (1 / 2 ^ 77) ≤ 1.004 ∧ endFactor S W (1 / 2 ^ 77) ≤ 1.004 := by
  have hc' : (S.cap : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hc
  have h0 : (0 : ℝ) ≤ S.cap := Nat.cast_nonneg _
  have s1 := slack_part1 p1
  have s2 := slack_part2 p2
  have hp : (1 + 1 / 2 ^ 77 : ℝ) ^ (S.cap + 1) ≤ exp ((S.cap + 1 : ℕ) * (1 / 2 ^ 77)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (1 / 2 ^ 77 : ℝ)]) _
  have he : endFactor S W (1 / 2 ^ 77) ≤ exp 0.0038 := by
    unfold endFactor keyFactor
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (exp_pos _).le)
      (exp_pos _).le) (exp_pos _).le).trans ?_
    simp only [← exp_add]
    apply exp_le_exp.2
    push_cast
    have : (2 * (S.cap + 1) * 3840 / 2 ^ 100 : ℝ) ≤ 1 / 10 ^ 9 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have : ((S.cap + 1) * (1 / 2 ^ 77) : ℝ) ≤ 1 / 10 ^ 9 := by linarith
    linarith
  have hk : keyFactor S W (1 / 2 ^ 77) ≤ endFactor S W (1 / 2 ^ 77) := by
    have : 0 ≤ keyFactor S W (1 / 2 ^ 77) := by unfold keyFactor; positivity
    exact le_mul_of_one_le_right this (one_le_exp (by positivity))
  have hx : exp 0.0038 ≤ 1.004 := (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  exact ⟨hk.trans (he.trans hx), he.trans hx⟩

instance (s1 s2 y1 y2 : List ℕ) (b B : ℕ) : Decidable (Ok s1 s2 y1 y2 b B) := by unfold Ok; infer_instance
/-- The tests on integers that each row passes. -/
theorem rows_ok : ∀ w ∈ rows, Ok w.s1 w.s2 w.y1 w.y2 w.b w.B ∧ w.cap ≤ 2 ^ 20 ∧
    25 * 13 ^ 2 * (4096 * norm2 w.y1 + w.B * (4096 * norm2 w.s1)) + 100 * 2 ^ 2 * (4096 * norm2 w.s1) ≤
      2 ^ 2 * (4096 * norm2 w.s1) * (4096 * norm2 w.y1) + 2500 * 13 ^ 2 ∧
    25 * 21 ^ 2 * (4096 * norm2 w.y2 + w.B * (4096 * norm2 w.s2)) + 100 * 5 ^ 2 * (4096 * norm2 w.s2) ≤
      5 ^ 2 * (4096 * norm2 w.s2) * (4096 * norm2 w.y2) + 2500 * 21 ^ 2 := by decide +kernel

theorem rowsFit : RowsFit := by
  intro w hw cap
  obtain ⟨ok, hc, t1, t2⟩ := rows_ok w hw
  have p1 := post_ge (norm2_pos ok.1) (norm2_pos ok.2.2.1) two_pos t1
  have p2 := post_ge (norm2_pos ok.2.1) (norm2_pos ok.2.2.2.1) (by norm_num) t2
  have q1 : 6.5 ≤ Widths.post w.B (spread w.s1) (spread w.y1) := le_trans (by norm_num) p1
  have q2 : 4.2 ≤ Widths.post w.B (spread w.s2) (spread w.y2) := le_trans (by norm_num) p2
  exact ⟨fit_of ok cap w.R (by linarith) (by linarith), q1, q2, fun h => factors _ _ (h.trans hc) q1 q2⟩
end ShortLived.Rows
