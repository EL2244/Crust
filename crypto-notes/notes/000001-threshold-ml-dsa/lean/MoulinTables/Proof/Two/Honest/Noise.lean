import MoulinTables.Proof.Honest.Often
import MoulinTables.Statement.Two.Rate

/-! # In two rounds, the response is short and the gap is small, nearly always -/
noncomputable section
namespace MoulinTables.Two.Rate
open Common Common.KeyOnly Common.Gauss Function Classical Real
open Finset hiding image
open MoulinCores (Chal bits slight restAtZero)
open MoulinCores.Rate (exp_le_inv)
open MoulinTables.Rate (Sub joint mean_joint ind_exists_le signed_sub challenge_sub vals_sum both_sub mean_first mean_second Brief Close slight_le q_mul)
open scoped ENNReal

theorem variances (r : Row) : 0 < r.v₂ ∧ 0 < r.v₁ := by cases r <;> norm_num [Row.v₁, Row.v₂]
theorem wide_sub (r : Row) : Sub (Row.signed r.wideMasses) (fun x => x) r.v₁ 1 := by
  have := signed_sub (s := √r.v₁) (sqrt_pos.2 (variances r).2).ne' (totals r).1 fun m z => by simp [Row.wideMasses, restAtZero, z]
  rwa [sq_sqrt (variances r).2.le] at this
theorem narrow_sub (r : Row) : Sub (Row.signed r.narrowMasses) (fun x => x) r.v₂ 1 := by
  have := signed_sub (s := √r.v₂) (sqrt_pos.2 (variances r).1).ne' (totals r).2.1 fun m z => by
    cases r <;> simp only [Row.narrowMasses, restAtZero, z, if_false, Row.leading] <;> first | exact Nat.sub_le .. | exact le_rfl
  rwa [sq_sqrt (variances r).1.le] at this

variable {p : Profile} (C : Finset p.Party) (s : Split p)
/-- The noises of the honest parties, and the sum of all noises. -/
def honest (x : Pair) : PMF (p.Party → Pair) := each p.N fun j => if j ∈ C then pure 0 else s.noise 0 x j
def whole (x : Pair) : PMF Pair := (followers C s).bind fun h => (honest C s x).map fun y => ∑ j, y j + h
theorem mean_whole (x : Pair) (φ : Pair → ℝ≥0∞) : mean (whole C s x) φ =
    mean (each p.N fun j => if j ∈ C then s.noise 0 0 j else pure 0) fun h => mean (honest C s x) fun y => φ (∑ j, y j + ∑ j, h j) := by
  simp only [whole, followers, mean_bind, mean_map, mean_map']
theorem dev_ge (ok : p.Ok) : 3 ≤ p.dev.1 ∧ 3 ≤ p.dev.2 := by
  have n (S : Finset p.Party) : (#S : ℝ) ≤ 256 := by exact_mod_cast (card_le_univ S).trans ((Fintype.card_fin _).trans_le ok.sizes.1)
  have a := n (p.wide 0 0); have b := n (p.narrow 0 0)
  rw [(ok.panels 0).1 0] at a; rw [(ok.panels 0).2 0] at b
  have a' : ((p.T₁ - p.f : ℕ) : ℝ) ≤ 256 := (Nat.cast_le.2 (Nat.sub_le ..)).trans a
  have b' : ((p.T₂ - p.f : ℕ) : ℝ) ≤ 256 := (Nat.cast_le.2 (Nat.sub_le ..)).trans b
  obtain ⟨h1, h2, h3, h4⟩ := ok.widths
  have s1 : 0 ≤ p.row.smooth₁ := by unfold Row.smooth₁; split <;> positivity
  have s2 : 0 ≤ p.row.smooth₂ := by unfold Row.smooth₂; split <;> positivity
  exact ⟨by by_contra c; nlinarith [mul_le_mul_of_nonneg_right a' (sq_nonneg p.dev.1)], by by_contra c; nlinarith [mul_le_mul_of_nonneg_right b' (sq_nonneg p.dev.2)]⟩

variable {C s} (ok : p.Ok) (sums : s.Sums C 0) (sh : s.Shared C)
include ok sums sh
theorem whole_wide (x : Pair) (i) : ∃ M : ℤ,
    Sub (whole C s x) (fun Y => Y.1 i - q * M - p.row.step₁ * x.1 i) (p.T₁ * p.dev.1 ^ 2) slight := by
  let a (j : p.Party) : Ring p.row := s.unit₁ j i * p.row.k₁ * x.1 i + s.base₁ j i
  have unit : ∑ j ∈ p.wide 0 i, s.unit₁ j i = 1 := by
    rw [← sum_inter_add_sum_sdiff _ C, sums.1, sum_eq_zero fun j hj => by rw [(sh.1 j (mem_inter.1 hj).2).1]; rfl, zero_add]
  obtain ⟨M, hM⟩ := vals_sum (p.wide 0 i) a (p.row.k₁ * x.1 i) (by
    simp only [a, sum_add_distrib, ← sum_mul, unit, sh.2.1]; push_cast; ring)
  refine ⟨M, fun θ => ?_⟩
  have := both_sub (dev_ge ok).1 ok.sizes.1 (p.wide 0 i) C (fun j => q * (a j).val / 2 ^ p.row.n) (fun j => if j ∈ C then s.noise 0 0 j else pure 0)
    (fun j => if j ∈ C then pure 0 else s.noise 0 x j) (·.1 i) (fun j φ => ?_) (fun j φ => ?_) θ
  · rw [hM, (ok.panels 0).1] at this
    rw [mean_whole]
    refine le_trans (le_of_eq (mean_congr _ fun _ _ => mean_congr _ fun _ _ => ?_)) this
    simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, Row.step₁]
    congr 3; push_cast; ring
  · by_cases c : j ∈ C
    · simp only [c, if_true, Split.noise, mean_first, mem_inter, and_true, a, (sh.1 j c).1, sh.2.2.2.1, Pi.zero_apply, zero_mul, add_zero]
    · simp [c]
  · by_cases c : j ∈ C
    · simp [c]
    · simp only [c, if_false, Split.noise, mean_first, mem_sdiff, not_false_eq_true, and_true, a, sh.2.2.2.1, Pi.zero_apply, add_zero]
theorem whole_narrow (x : Pair) (i) : ∃ M : ℤ,
    Sub (whole C s x) (fun Y => Y.2 i - q * M - p.row.step₂ * x.2 i) (p.T₂ * p.dev.2 ^ 2) slight := by
  let a (j : p.Party) : ZMod (2 ^ (p.row.n - 1)) := s.unit₂ j i * p.row.k₂ * x.2 i + s.base₂ j i
  have unit : ∑ j ∈ p.narrow 0 i, s.unit₂ j i = 1 := by
    rw [← sum_inter_add_sum_sdiff _ C, sums.2, sum_eq_zero fun j hj => by rw [(sh.1 j (mem_inter.1 hj).2).2]; rfl, zero_add]
  obtain ⟨M, hM⟩ := vals_sum (p.narrow 0 i) a (p.row.k₂ * x.2 i) (by
    simp only [a, sum_add_distrib, ← sum_mul, unit, sh.2.2.1]; push_cast; ring)
  refine ⟨M, fun θ => ?_⟩
  have := both_sub (dev_ge ok).2 ok.sizes.1 (p.narrow 0 i) C (fun j => q * (a j).val / 2 ^ (p.row.n - 1)) (fun j => if j ∈ C then s.noise 0 0 j else pure 0)
    (fun j => if j ∈ C then pure 0 else s.noise 0 x j) (·.2 i) (fun j φ => ?_) (fun j φ => ?_) θ
  · rw [hM, (ok.panels 0).2] at this
    rw [mean_whole]
    refine le_trans (le_of_eq (mean_congr _ fun _ _ => mean_congr _ fun _ _ => ?_)) this
    simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, Row.step₂]
    congr 3; push_cast; ring
  · by_cases c : j ∈ C
    · simp only [c, if_true, Split.noise, mean_second, mem_inter, and_true, a, (sh.1 j c).2, sh.2.2.2.2, Pi.zero_apply, zero_mul, add_zero]
    · simp [c]
  · by_cases c : j ∈ C
    · simp [c]
    · simp only [c, if_false, Split.noise, mean_second, mem_sdiff, not_false_eq_true, and_true, a, sh.2.2.2.2, Pi.zero_apply, add_zero]

/-- The nonce with the sum of all noises. -/
abbrev drawn (C : Finset p.Party) (s : Split p) : PMF (Pair × Pair) := joint p.row.table (whole C s)
theorem brief_under {w θ δ : ℝ} (cap : p.row.step₁ ^ 2 * p.row.v₁ + p.T₁ * p.dev.1 ^ 2 ≤ w ^ 2) (hθ : 0 ≤ θ)
    (e : 1.001 * (2 * exp (θ ^ 2 * w ^ 2 / 2 - θ * 523380)) ≤ δ / 1280) : mean (drawn C s) (fun z => ind ¬ Brief z.2) ≤ .ofReal δ := by
  choose M hM using whole_wide ok sums sh
  let X (i) (z : Pair × Pair) : ℝ := p.row.step₁ * z.1.1 i + (z.2.1 i - q * M z.1 i - p.row.step₁ * z.1.1 i)
  have one (i) : mean (drawn C s) (fun z => ind ((523380 : ℝ) ≤ |X i z|)) ≤ .ofReal (δ / 1280) := by
    have t : Sub p.row.table (fun x => x.1 i) p.row.v₁ 1 := fun θ => (mean_first _ _ i fun x => .ofReal (exp (θ * x))).trans_le (wide_sub _ θ)
    refine ((((t.scale _).joint fun x => (hM x i).mono le_rfl slight_le).mono cap le_rfl).tail 523380 hθ).trans ?_
    rw [one_mul, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal e
  refine (mean_mono _ fun z _ => (ind_mono fun h => ?_).trans (ind_exists_le fun i => (523380 : ℝ) ≤ |X i z|)).trans ?_
  · obtain ⟨i, hi⟩ := not_forall.1 h
    refine ⟨i, not_lt.1 fun a => hi ⟨z.2.1 i - q * M z.1 i, ?_, by rw [Int.cast_sub, q_mul, sub_zero]⟩⟩
    have e : X i z = (z.2.1 i - q * M z.1 i : ℤ) := by simp only [X]; push_cast; ring
    rw [e] at a
    exact_mod_cast a
  · rw [mean_sum]
    refine (sum_le_card_nsmul _ _ _ fun i _ => one i).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact congrArg _ (by push_cast; ring)
theorem brief_often {r : ℕ} (pr : p.Priced r) : mean (drawn C s) (fun z => ind ¬ Brief z.2) ≤ .ofReal 0.022 := by
  have e := exp_le_inv 11 (f := 0.667) (c := 116600) (x := (44585 / 10 ^ 9) ^ 2 * 108300 ^ 2 / 2 - 44585 / 10 ^ 9 * 523380)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact brief_under ok sums sh pr.1 (θ := 44585 / 10 ^ 9) (by norm_num) (by linarith)
theorem brief_wide {r : ℕ} (pr : p.Wide r) : mean (drawn C s) (fun z => ind ¬ Brief z.2) ≤ .ofReal 0.105 := by
  have e := exp_le_inv 10 (f := 0.108) (c := 24500) (x := (38629 / 10 ^ 9) ^ 2 * 116400 ^ 2 / 2 - 38629 / 10 ^ 9 * 523380)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact brief_under ok sums sh pr.1 (θ := 38629 / 10 ^ 9) (by norm_num) (by linarith)
theorem close_often (cap : p.row.step₂ ^ 2 * p.row.v₂ + p.T₂ * p.dev.2 ^ 2 ≤ 18760 ^ 2) {c : Chal} (hc : Fit c) :
    mean (unif (Vec 6 Fq)) (fun t => mean (drawn C s) fun z => ind ¬ Close t c z.2) ≤ .ofReal 0.00002 := by
  choose M hM using whole_narrow ok sums sh
  let X (i) (z : Vec 6 Fq × Pair × Pair) : ℝ := (scale c (low z.1) i : ℤ) +
    -1 * (p.row.step₂ * z.2.1.2 i + (z.2.2.2 i - q * M z.2.1 i - p.row.step₂ * z.2.1.2 i))
  have one (i) : mean (joint (unif (Vec 6 Fq)) fun _ => drawn C s) (fun z => ind ((225600 : ℝ) ≤ |X i z|)) ≤ .ofReal (0.00002 / 1536) := by
    have t : Sub p.row.table (fun x => x.2 i) p.row.v₂ 1 := fun θ => (mean_second _ _ i fun x => .ofReal (exp (θ * x))).trans_le (narrow_sub _ θ)
    refine (((challenge_sub hc i).joint fun _ => (((t.scale _).joint fun x => (hM x i).mono le_rfl slight_le).mono cap le_rfl).scale (-1)).tail 225600
      (θ := 19213 / 10 ^ 8) (by norm_num)).trans ?_
    have e := exp_le_inv 20 (f := 0) (c := 4 * 10 ^ 8) (x := (19213 / 10 ^ 8) ^ 2 * (49 * (4096 ^ 2 + 126) +
      (-1) ^ 2 * 18760 ^ 2) / 2 - 19213 / 10 ^ 8 * 225600)
      le_rfl (by norm_num) (by norm_num) (by norm_num)
    have e' : exp (49 / 1000) ≤ 2 := (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    rw [one_mul, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul (mul_le_mul_of_nonneg_right e' (by norm_num)) (mul_le_mul_of_nonneg_left e zero_le_two)
      (by positivity) (by norm_num)).trans (by norm_num))
  rw [← mean_joint _ (fun _ => drawn C s) fun z => ind ¬ Close z.1 c z.2.2]
  refine (mean_mono _ fun z _ => (ind_mono fun h => ?_).trans (ind_exists_le fun i => (225600 : ℝ) ≤ |X i z|)).trans ?_
  · obtain ⟨i, hi⟩ := not_forall.1 h
    refine ⟨i, not_lt.1 fun a => hi ⟨scale c (low z.1) i - z.2.2.2 i + q * M z.2.1 i, ?_, by rw [Int.cast_add _ (q * _), q_mul, add_zero]⟩⟩
    have e : X i z = (scale c (low z.1) i - z.2.2.2 i + q * M z.2.1 i : ℤ) := by simp only [X]; push_cast; ring
    rw [e] at a
    exact_mod_cast a
  · rw [mean_sum]
    refine (sum_le_card_nsmul _ _ _ fun i _ => one i).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    norm_num

end MoulinTables.Two.Rate
