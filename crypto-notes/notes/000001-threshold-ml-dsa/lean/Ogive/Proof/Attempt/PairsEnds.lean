import Ogive.Proof.Attempt.PairsCharge
import RimeCapped.Proof.Basics
import AllLive.Proof.Facts.Table
import Common.Tools.Product
import Common.Tools.Renyi
/-! # Two pairs: the pick, the loop and the samplers -/
noncomputable section
namespace Ogive.Pairs
open Classical Common Real
open scoped ENNReal
open Rime (Challenge)
open Rime.Constants (ec EvenTable Picked p0)

/-- The first 48 bytes of eight uniform answers are uniform. -/
theorem mean_heads (F : (Fin 8 → Seed) → ℝ≥0∞) :
    mean (unif (Fin 8 → Out)) (fun o => F fun j i => o j (i.castLE (by norm_num))) = mean (unif (Fin 8 → Seed)) F := by
  have e : (unif Out).map (fun o (i : Fin 48) => o (i.castLE (by norm_num))) = unif Seed :=
    ext_mean fun G => (mean_map ..).trans (AllLive.Proof.Tab.mean_head G)
  rw [unif_pi (α := Seed), ← e, ← Subgaussian.pi_eq_each, Subgaussian.pi_map, mean_map, Subgaussian.pi_eq_each, ← unif_pi]
/-- The pick from eight new values has the law of Rime's pick. -/
theorem mean_pick (ρ : Row) (slots : Bool) (g : Core.Table) (t C) (f : Option Challenge → ℝ≥0∞) :
    mean (unif (Fin 8 → Out)) (fun o => f ((Core.pickAt (ρ := ρ) (.pairs slots) g t C o).map (·.c))) =
      mean (Rime.Constants.pickLaw g ρ.hid t C) f := by
  refine Eq.trans ?_ ((mean_heads _).trans (mean_map ..).symm)
  simp only [Core.pickAt, Option.map_map, Row.choose, Core.Table.at, Function.comp_def]
theorem picked {ρ : Row} {slots : Bool} {c : Challenge} (h : Core.Picked ρ (.pairs slots) c) : Picked c := by
  obtain ⟨t, C, o, j, hj, e⟩ := h
  simp only [Row.choose] at hj
  have := Rime.choose_admissible hj
  rw [← e] at this
  exact ⟨⟨_, e⟩, this⟩

theorem M_le {ρ : Row} {K : ℕ} (row : (ρ, K) ∈ rows) : 1 ≤ M ρ ∧ M ρ ≤ 1.65 := by
  obtain ⟨v, l, -⟩ := small _ row
  have v0 : (0 : ℝ) < ρ.V := by exact_mod_cast lt_trans (by norm_num) v
  have l' : (2 : ℝ) * ρ.lnMZ ≤ 64 * ρ.V := by exact_mod_cast l
  refine ⟨one_le_exp (by positivity), (exp_le_exp.2 (show _ ≤ 1 / 2 by rw [div_le_iff₀ (by positivity)]; linarith)).trans ?_⟩
  refine abs_le_of_sq_le_sq' (b := 1.65) ?_ (by norm_num) |>.2
  rw [← exp_nat_mul]; norm_num; linarith [exp_one_lt_d9]
theorem ends : Ends := by
  intro slots Γ K row
  obtain ⟨M1, M2⟩ := M_le row
  have e1 := one_le_ec; have e2 := Rime.Constants.ec_le
  refine ⟨0.59, by norm_num, by norm_num, ?_, fun A g r star k x off u hg => ?_⟩
  · have a : 1 - 0.59 / (8 * ec) ≤ 0.927 := by
      have : 0.073 ≤ 0.59 / (8 * ec) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have b : 0 ≤ 1 - 0.59 / (8 * ec) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
    generalize 1 - 0.59 / (8 * ec) = y at a b
    have c : y ^ 10 ≤ 1 / 2 := (pow_le_pow_left₀ b a 10).trans (by norm_num)
    calc y ^ (model slots Γ).trials = (y ^ 10) ^ 401 * y ^ 86 := by rw [← pow_mul, ← pow_add]; rfl
      _ ≤ (1 / 2) ^ 401 * 1 := mul_le_mul (pow_le_pow_left₀ (pow_nonneg b _) c _) (pow_le_one₀ b (by linarith)) (pow_nonneg b _) (by positivity)
      _ = _ := by rw [mul_one, one_div_pow]
  · refine le_mean _ fun v _ => ?_
    set C := Core.Sim.cellsAt (ρ := Γ.ρ) A ((model slots Γ).sum A k x off v) u
    set t := star + image A ((model slots Γ).rest r)
    have h := (Rime.Constants.picks g Γ.ρ.hid t C hg).2.1
    replace h := h.trans_eq ((Rime.Constants.chance_eq ..).trans (mean_pick Γ.ρ slots ..).symm)
    calc ENNReal.ofReal 0.59 ≤ .ofReal (1 / M Γ.ρ) * .ofReal p0 := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [p0, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      _ ≤ _ := mul_le_mul_right h _
      _ = _ := by
          rw [← mean_mul]
          refine mean_congr _ fun o _ => ?_
          change _ = (Core.pickAt (ρ := Γ.ρ) (.pairs slots) g t C o).elim 0 fun _ => ENNReal.ofReal (1 / M Γ.ρ)
          cases Core.pickAt (ρ := Γ.ρ) (.pairs slots) g t C o <;> simp

/-- On a short nonce the exponent of the test stays under 2^58. -/
theorem exponent_lt {ρ : Row} {K : ℕ} (row : (ρ, K) ∈ rows) {s y : Pair} (hs : ρ.Checked s) (o : Out) (h1 : size y.1 < 2 ^ 22) (h2 : size y.2 < 2 ^ 20) :
    2 * Rime.cross (sampleInBall o) (Rime.scaled s) y + Rime.energy (sampleInBall o) (Rime.scaled s) + ρ.lnMZ < 2 ^ 58 := by
  obtain ⟨-, -, nb, l⟩ := small _ row
  have p : (2 : ℤ) ^ ρ.nb ≤ 64 := (pow_le_pow_right₀ one_le_two nb).trans (by norm_num)
  have hr := of_decide_eq_true (Bool.and_eq_true_iff.1 hs).1
  generalize Rime.scaled s = N at *
  have w1 := abs_scale_challenge o N.1 64 fun i => abs_le.2 ⟨by linarith [(hr.1 i).1], by linarith [(hr.1 i).2]⟩
  have w2 := abs_scale_challenge o N.2 64 fun i => abs_le.2 ⟨by linarith [(hr.2 i).1], by linarith [(hr.2 i).2]⟩
  have b1 := size_le_iff_abs.1 h1.le; have b2 := size_le_iff_abs.1 h2.le
  have i1 := (le_abs_self _).trans (Rime.Lemmas.Sampler.Rime.Rows.abs_inner_le _ _ _ _ b1 w1)
  have i2 := (le_abs_self _).trans (Rime.Lemmas.Sampler.Rime.Rows.abs_inner_le _ _ _ _ b2 w2)
  have i3 := (le_abs_self _).trans (Rime.Lemmas.Sampler.Rime.Rows.abs_inner_le _ _ _ _ w1 w1)
  have i4 := (le_abs_self _).trans (Rime.Lemmas.Sampler.Rime.Rows.abs_inner_le _ _ _ _ w2 w2)
  have l' : (ρ.lnMZ : ℤ) < 2 ^ 40 := by exact_mod_cast l
  simp only [Rime.cross, Rime.energy, Rime.dot, sq]
  push_cast at i1 i2 i3 i4
  linarith
theorem nears : Nears := by
  intro slots Γ K δp δn row N
  refine ⟨⟨N.piece.1, rfl, N.piece.2⟩, fun _ => (Finset.card_singleton _).le, N.nonce, le_rfl, fun A r s k x c y hA ck hc hy => ⟨le_rfl, ?_⟩⟩
  obtain ⟨⟨o, rfl⟩, -⟩ := picked hc
  obtain ⟨⟨z, hz, some⟩, short⟩ := N.short A
  have ne : (Option.isSome <$> (Γ.D.nonce A <$> Γ.D.coins)) true ≠ 0 :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩, some⟩
  obtain ⟨z', -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ((RimeCapped.mem_sure ne).1 (hy 0 (Finset.mem_singleton_self _)))
  have lt := exponent_lt row ck.2 o (short _ _ e).1 (short _ _ e).2.1
  have : (cutLaws slots Γ).verdict A r s k x (sampleInBall o) y = (sampled slots Γ).verdict A r s k x (sampleInBall o) y := by
    simp only [cutLaws, flag, lt, decide_true, Bool.and_true]; rfl
  rw [this, renyi_self (by norm_num), mul_zero, exp_zero, ENNReal.ofReal_one]
end Ogive.Pairs
