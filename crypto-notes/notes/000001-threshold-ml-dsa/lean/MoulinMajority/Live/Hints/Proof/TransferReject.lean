import MoulinMajority.Live.Hints.Proof.TransferBase
import MoulinMajority.Live.Accept
import Moulin.Proof.OneBlock
/-! # An accepted attempt against a simulated one -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Classical MeasureTheory ProbabilityTheory
open Moulin (Fp)
open Moulin.Rejection Moulin.OneBlock
open scoped ENNReal

namespace Reject
/-- A uniform number in (0, 1]. -/
def coin : Measure ℝ := volume.restrict (Set.Ioc 0 1)
instance : IsProbabilityMeasure coin := ⟨by simp [coin]⟩
theorem coin_le {x : ℝ≥0∞} (h : x ≤ 1) : coin {ω | ENNReal.ofReal ω ≤ x} = x := by
  have t : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
  have l : x.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
  have e : {ω | ENNReal.ofReal ω ≤ x} ∩ Set.Ioc 0 1 = Set.Ioc 0 x.toReal := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, ENNReal.ofReal_le_iff_le_toReal t]
    exact ⟨fun a => ⟨a.2.1, a.1⟩, fun a => ⟨a.2, a.1, a.2.trans l⟩⟩
  rw [coin, Measure.restrict_apply' measurableSet_Ioc, e, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal t]
variable {A : Type} [Countable A]
/-- The environment that uses one attempt with a fixed action. -/
def single (a : A) (j : Fin 4) : Environment ℝ A 1 1 where
  coins := coin
  prob := inferInstance
  σ t _ := if t = 0 then some (0, j, a) else none
  measurable _ _ := MeasurableSet.const _
  once t h i j₀ a₀ e := by
    rcases t with _ | t
    · simp [used]
    · simp at e
/-- The attempt passed, and the coin lies under H. -/
def Won (H : RealPair → ℝ≥0∞) : Set (History ℝ 1 1) := {h | (h.2 0).1 ≠ 0 ∧ ENNReal.ofReal h.1 ≤ H (h.2 0).2}
variable {H : RealPair → ℝ≥0∞}
theorem measurable_won (hH : Measurable H) : MeasurableSet (Won H) :=
  ((by fun_prop : Measurable fun h : History ℝ 1 1 => (h.2 0).1) (MeasurableSet.of_discrete (s := {o | o ≠ 0}))).inter
    (measurableSet_le (by fun_prop) (hH.comp (by fun_prop)))
theorem one_step {T : Test A 1} (hT : Proper T) (hH : Measurable H) (h1 : ∀ u, H u ≤ 1) (a : A) (j : Fin 4) (b : Moulin.Block) :
    history (fun _ => T) (single a j) (fun _ => b) 1 (Won H) = .ofReal (T.p a 0 (b.nonce j)) * shown b j (T.ν a) H := by
  have := history_prob hT (single a j) (fun _ => b)
  have := hT.attempt a (b.nonce j)
  have k0 : stepK T (single a j) (fun _ => b) 0 = Kernel.const _ (T.attempt a (b.nonce j)) :=
    Kernel.ext fun h => by rw [stepK_apply]; simp [single, respond]
  have mG : Measurable fun o : Shown 1 => if o.1 = 0 then 0 else H o.2 :=
    Measurable.ite (measurable_fst (MeasurableSet.of_discrete (s := {0}))) measurable_const (hH.comp measurable_snd)
  rw [history_succ hT, k0, Measure.compProd_const, Measure.map_apply measurable_extend (measurable_won hH),
    Measure.prod_apply_symm (measurable_extend (measurable_won hH))]
  have inner (o : Shown 1) : history (fun _ => T) (single a j) (fun _ => b) 0 ((fun h => (h, o)) ⁻¹' (extend ⁻¹' Won H)) =
      if o.1 = 0 then 0 else H o.2 := by
    have m0 : Measurable fun ω : ℝ => ((ω, Fin.elim0) : History ℝ 1 0) := by fun_prop
    rw [history, Measure.map_apply m0 (measurable_prodMk_right (measurable_extend (measurable_won hH)))]
    change coin {ω | o.1 ≠ 0 ∧ ENNReal.ofReal ω ≤ H o.2} = _
    split_ifs with z
    · simp [z]
    · simp only [ne_eq, z, not_false_eq_true, true_and]; exact coin_le (h1 _)
  simp only [inner]
  rw [Test.attempt, lintegral_add_measure, Fin.sum_univ_one, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ mG,
    lintegral_map mG (by fun_prop)]
  simp [shown]
theorem chance_won {T : Test A 1} (hT : Proper T) (hH : Measurable H) (h1 : ∀ u, H u ≤ 1) (a : A) (j : Fin 4) :
    chance (fun _ => T) (single a j) 1 (Won H)ᶜ = 1 - mean (unif Moulin.Block) fun b => .ofReal (T.p a 0 (b.nonce j)) * shown b j (T.ν a) H := by
  have := fun b => history_prob hT (single a j) (fun _ => b) 1
  rw [chance_one, prob_compl_eq_one_sub (measurable_won hH), mix_apply, mean_unif]
  simp only [one_step hT hH h1]
theorem shown_le (h1 : ∀ u, H u ≤ 1) (b j ν) : shown b j ν H ≤ 1 :=
  (lintegral_mono fun _ => h1 _).trans_eq (by simp)
theorem arith {x y : ℝ≥0∞} (hx : x ≤ 1) (hy : y ≤ 1) {b e : ℝ} (b1 : 1 ≤ b) (b2 : b ≤ 1 + 1 / 2 ^ 58) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 199)
    (h : 1 - x ≤ ENNReal.ofReal b ^ (1 / ((512 : ℕ) : ℝ)) * (1 - y) ^ (511 / 512 : ℝ) + .ofReal e) :
    .ofReal (511 / 512) * y ≤ x + .ofReal (1 / 2 ^ 60) := by
  lift x to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top hx
  lift y to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top hy
  have x1 : (x : ℝ) ≤ 1 := by exact_mod_cast hx
  have y1 : (y : ℝ) ≤ 1 := by exact_mod_cast hy
  have x0 := x.coe_nonneg; have y0 := y.coe_nonneg
  have o (z : NNReal) : (1 : ℝ≥0∞) - z = .ofReal (1 - z) := by
    rw [ENNReal.ofReal_sub _ z.coe_nonneg, ENNReal.ofReal_one]; exact congrArg _ ENNReal.ofReal_coe_nnreal.symm
  have k : b ^ (1 / ((512 : ℕ) : ℝ)) ≤ 1 + 1 / 2 ^ 62 := by
    have := rpow_one_add_le_one_add_mul_self (s := b - 1) (by linarith) (p := 1 / ((512 : ℕ) : ℝ)) (by positivity) (by norm_num)
    rw [add_sub_cancel] at this
    refine this.trans ?_
    push_cast; linarith
  have l : (1 - (y : ℝ)) ^ (511 / 512 : ℝ) ≤ 1 - 511 / 512 * y := by
    have := rpow_one_add_le_one_add_mul_self (s := -(y : ℝ)) (by linarith) (p := 511 / 512) (by norm_num) (by norm_num)
    rw [← sub_eq_add_neg] at this
    linarith
  have p1 : 0 ≤ b ^ (1 / ((512 : ℕ) : ℝ)) := Real.rpow_nonneg (by linarith) _
  have p2 : 0 ≤ (1 - (y : ℝ)) ^ (511 / 512 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [o, o, ENNReal.ofReal_rpow_of_nonneg (by linarith) (by positivity), ENNReal.ofReal_rpow_of_nonneg (by linarith) (by norm_num),
    ← ENNReal.ofReal_mul p1, ← ENNReal.ofReal_add (mul_nonneg p1 p2) e0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have m := mul_le_mul k l p2 (by positivity)
  rw [← ENNReal.ofReal_coe_nnreal (p := x), ← ENNReal.ofReal_coe_nnreal (p := y), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add x.coe_nonneg (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 62 := by norm_num
  nlinarith
theorem at_action {T : Test A 1} {B : ℝ} (h0 : 0 < B) (hB : B ≤ 0.06273) (hT : T.Fair B) (hH : Measurable H) (h1 : ∀ u, H u ≤ 1)
    (a : A) (j : Fin 4) : .ofReal (511 / 512) * (.ofReal (T.p₀ a 0) * mean (unif Moulin.Block) fun b => shown b j 0 H) ≤
      mean (unif Moulin.Block) (fun b => .ofReal (T.p a 0 (b.nonce j)) * shown b j (T.ν a) H) + .ofReal (1 / 2 ^ 60) := by
  obtain ⟨⟨s1, s2⟩, ⟨g1, g2⟩, ⟨e1, e2⟩, -⟩ := Moulin.Proof.Nonce.numbers
  have h := Bridge.exact 1 le_rfl A ℝ 1 (fun _ => T) (fun _ => B) (fun _ => ⟨h0, hB, hT⟩) (single a j) 1 1 trivial
    (fun h => by simp [used, single]) _ (measurable_won hH).compl
  rw [chance_won (fair_proper hT) hH h1, chance_won (ideal_proper hT) hH h1] at h
  have one {T' : Test A 1} (p : Proper T') : (mean (unif Moulin.Block) fun b => .ofReal (T'.p a 0 (b.nonce j)) * shown b j (T'.ν a) H) ≤ 1 :=
    mean_le_one _ fun b => mul_le_one' (ENNReal.ofReal_le_one.2 (by simpa using p.2 a (b.nonce j))) (shown_le h1 ..)
  rw [← mean_mul]
  have c (x y : ℚ) (h : x ≤ y) : (x : ℝ) ≤ y := by exact_mod_cast h
  have s1 := c _ _ s1; have s2 := c _ _ s2; have g1 := c _ _ g1; have g2 := c _ _ g2; have e1 := c _ _ e1; have e2 := c _ _ e2
  push_cast at s1 s2 g1 g2 e1 e2
  simp only [min_self, pow_one, Nat.cast_one, one_mul] at h
  have b2 := (mul_le_mul s2 g2 (by linarith) (by positivity)).trans (show _ ≤ (1 + 1 / 2 ^ 58 : ℝ) by norm_num)
  have a1 := one (fair_proper hT)
  have a2 := one (ideal_proper hT)
  simp only [Test.ideal] at a2 h
  exact arith a1 a2 (one_le_mul_of_one_le_of_one_le s1 g1) b2 e1 e2 h
end Reject

theorem rejectStep : RejectStep := fun s hs c j H hH h1 => by
  have fair := Moulin.Verdict.Bridge.fair .small (List.mem_cons_self ..) s hs
  have each (v : Fp) := Reject.at_action (by norm_num [Moulin.Row.small]) (by norm_num [Moulin.Row.small]) fair hH h1 (v, c) j
  have all := mean_mono (unif Fp) fun v _ => each v
  rw [mean_add_const, mean_mul, mean_mul_const, mean_comm] at all
  refine le_trans ?_ (all.trans_eq ?_)
  · rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [Ladder.mean_unif_ofReal fun v => fair.p₀_nonneg (v, c) 0, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Moulin.acceptance_public.1
    rw [expect_eq_sum_div_card, card_univ, ZMod.card]
    change _ ≤ 511 / 512 * Moulin.Acceptance.publicMean .small
    linarith
  · refine congrArg (· + _) (mean_congr _ fun β _ => ?_)
    simp only [Moulin.Verdict.test, Passed]
    rw [mean_mul_const, Ladder.mean_unif_ofReal fun v => chance_nonneg v _, expect_eq_sum_div_card, card_univ, ZMod.card, ← masked_mean]
end MoulinMajority.Live.Hints
