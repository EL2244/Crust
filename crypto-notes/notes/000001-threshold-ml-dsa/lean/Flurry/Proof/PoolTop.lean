import Flurry.Proof.PoolRun
import Flurry.Proof.PoolClaims
import Common.Ladder.Main
import Common.Tools.StatDist
import Common.MLDSA
import Common.Dist
import Common.Tools.Mean
import Common.HintMlwe.Proof.Sample
import Common.Prog
import Common.Basic
import Common.Oracle
/-! # The pool: each turn costs one sample of MLWE, and the turns add up -/
noncomputable section
open Common
namespace Flurry.Pool
open Classical Finset Function
open scoped ENNReal
variable {I α : Type} (row : I → Row) (A : Mat) (fin : α → ℝ≥0∞) {a1 a2 : ℝ}

theorem real_le (h1 : 3 ≤ a1) (h2 : 3 ≤ a2) (hw : ∀ i, Splits a1 (row i).σ1 ∧ Splits a2 (row i).σ2) (ν : ℕ)
    (p : Beside (Call.Reply (I := I)) α) (T : Table) :
    value fin (world row ν A) p T .empty ≤ .ofReal (Real.exp (1 / 2 ^ 98)) *
      mean (image A <$> gauss₂ a1 a2) fun b => value fin (host row A a1 a2 ν b) p T .empty := by
  refine upto row A fin (fun a b => a ≤ .ofReal (Real.exp (1 / 2 ^ 98)) * b)
    (fun a => le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))))
    (fun β p f f' h => (mean_mono p fun b _ => h b).trans_eq (mean_mul ..)) a1 a2 le_rfl _ ?_ p T _ (Nat.zero_le _)
    fun _ => rfl
  intro i k T s hs hi
  let F (x r : Pair) := value fin (world row 0 A) (k (image A x)) T
    { s with turn := s.turn + 1, ahead := update s.ahead i (some r) }
  have up : ν < s.turn + 1 := by omega
  refine le_trans (le_of_eq ?_) ((pair (row i) h1 h2 (hw i) (Nat.le_add_left 1 (s.off i)) F).trans_eq ?_)
  · simp only [value_ask, world, if_neg (show ¬ s.turn < ν by omega), mean_map']
    refine mean_congr _ fun x _ => ?_
    rw [same row A fin (late_world row A (Nat.le_succ ν)) (late_world row A (Nat.zero_le _)) _ T up
      ⟨rfl, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩, ahead row A fin i _ T _ (by exact hi)]
    refine mean_congr _ fun y _ => same row A fin (late_world row A (Nat.zero_le _)) (late_world row A (Nat.zero_le _))
      _ T up ⟨rfl, fun j => ?_⟩
    by_cases e : j = i
    · subst e; exact .inr ⟨y, y + x, by simp, by simp, by simp only [update_self]; abel⟩
    · exact .inl ⟨rfl, update_of_ne e .., by simp only [update_of_ne e]⟩
  · simp only [value_ask, host, if_pos hs, mean_map', mean_bind', mean_pure', mean_comm (gauss₂ a1 a2), HintMlwe.image_add]
    refine congrArg _ (mean_congr _ fun r _ => mean_congr _ fun v1 _ => mean_congr _ fun v2 _ => mean_congr _ fun u _ => ?_)
    exact same row A fin (late_world row A (Nat.zero_le _)) (late_host row A a1 a2 ν _) _ T up
      ⟨rfl, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩
theorem ideal_eq (ν : ℕ) (p : Beside (Call.Reply (I := I)) α) (T : Table) :
    value fin (world row (ν + 1) A) p T .empty = mean (unif _) fun b => value fin (host row A a1 a2 ν b) p T .empty := by
  refine upto row A fin Eq (fun _ => rfl) (fun β p f f' h => mean_congr p fun b _ => h b) a1 a2 (Nat.le_succ ν) _ ?_ p T _
    (Nat.zero_le _) fun _ => rfl
  intro i k T s hs hi
  have up : ν < s.turn + 1 := by omega
  let F (b : Vec 6 Fq) (r : Pair) := value fin (world row 0 A) (k b) T
    { s with turn := s.turn + 1, ahead := update s.ahead i (some r) }
  trans mean ((row i).wide (s.off i + 1 + 1)) fun r => mean (unif _) fun b => F b r
  · simp only [value_ask, world, if_pos (show s.turn < ν + 1 by omega), mean_map']
    rw [mean_comm]
    refine mean_congr _ fun b _ => ?_
    rw [same row A fin (late_world row A le_rfl) (late_world row A (Nat.zero_le _)) _ T up
      ⟨rfl, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩, ahead row A fin i _ T _ (by exact hi)]
    simp only [update_self]
    refine mean_congr _ fun r _ => same row A fin (late_world row A (Nat.zero_le _)) (late_world row A (Nat.zero_le _))
      _ T up ⟨rfl, fun j => ?_⟩
    by_cases e : j = i
    · subst e; exact .inr ⟨r, r, by simp, by simp, rfl⟩
    · exact .inl ⟨update_of_ne e .., rfl, rfl⟩
  · simp only [value_ask, host, if_pos hs, mean_bind', mean_pure', mean_comm (unif (Vec 6 Fq))]
    refine mean_congr _ fun r _ => ?_
    refine ((mean_const _ _).symm.trans (mean_congr _ fun v1 _ => (mean_const _ _).symm.trans (mean_congr _ fun v2 _ => ?_)))
    rw [← mean_unif_equiv (Equiv.addRight (image A (v1, v2)))]
    exact mean_congr _ fun b _ => same row A fin (late_world row A (Nat.zero_le _)) (late_host row A a1 a2 ν _) _ T up
      ⟨rfl, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩
/-- The two runs of the reduction: on a Gaussian sample it is the world ν up to rounding, and on a uniform one the world ν + 1. -/
theorem halves (h1 : 3 ≤ a1) (h2 : 3 ≤ a2) (hw : ∀ i, Splits a1 (row i).σ1 ∧ Splits a2 (row i).σ2) (D : Player I) (ν : ℕ) :
    let S (l : Mat → PMF (Vec 6 Fq)) := Pr do let A ← sample (unif Mat); solver row a1 a2 D ν A (← sample (l A))
    chance row ν D ≤ Real.exp (1 / 2 ^ 98) * S (fun A => image A <$> gauss₂ a1 a2) ∧ chance row (ν + 1) D = S fun _ => unif _ := by
  let S (l : Mat → PMF (Vec 6 Fq)) := law (do let A ← sample (unif Mat); solver row a1 a2 D ν A (← sample (l A))) (fun _ => none) True
  have eS : ∀ l, S l = mean (unif Mat) fun A => mean (l A) fun b => value ind (host row A a1 a2 ν b) (D A) (fun _ => none) .empty :=
    fun l => by simp only [S, law_sample, solver_eq, law_beside_true, value]
  have eC : ∀ υ, chance row υ D = (mean (unif Mat) fun A => value ind (world row υ A) (D A) (fun _ => none) .empty).toReal :=
    fun υ => by simp only [chance, Pr, law_sample, law_beside_true, value]
  refine ⟨show _ ≤ _ * (S fun A => image A <$> gauss₂ a1 a2).toReal from ?_, show _ = (S fun _ => unif _).toReal from ?_⟩
  · rw [eC, ← ENNReal.toReal_ofReal (Real.exp_pos (1 / 2 ^ 98)).le, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) ?_
    rw [eS, ← mean_mul]
    exact mean_mono _ fun A _ => real_le row A ind h1 h2 hw ν _ _
  · rw [eC, eS]; exact congrArg _ (mean_congr _ fun A _ => ideal_eq row A ind ν _ _)
theorem defers : Defers := by
  intro I row a1 a2 h1 h2 hw D ν
  obtain ⟨r, i⟩ := halves row h1 h2 (fun i => ⟨.of_half h1 (hw i).1, .of_half h2 (hw i).2⟩) D ν
  refine r.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [i]
  exact sub_le_iff_le_add'.1 (le_abs_self _)
/-- One turn, down to the stock problem. -/
theorem defers_stock (hw : ∀ i, 128 ≤ (row i).σ1 ∧ 128 ≤ (row i).σ2) (D : Player I) (ν : ℕ) :
    chance row ν D ≤ Real.exp (1 / 2 ^ 97) * (chance row (ν + 1) D + |World.rom.mlwe65 (toMlwe row D ν)|) := by
  obtain ⟨r, i⟩ := halves row (a1 := 64) (a2 := 64) (by norm_num) (by norm_num)
    (fun i => ⟨.of_half (by norm_num) (by linarith [(hw i).1]), .of_half (by norm_num) (by linarith [(hw i).2])⟩) D ν
  have w := (Ladder.Main.wideGaussian .rom 64 64 0 (fun a => solver row 64 64 D ν a.2) (by norm_num) (by norm_num)).2.1
  have e1 : Ladder.onReal .rom (Ladder.gaussAt 64 64 0) (fun a => solver row 64 64 D ν a.2) =
      Pr (sample (unif Mat) >>= fun B => sample (image B <$> gauss₂ 64 64) >>= solver row 64 64 D ν B) :=
    (Ladder.rom_matrix fun B => sample (gauss₂ 64 64) >>= fun s => solver row 64 64 D ν B (image B s)).trans (by
      simp only [Pr, law_sample, mean_map'])
  have e2 : Ladder.onUniform .rom (fun a => solver row 64 64 D ν a.2) =
      Pr (sample (unif Mat) >>= fun B => sample (unif _) >>= solver row 64 64 D ν B) :=
    Ladder.rom_matrix fun B => sample (unif _) >>= solver row 64 64 D ν B
  rw [e1, e2.trans i.symm] at w
  have s := Ladder.slack_le 64 200 1 0.701 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c0 : 0 ≤ chance row (ν + 1) D := ENNReal.toReal_nonneg
  have m := le_abs_self (World.rom.mlwe65 (toMlwe row D ν))
  have m0 := abs_nonneg (World.rom.mlwe65 (toMlwe row D ν))
  calc _ ≤ _ := r
    _ ≤ Real.exp (1 / 2 ^ 98) * (Real.exp (1280 * Ladder.slack 64 + 1536 * Ladder.slack 64) *
        (chance row (ν + 1) D + |World.rom.mlwe65 (toMlwe row D ν)|)) :=
      mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_left (by unfold toMlwe at m ⊢; linarith) (Real.exp_pos _).le))
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by linarith)
      have : (2816 : ℝ) * (1 * (1 / 2 ^ 200)) ≤ 1 / 2 ^ 98 := by norm_num
      have : (1 : ℝ) / 2 ^ 98 + 1 / 2 ^ 98 = 1 / 2 ^ 97 := by norm_num
      linarith
/-- One turn, by statistical distance. -/
theorem defers_even {η : ℝ} (h0 : 0 ≤ η) (hE : Evens η a1 a2) (h1 : 3 ≤ a1) (h2 : 3 ≤ a2)
    (hw : ∀ i, Splits a1 (row i).σ1 ∧ Splits a2 (row i).σ2) (D : Player I) (ν : ℕ) :
    chance row ν D ≤ Real.exp (1 / 2 ^ 97) * (chance row (ν + 1) D + η) := by
  obtain ⟨r, i⟩ := halves row h1 h2 hw D ν
  have c0 : 0 ≤ chance row (ν + 1) D := ENNReal.toReal_nonneg
  refine r.trans (mul_le_mul (Real.exp_le_exp.2 (by norm_num)) ?_ ENNReal.toReal_nonneg (Real.exp_pos _).le)
  rw [i, ← ENNReal.toReal_ofReal h0]
  simp only [Pr, law_sample]
  have top (l : Mat → PMF (Vec 6 Fq)) : (mean (unif Mat) fun A => mean (l A) fun b =>
      law (solver row a1 a2 D ν A b) (fun _ => none) True) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => mean_le _ fun _ _ => PMF.coe_le_one _ _)
  rw [← ENNReal.toReal_add (top _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top _, ENNReal.ofReal_ne_top⟩) ?_
  refine le_trans (mean_mono _ fun A _ => mean_le_add_excess _ (unif _) fun _ => PMF.coe_le_one _ _) ?_
  rw [mean_add]
  exact add_le_add le_rfl ((mean_mono _ fun A _ => (ofReal_statDist ..).ge).trans hE)
theorem smoothed : Smoothed := by
  intro I row η s1 s2 h0 hE h1 h2 hw D V
  induction V with
  | zero => simp
  | succ V ih =>
    have d := defers_even row h0 hE h1 h2 hw D V
    have c : 1 ≤ Real.exp (1 / 2 ^ 97) := Real.one_le_exp (by positivity)
    refine ih.trans ?_
    rw [Nat.cast_succ, add_div, Real.exp_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := le_mul_of_one_le_left (show 0 ≤ V * η by positivity) c
    linarith
theorem deferral : Deferral := by
  intro I row hw D V
  induction V with
  | zero => simp
  | succ V ih =>
    have d := defers_stock row hw D V
    have c : 1 ≤ Real.exp (1 / 2 ^ 97) := Real.one_le_exp (by positivity)
    have s : 0 ≤ ∑ ν ∈ range V, |World.rom.mlwe65 (toMlwe row D ν)| := sum_nonneg fun _ _ => abs_nonneg _
    refine ih.trans ?_
    rw [Nat.cast_succ, add_div, Real.exp_add, mul_assoc, sum_range_succ]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := le_mul_of_one_le_left s c
    linarith
end Flurry.Pool
