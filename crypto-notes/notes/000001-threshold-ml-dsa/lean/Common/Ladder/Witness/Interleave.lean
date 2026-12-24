import Common.Ladder.Proof.Interleave
/-! # A witness and a control for interleaved sessions

`Tight` meets the premise with two sessions and reaches the bound with equality. `SharedCoin` shows that the sessions'
coins must be independent: each session alone is simulated perfectly, and the bound fails. -/
noncomputable section
namespace Common.Ladder.Witness
open Classical Finset Function
open scoped ENNReal

/-- The first answer is drawn from `p`, and later answers are false. -/
def once (p : PMF Bool) (_ : Unit) (used : Bool) : PMF (Bool × Bool) := if used then pure (false, true) else (·, true) <$> p
/-- A coin that is drawn at the first call and shown at each call. -/
def coinHost (_ : Unit) : Option Bool → PMF (Bool × Option Bool)
  | some b => pure (b, some b)
  | none => (fun b => (b, some b)) <$> unif Bool
/-- Calls both sessions once. -/
def both : Prog (Σ _ : Fin 2, Unit) (fun _ => Bool) (Bool × Bool) :=
  .ask ⟨0, ()⟩ fun b => .ask ⟨1, ()⟩ fun b' => .ret (b, b')
/-- Real sessions answer true, and simulated ones toss a coin. At order 2 each has divergence at most 2, and the event
that both answer true has the probabilities 1 and 1/4, so `1^2 = (2 · 2) · (1/4)^1`. -/
def Tight : Prop := (∀ u, renyi 2 (transcript (once (pure true)) false u) (transcript (once (unif Bool)) false u) ≤ 2) ∧
  (lawWith (joint fun _ : Fin 2 => once (pure true)) both fun _ => false).toOuterMeasure {y | y.1 = (true, true)} = 1 ∧
  (lawWith (joint fun _ : Fin 2 => once (unif Bool)) both fun _ => false).toOuterMeasure {y | y.1 = (true, true)} = 1 / 4
/-- If both sessions show one coin, each alone has the transcripts of its simulation, so each divergence is at most 1.
The event of equal answers has the probabilities 1 and 1/2, and `1^2 ≤ (1 · 1) · (1/2)^1` is false. -/
def SharedCoin : Prop := (∀ u, renyi 2 (transcript coinHost none u) (transcript coinHost none u) ≤ 1) ∧
  (lawWith (fun x : Σ _ : Fin 2, Unit => coinHost x.2) both none).toOuterMeasure {y | y.1.1 = y.1.2} = 1 ∧
  (lawWith (joint fun _ : Fin 2 => coinHost) both fun _ => none).toOuterMeasure {y | y.1.1 = y.1.2} = 1 / 2

theorem renyi_two_le {β : Type} {p p' : PMF β} {k : ℝ≥0∞} (h : RatioLe k p p') : renyi 2 p p' ≤ k := by
  calc renyi 2 p p' ≤ ∑' x, k * p x := ENNReal.tsum_le_tsum fun x => by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two]
        refine ENNReal.div_le_of_le_mul ?_
        rw [sq, mul_right_comm]; exact mul_le_mul' (h x) le_rfl
    _ = k := by rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
theorem once_used {α : Type} (p p' : PMF Bool) (u : Prog Unit (fun _ => Bool) α) :
    lawWith (once p) u true = lawWith (once p') u true := by
  induction u with
  | ret a => rfl
  | draw q k ih => simp only [lawWith, ih]
  | ask x k ih => simp only [lawWith, once, if_true]; erw [PMF.pure_bind, PMF.pure_bind]; exact ih _
theorem once_ratio {α : Type} (u : Prog Unit (fun _ => Bool) α) :
    RatioLe 2 (lawWith (once (pure true)) u false) (lawWith (once (unif Bool)) u false) := by
  induction u with
  | ret a => exact fun y => le_mul_of_one_le_left' one_le_two
  | draw q k ih =>
    intro y
    simp only [lawWith, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun b => by rw [mul_left_comm]; gcongr; exact ih b y
  | ask x k ih =>
    intro y
    simp only [lawWith, once, Bool.false_eq_true, if_false, PMF.monad_map_eq_map, PMF.bind_map, Function.comp_def]
    erw [PMF.pure_bind]
    rw [once_used _ (unif Bool), PMF.bind_apply, tsum_bool, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
      Fintype.card_bool, mul_add, ← mul_assoc, ← mul_assoc, Nat.cast_ofNat, ENNReal.mul_inv_cancel (by simp) (by simp),
      one_mul, one_mul]
    exact le_add_self
theorem ratio_map {β γ : Type} {p p' : PMF β} {k : ℝ≥0∞} (h : RatioLe k p p') (f : β → γ) : RatioLe k (p.map f) (p'.map f) :=
  fun y => by
    simp only [PMF.map_apply, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun x => by split_ifs; exacts [h x, zero_le]
theorem tight : Tight := by
  refine ⟨fun u => renyi_two_le (ratio_map (once_ratio _) _), ?_, ?_⟩
  · simp [both, lawWith, joint, once, PMF.monad_map_eq_map, Function.comp_def, pure, PMF.pure_map,
      -PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_pure_apply]
  · simp [both, lawWith, joint, once, PMF.monad_map_eq_map, PMF.bind_map, Function.comp_def, PMF.map_comp,
      -PMF.toOuterMeasure_apply_fintype, -tsum_fintype, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply, tsum_bool]
    rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
theorem sharedCoin : SharedCoin := by
  refine ⟨fun u => renyi_two_le fun y => by simp, ?_, ?_⟩
  · simp [both, lawWith, coinHost, PMF.monad_map_eq_map, PMF.bind_map, Function.comp_def, pure, ENNReal.inv_two_add_inv_two,
      -PMF.toOuterMeasure_apply_fintype, -tsum_fintype, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply, tsum_bool]
  · simp [both, lawWith, joint, coinHost, PMF.monad_map_eq_map, PMF.bind_map, Function.comp_def, PMF.map_comp,
      -PMF.toOuterMeasure_apply_fintype, -tsum_fintype, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply, tsum_bool]
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
end Common.Ladder.Witness
