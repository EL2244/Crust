import Ogive.Proof.Attempt.PairsEnds
import Ogive.Proof.Attempt.PairsStep
/-! # Two pairs: the stake of one attempt -/
noncomputable section
namespace Ogive.Pairs
open Classical Common Real
open scoped ENNReal
open Rime (Challenge)
open Rime.Constants (ec EvenTable Good wide onCoset centre fF fR gb)
open RimeCapped (coin)
open Core (idealPart)
variable {X : Type} {slots : Bool} {Γ : Setting}

/-- The value at the first of three places. -/
def first [Zero X] (y : X) : Fin 3 → X := ![y, 0, 0]
theorem first_injective [Zero X] : Function.Injective (first : X → _) := fun _ _ h => congrFun h 0
theorem each_first [Zero X] (f : Fin 3 → PMF X) (h1 : f 1 = pure 0) (h2 : f 2 = pure 0) : each 3 f = (f 0).map first := by
  refine ext_mean fun g => ?_
  simp only [each, mean_bind', mean_pure', mean_map, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h1, h2]
  rfl
theorem nonces_eq (A : Mat) (k) : Core.nonces (cutLaws slots Γ) A k = (Γ.ρ.exactNonce A).map first :=
  (each_first _ (if_neg (by simp [model])) (if_neg (by simp [model]))).trans (congrArg _ (if_pos (by simp [model])))
theorem values_eq (k) : Core.Sim.values (ρ := Γ.ρ) ((model slots Γ).hidden k) = (unif Γ.ρ.Value).map first :=
  (each_first _ (if_neg (by simp [model])) (if_neg (by simp [model]))).trans (congrArg _ (if_pos (by simp [model])))
theorem valuesOf_first (A : Mat) (k) (y : Pair) :
    Core.valuesOf (M := model slots Γ) A k (first y) = first (Γ.ρ.value (image A y)) := by
  funext i; fin_cases i <;> simp [Core.valuesOf, model, first]
theorem sum_first (y : Pair) : ∑ i, first y i = y := by simp [first, Fin.sum_univ_three]
/-- The response of a nonce. -/
def respond (s : Pair) (c : Challenge) (o : Option Pair) : Option (Vec 5 ℤ) := o.map fun y => y.1 + scale c s.1

theorem real_eq (sp : Splits) (V0 : 0 < Γ.ρ.V) (G : Γ.ρ.Gridded) (A r s k x c) : Core.realPart (cutLaws slots Γ) A r s k x c =
    behind first (Γ.ρ.valueLaw A) fun v => (released (onCoset A (wide 1 Γ.ρ.V 0) (Γ.ρ.point v)) (flag Γ.ρ s c)).map (respond s c) := by
  refine ext_mean fun g => ?_
  have := congrArg (mean · fun z : Γ.ρ.Value × Pair => mean (flag Γ.ρ s c z.2) fun b =>
    g (first z.1, respond s c (if b then some z.2 else none))) (sp Γ.ρ A V0 G)
  simp only [mean_map', mean_bind] at this
  simp only [Core.realPart, nonces_eq, behind, released, mean_bind', mean_pure', mean_bind, mean_map, valuesOf_first, sum_first, ← this]
  refine mean_congr _ fun y _ => mean_congr _ fun b _ => ?_
  cases b <;> rfl
theorem ideal_eq (V0 : 0 < Γ.ρ.V) (A r s k x c) : idealPart (M := model slots Γ) A r (image A s) k x c =
    behind first (unif Γ.ρ.Value) fun v =>
      (offered (coin (1 / M Γ.ρ)) (onCoset A (wide 1 Γ.ρ.V (centre 1 c (Rime.scaled s))) (Γ.ρ.point v))).map (respond s c) := by
  refine ext_mean fun g => ?_
  simp only [idealPart, values_eq, behind, offered, mean_bind', mean_pure', mean_bind, mean_map, Rime.Constants.moved A _ c s _ V0]
  refine mean_congr _ fun v _ => mean_congr _ fun b _ => ?_
  have e : scale c (image A s) + ∑ i ∈ (model slots Γ).hidden k, Γ.ρ.point (first v i) = Γ.ρ.point v + scale c (image A s) := by
    simp [model, first, add_comm]
  rw [e]
  refine mean_congr _ fun z _ => ?_
  cases b <;> simp [respond]

theorem value_ratio (gd : GridDraws) {ρ : Row} (V : 1183 ^ 2 < ρ.V) (G : ρ.Gridded) {A : Mat} (hA : Good A) :
    RatioLe (.ofReal ec) (ρ.valueLaw A) (unif _) := by
  simpa only [sub_zero, Row.valueLaw, Row.exactNonce] using (gd ρ A V G hA 1 0 0 le_rfl).1.1

theorem stakes_of (fr : Core.Frames) (sp : Splits) (gd : GridDraws) (gr : Grids) : Stakes := by
  intro slots Γ K α row α2 A g r s k x off hA hg hs
  obtain ⟨charge, c0, step, avg⟩ := charges row α2 hs
  obtain ⟨f0, g0, r0⟩ := figures_nonneg (fine row) α2
  obtain ⟨M1, -⟩ := M_le row
  have V := (small _ row).1
  have V0 : 0 < Γ.ρ.V := lt_trans (by norm_num) V
  have G : Γ.ρ.Gridded := gr _ row
  have e1 := one_le_ec
  have α0 : 0 < α := by linarith
  have flat := value_ratio gd V G hA
  set f := fF (shape Γ.ρ) α
  set T := ENNReal.ofReal (ec ^ α / M Γ.ρ)
  set E := ENNReal.ofReal ec ^ α
  refine (fr Γ.ρ _ (cutLaws slots Γ) A g r s k x off α (.ofReal ec) (fun _ => 0)
    (fun c => E * (1 + .ofReal f + T * .ofReal (charge c))) (by linarith) ?_ fun c hc => ?_).mono
      (mean_le _ fun p _ => by cases p <;> exact le_rfl) ?_
  · rw [nonces_eq, values_eq]
    have := flat.map first
    rw [Row.valueLaw] at this
    convert this using 1
    refine ext_mean fun F => ?_
    simp only [mean_map', mean_map, valuesOf_first]
  · refine ⟨_, fun _ => le_rfl, fun v => ⟨(fst_le _ v).trans le_self_add, ?_⟩⟩
    rw [real_eq sp V0 G, ideal_eq V0, values_eq]
    refine moment_behind (by linarith) first_injective flat (fun v => (renyi_map (by linarith) ..).trans ?_) v
    obtain ⟨s1, s2, s3, s4⟩ := step A hA c (picked hc) (Γ.ρ.point v)
    have m0 : 0 < 1 / M Γ.ρ := by positivity
    have m1 : 1 / M Γ.ρ ≤ 1 := (div_le_one (by linarith)).2 M1
    refine renyi_released _ _ _ _ s2 (coin_eq m0.le m1 ▸ s1) s4 ?_
    refine (mul_le_mul_left (ENNReal.rpow_le_rpow s3 α0.le) _).trans_eq ?_
    have p : 0 < M Γ.ρ ^ α := by positivity
    rw [RimeCapped.coin_true m1, Rime.Constants.rpow_ofReal α0.le (by positivity) m0, div_rpow (by linarith) (by linarith),
      div_rpow zero_le_one (by linarith), one_rpow, rpow_sub (by linarith), rpow_one]
    exact congrArg ENNReal.ofReal (by field_simp)
  · have inner (w) : mean (Core.pickFrom (ρ := Γ.ρ) A g (Core.vector (M := model slots Γ) A s r) (model slots Γ).shift (.pairs slots) w)
        (fun p => (p.map (·.c)).elim 0 fun c => ENNReal.ofReal (charge c)) ≤ .ofReal (M Γ.ρ * gb (shape Γ.ρ) α) := by
      simp only [Core.pickFrom, mean_bind', mean_pure']
      refine mean_le _ fun u _ => ?_
      cases u with
      | none => simp
      | some u =>
        simp only [Option.bind_some]
        rw [mean_pick Γ.ρ slots g _ _ (·.elim 0 fun c => ENNReal.ofReal (charge c))]
        exact avg g hg ..
    calc _ ≤ mean (Core.pickLaw A g (Core.vector (M := model slots Γ) A s r) k x off) fun p =>
            E * (1 + .ofReal f + T * (p.map (·.c)).elim 0 fun c => ENNReal.ofReal (charge c)) := by
          refine mean_mono _ fun p _ => ?_
          cases p with
          | none => exact le_mul_of_one_le_right' (le_self_add.trans le_self_add)
          | some p => exact le_rfl
      _ ≤ E * (1 + .ofReal f + T * .ofReal (M Γ.ρ * gb (shape Γ.ρ) α)) := by
          rw [mean_mul, mean_add, mean_const, mean_mul, Core.pickLaw, mean_bind]
          exact mul_le_mul_right (add_le_add_right (mul_le_mul_right (mean_le _ fun v _ => inner _) _) _) _
      _ ≤ _ := by
          have p : 0 < ec ^ α := by positivity
          rw [show E = .ofReal (ec ^ α) from ENNReal.ofReal_rpow_of_pos (by linarith), ← ENNReal.ofReal_mul (by positivity),
            Rime.Constants.ofReal_one_add f0, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul p.le]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_trans ?_ (add_one_le_exp _)) p.le)
          have l := mul_nonneg α0.le (log_nonneg e1)
          have x1 := mul_le_mul_of_nonneg_left (one_le_exp r0) (mul_nonneg p.le g0)
          have e : ec ^ α / M Γ.ρ * (M Γ.ρ * gb (shape Γ.ρ) α) = ec ^ α * gb (shape Γ.ρ) α := by field_simp
          change _ ≤ ((1 : ℕ) : ℝ) * (ec ^ α * exp (fR (shape Γ.ρ) α (shape Γ.ρ).bmax) * gb (shape Γ.ρ) α + (f + α * log ec)) + 1
          rw [e, Nat.cast_one]; linarith
end Ogive.Pairs
