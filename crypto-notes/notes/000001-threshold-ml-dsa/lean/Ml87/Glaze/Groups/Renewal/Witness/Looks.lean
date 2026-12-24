import Ml87.Glaze.Groups.Renewal.Proof.Chain
import Ml87.Glaze.Groups.Renewal.Witness.Shifts
/-! # Witnesses and controls for the split of a look -/
noncomputable section
namespace Glaze.Game.Joined.Renewal.Witness
open MeasureTheory ProbabilityTheory Finset Classical

/-- Under fixed prices within the budget, each generation is borne: the precision falls by each price. -/
theorem spends {κ : Type} [Fintype κ] (ρ : κ → ℝ) (p : ℕ → κ → ℝ) (n : ℕ) (pos : ∀ e k, 0 < p e k) (sum : ∀ k, ∑ e ∈ range (n + 1), p e k ≤ 1 / ρ k ^ 2) :
    (fresh ρ (p 0) (fun e _ => p (e + 1)) n).map (·.2.2) = .dirac fun k => 1 / ρ k ^ 2 - ∑ e ∈ range (n + 1), p e k := by
  induction n with
  | zero => rw [fresh, Measure.map_map (by fun_prop) (by fun_prop)]; simp [Function.comp_def]
  | succ n ih =>
    have := fresh_prob ρ (p 0) (price := fun e _ => p (e + 1)) (fun _ => measurable_const) n
    have ih := ih fun k => le_trans (by rw [sum_range_succ _ (n + 1)]; linarith [pos (n + 1) k]) (sum k)
    have m : Measurable fun P : κ → ℝ => if Bears P (p (n + 1)) then P - p (n + 1) else P := Measurable.ite
      ((by fun_prop : Measurable fun P : κ → ℝ => ((0, 0, P) : Seen κ)) (bears_set (price := fun e _ => p (e + 1)) (fun _ => measurable_const) n)) (by fun_prop) measurable_id
    rw [fresh_succ, Measure.map_map (by fun_prop) (measurable_stepF (fun _ => measurable_const) n),
      show (fun x : Seen κ => x.2.2) ∘ stepF (fun e _ => p (e + 1)) n = ((fun P : κ → ℝ => if Bears P (p (n + 1)) then P - p (n + 1) else P) ∘ (·.2.2)) ∘ Prod.fst from
        funext fun y => apply_ite (fun x : Seen κ => x.2.2) ..,
      ← Measure.map_map (m.comp (by fun_prop)) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul, ← Measure.map_map m (by fun_prop), ih, Measure.map_dirac' m,
      if_pos (show Bears _ _ from fun k => ⟨pos _ k, by have := sum k; rw [sum_range_succ _ (n + 1)] at this; linarith⟩)]
    exact congrArg _ (funext fun k => by rw [sum_range_succ _ (n + 1), Pi.sub_apply]; ring)

/-- The 3,840 coefficients, each with the width of its part. -/
def width (k : Fin 1792 ⊕ Fin 2048) : ℚ := k.elim (fun _ => 0.7) fun _ => 0.45
/-- **Witness.** At 17 of 25 on groups of five, the budget bears `w` generations at 16 reads for `w = 2`, and at `w = 1` four at 12 or seven at 8. The premises of `Chain` hold, and each generation takes its look. One
more generation is not borne. -/
theorem borne : ∀ x ∈ [((2 : ℚ), 16, (1 : ℕ)), (1, 12, 3), (1, 8, 6)], let p k : ℝ := priceAt (wider (fives 25) x.1) x.2.1 (width k)
    (∀ k, (0 : ℝ) < width k ∧ 0 < p k ∧ p k ≤ 1 / (width k : ℝ) ^ 2) ∧ (fresh (width ·) p (fun _ _ => p) x.2.2).map (·.2.2) = .dirac (fun k => 1 / (width k : ℝ) ^ 2 - (x.2.2 + 1) * p k) ∧
      ¬Bears (fun k => 1 / (width k : ℝ) ^ 2 - (x.2.2 + 1) * p k) p := fun x h => by
  intro p
  have all := (by unfold priceAt narrow; decide +kernel : ∀ x ∈ [((2 : ℚ), 16, (1 : ℕ)), (1, 12, 3), (1, 8, 6)], ∀ v ∈ [(0.7 : ℚ), 0.45],
    let q := priceAt (wider (fives 25) x.1) x.2.1 v; 0 < v ∧ 0 < q ∧ q ≤ 1 / v ^ 2 ∧ (x.2.2 + 1) * q ≤ 1 / v ^ 2 ∧ 1 / v ^ 2 - (x.2.2 + 1) * q < q) x h
  have each (k) := all (width k) (by cases k <;> simp [width])
  refine ⟨fun k => ⟨by exact_mod_cast (each k).1, by simp only [p]; exact_mod_cast (each k).2.1, by simp only [p]; exact_mod_cast (each k).2.2.1⟩, ?_, fun b => ?_⟩
  · simpa using spends (width ·) (fun _ => p) x.2.2 (fun _ k => by simp only [p]; exact_mod_cast (each k).2.1) fun k => by
      simp only [p, sum_const, card_range, nsmul_eq_mul]; exact_mod_cast (each k).2.2.2.1
  · exact (b (.inl 0)).2.not_gt (by simp only [p]; exact_mod_cast (each (.inl 0)).2.2.2.2)

/-- **Witness.** For a fixed list of priced generations, (B′) makes each one borne. -/
theorem joined (n : ℕ) (ρ : ℕ → Row) (w : ℕ → ℚ) (r : ℕ → ℕ) (h : ∀ e, (ρ e).width = (0.7, 0.45) ∧ Priced (ρ e) (w e) (r e)) (sum : ∑ e ∈ range (n + 1), share (ρ e) (r e) / w e ≤ 1) :
    let p e k : ℝ := priceAt (wider (ρ e) (w e)) (r e) (width k)
    (fresh (width ·) (p 0) (fun e _ => p (e + 1)) n).map (·.2.2) = .dirac fun k => 1 / (width k : ℝ) ^ 2 - ∑ e ∈ range (n + 1), p e k := by
  intro p
  have mem (k) : width k ∈ [((0.7, 0.45) : ℚ × ℚ).1, ((0.7, 0.45) : ℚ × ℚ).2] := by cases k <;> simp [width]
  refine spends _ p n (fun e k => ?_) fun k => ?_
  · have := (widens _ _ _ (h e).2 (width k) ((h e).1 ▸ mem k)).1
    simp only [p]; exact_mod_cast this
  · have := budget (n + 1) ρ w r _ (fun e _ => h e) sum _ (mem k)
    simp only [p]; exact_mod_cast this

theorem normal_inj {a b u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (e : (normal u).prod (normal a) = (normal v).prod (normal b)) : u = v := by
  have := congrArg (Measure.map Prod.fst) e
  simp only [Measure.map_fst_prod, measure_univ, one_smul, gaussianReal_ext_iff, true_and] at this
  exact (Real.toNNReal_eq_toNNReal_iff hu hv).1 this
/-- **Control.** Past the budget the noise of the look that is handed out keeps the precision `Π`, which is under the price. The variance of the draw would be negative, and it is read as 0. -/
theorem overBudget (p P : ℝ) (hP : 0 < P) (h : P < p) :
    ((normal (1 / P)).prod (normal (1 / p - 1 / P))).map (fun (ν, a) => ν - a) = normal (1 / P) ∧ normal (1 / P) ≠ normal (1 / p) := by
  have lt := one_div_lt_one_div_of_lt hP h
  refine ⟨?_, fun e => lt.ne' ((Real.toNNReal_eq_toNNReal_iff (by positivity) (one_div_pos.2 (hP.trans h)).le).1 (gaussianReal_ext_iff.1 e).2)⟩
  rw [normal, normal, Real.toNNReal_of_nonpos (sub_nonpos.2 lt.le), gaussianReal_zero_var, Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]
/-- **Control.** If the look is kept as it was, the two noises are not independent. -/
theorem keptAsIs (p P : ℝ) (hp : 0 < p) (h : p < P) :
    ((normal (1 / P)).prod (normal (1 / p - 1 / P))).map (fun (ν, a) => (ν - a, ν)) ≠ (normal (1 / p)).prod (normal (1 / P)) := fun e => by
  have hP := hp.trans h
  have d := sub_nonneg.2 (one_div_le_one_div_of_le hp h.le)
  have := congrArg (Measure.map (mix 1 (-1) 0 0)) e
  rw [Measure.map_map (mix ..).measurable (by fun_prop), show mix 1 (-1) 0 0 ∘ (fun (ν, a) => (ν - a, ν) : ℝ × ℝ → ℝ × ℝ) = mix 0 (-1) 0 0 from funext fun y => by simp [mix_apply]; ring,
    map_mix (by positivity) d rfl rfl (by ring), map_mix (by positivity) (by positivity) rfl rfl (by ring)] at this
  have := normal_inj (by positivity) (by positivity) this
  have : 0 < 1 / P := by positivity
  linarith

end Glaze.Game.Joined.Renewal.Witness
