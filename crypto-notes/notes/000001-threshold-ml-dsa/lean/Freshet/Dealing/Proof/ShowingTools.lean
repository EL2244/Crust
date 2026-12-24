import Common.Tools.OracleTable
/-! # Tools for the showing of leaves: values of programs, early draws and hidden salts

The chance that a program returns a true proposition from a given oracle table (`val`) is unchanged when a point is drawn
early. So an inequality between two such chances may assume that finitely many points are already drawn (`le_of_filled`).
A family of salts, some of which are known and the others uniform, is averaged by `across`. -/
noncomputable section
namespace Freshet.Dealing.Showing
open Common Classical Function
open scoped ENNReal

section Values
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- The chance of a true result, from the oracle table `T`. -/
def val (p : Prog Z V Prop) (T : Tab V) : ℝ≥0∞ := mean (lawWith (ro ν) p T) fun r => ind r.1
theorem val_le_one (p : Prog Z V Prop) (T : Tab V) : val ν p T ≤ 1 := mean_le_one _ fun _ => ind_le_one _
theorem val_pure (b : Prop) (T : Tab V) : val ν (pure b) T = ind b := mean_pure _ _
theorem val_seq (p : Prog Z V α) (k : α → Prog Z V Prop) (T : Tab V) :
    val ν (p >>= k) T = mean (lawWith (ro ν) p T) fun r => val ν (k r.1) r.2 := mean_lawWith_seq _ _ _ _ _
theorem val_sample (l : PMF α) (k : α → Prog Z V Prop) (T : Tab V) :
    val ν (sample l >>= k) T = mean l fun a => val ν (k a) T := mean_lawWith_sample_seq _ _ _ _ _
theorem val_some {z : Z} {T : Tab V} {v : V z} (h : T z = some v) (k : V z → Prog Z V Prop) :
    val ν (call z >>= k) T = val ν (k v) T := by
  rw [val_seq, lawWith_call, ro_some ν h, mean_pure]
theorem val_none {z : Z} {T : Tab V} (h : T z = none) (k : V z → Prog Z V Prop) :
    val ν (call z >>= k) T = mean (ν z) fun v => val ν (k v) (update T z (some v)) := by
  rw [val_seq, lawWith_call, ro_none ν h, mean_map]
/-- A point that the table lacks may be drawn before the run. -/
theorem val_early {z : Z} {T : Tab V} (h : T z = none) (p : Prog Z V Prop) :
    val ν p T = mean (ν z) fun v => val ν p (update T z (some v)) := ro_early ν z p T h fun _ _ _ => rfl
theorem lazy_true (p : Prog Z V Prop) (T : Tab V) : lazy ν p T True = val ν p T := by
  rw [lazy_eq_lawWith, ← mean_ind_true, mean_map]; rfl
/-- An inequality between two quantities that early draws keep may assume that finitely many points are drawn. -/
theorem le_of_filled {A B : Tab V → ℝ≥0∞} {e : ℝ≥0∞}
    (hA : ∀ T z, T z = none → A T = mean (ν z) fun v => A (update T z (some v)))
    (hB : ∀ T z, T z = none → B T = mean (ν z) fun v => B (update T z (some v))) {F : Set Z} (hF : F.Finite)
    (h : ∀ T, (∀ z ∈ F, T z ≠ none) → A T ≤ B T + e) (T : Tab V) : A T ≤ B T + e := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact h T fun _ hz => hz.elim
  | @insert z F _ _ ih =>
    refine ih fun T hT => ?_
    by_cases hz : T z = none
    · rw [hA T z hz, hB T z hz, ← mean_add_const]
      refine mean_mono _ fun v _ => h _ fun y hy => ?_
      by_cases e : y = z
      · subst e; simp
      · rw [update_of_ne e]; exact hT y (hy.resolve_left e)
    · exact h T fun y hy => hy.elim (fun e => e ▸ hz) (hT y)
/-- A run keeps the values that its table holds. -/
theorem ro_keeps (p : Prog Z V α) {T : Tab V} {z : Z} {v : V z} (h : T z = some v) :
    ∀ r ∈ (lawWith (ro ν) p T).support, r.2 z = some v :=
  lawWith_inv (Inv := fun T : Tab V => T z = some v) (fun x T hT r hr => by
    obtain ⟨e, e'⟩ := mem_ro ν hr
    by_cases hx : z = x
    · subst hx; rw [e, update_self, e' v hT]
    · rw [e, update_of_ne hx, hT]) p h
end Values

section Hidden
variable {ι K α : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [Nonempty K]
theorem mean_resample (i : ι) (g : (ι → K) → ℝ≥0∞) :
    mean (unif (ι → K)) g = mean (unif K) fun c => mean (unif (ι → K)) fun κ => g (update κ i c) := by
  let e : (ι → K) × K ≃ (ι → K) × K := ⟨fun y => (update y.1 i y.2, y.1 i), fun y => (update y.1 i y.2, y.1 i),
    fun y => by simp, fun y => by simp⟩
  have h := mean_unif_equiv e fun y => g y.1
  rw [mean_unif_prod, mean_unif_prod] at h
  simp only [mean_const] at h
  rw [mean_comm]; exact h.symm
/-- The mean of `g` over families that take the known values `k` and are uniform elsewhere. -/
def across (k : ι → Option K) (g : (ι → K) → ℝ≥0∞) : ℝ≥0∞ := mean (unif (ι → K)) fun S => g fun p => (k p).getD (S p)
/-- The family takes the known values. -/
def Takes (k : ι → Option K) (σ : ι → K) : Prop := ∀ p r, k p = some r → σ p = r
theorem across_mono {k : ι → Option K} {g g' : (ι → K) → ℝ≥0∞} (h : ∀ σ, Takes k σ → g σ ≤ g' σ) : across k g ≤ across k g' :=
  mean_mono _ fun S _ => h _ fun p r e => by simp [e]
theorem across_congr {k : ι → Option K} {g g' : (ι → K) → ℝ≥0∞} (h : ∀ σ, Takes k σ → g σ = g' σ) : across k g = across k g' :=
  le_antisymm (across_mono fun σ t => (h σ t).le) (across_mono fun σ t => (h σ t).ge)
theorem across_add (k : ι → Option K) (g g' : (ι → K) → ℝ≥0∞) : across k (fun σ => g σ + g' σ) = across k g + across k g' :=
  mean_add _ _ _
theorem across_const (k : ι → Option K) (c : ℝ≥0∞) : across k (fun _ => c) = c := mean_const _ _
theorem across_mean (k : ι → Option K) (μ : PMF α) (g : (ι → K) → α → ℝ≥0∞) :
    across k (fun σ => mean μ fun a => g σ a) = mean μ fun a => across k fun σ => g σ a := mean_comm _ _ _
/-- An unknown value may be drawn now. -/
theorem across_none {k : ι → Option K} {p : ι} (h : k p = none) (g : (ι → K) → ℝ≥0∞) :
    across k g = mean (unif K) fun r => across (update k p (some r)) g := by
  rw [across, mean_resample p]
  refine congrArg _ (funext fun r => congrArg _ (funext fun S => congrArg g (funext fun p' => ?_)))
  by_cases e : p' = p
  · subst e; simp [h]
  · simp [update_of_ne e]
/-- An unknown value meets a given one with chance one over the number of values. -/
theorem across_hit {k : ι → Option K} {p : ι} (h : k p = none) (r : K) :
    across k (fun σ => ind (σ p = r)) = (Fintype.card K : ℝ≥0∞)⁻¹ := by
  rw [across_none h, ← unif_apply r, ← mean_ind_eq]
  refine congrArg _ (funext fun c => ?_)
  rw [← across_const (update k p (some c)) (ind (c = r))]
  exact across_congr fun σ t => by rw [t p c (by simp)]
end Hidden
end Freshet.Dealing.Showing
