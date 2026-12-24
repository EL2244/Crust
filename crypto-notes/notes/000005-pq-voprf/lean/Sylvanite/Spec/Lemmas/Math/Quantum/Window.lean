import Sylvanite.Spec.Lemmas.Math.Oracle.EagerMore
import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
import Sylvanite.Spec.Lemmas.Math.Quantum.Hybrid
import Sylvanite.Spec.Lemmas.Math.Quantum.Dephase
import Sylvanite.Spec.Lemmas.Math.Quantum.Den
/-!
Random functions as limits of `window` distributions, uniform on growing finite sets; programs agreeing on every
function have equal `out` under the uniform oracle.
-/
open ENNReal Filter Topology
namespace Sylvanite
open Privacy
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {α β : Type}

/-- A table on `D`, extended by a fixed value. -/
noncomputable def extendOn (D : Finset Q) (h : ∀ x : D, R x) : ∀ q, R q := fun q =>
  if e : q ∈ D then h ⟨q, e⟩ else Classical.arbitrary _

/-- Functions that are uniform on `D` and fixed elsewhere. -/
noncomputable def window (R : Q → Type) [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (D : Finset Q) :
    PMF (∀ q, R q) := (PMF.uniformOfFintype (∀ x : D, R x)).map (extendOn D)

/-- `v` is the mean of `f` over a random function. -/
def Mean (f : (∀ q, R q) → ℝ≥0∞) (v : ℝ≥0∞) : Prop :=
  Tendsto (fun D => Ex (window R D) f) atTop (𝓝 v)

theorem ex_window_update {D : Finset Q} {q : Q} (hq : q ∈ D) (f : (∀ q, R q) → ℝ≥0∞) :
    Ex (window R D) f = Ex (unif R q) fun r => Ex (window R D) fun H => f (Function.update H q r) := by
  simp only [window, ex_map]
  rw [Hidden.ex_update (M := fun x : D => R x) ⟨q, hq⟩, Hidden.ex_comm]
  refine ex_congr _ fun r _ => ex_congr _ fun h _ => congrArg f ?_
  funext x
  by_cases e : x = q
  · subst e; simp [extendOn, hq]
  · by_cases hx : x ∈ D
    · have : (⟨x, hx⟩ : D) ≠ ⟨q, hq⟩ := fun h => e (congrArg Subtype.val h)
      simp [extendOn, hx, Function.update_of_ne e, Function.update_of_ne this]
    · simp [extendOn, hx, Function.update_of_ne e]

theorem tendsto_ex {ι : Type*} {l : Filter ι} (p : PMF β) {f : ι → β → ℝ≥0∞} {g : β → ℝ≥0∞}
    (hf : ∀ i b, f i b ≤ 1) (h : ∀ b, Tendsto (f · b) l (𝓝 (g b))) :
    Tendsto (fun i => Ex p (f i)) l (𝓝 (Ex p g)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hg : ∀ b, g b ≤ 1 := fun b => le_of_tendsto' (h b) fun i => hf i b
  have fin : ∀ {k : β → ℝ≥0∞}, (∀ b, k b ≤ 1) → ∀ b, p b * k b ≠ ∞ := fun hk b =>
    mul_ne_top (p.apply_ne_top b) (ne_top_of_le_ne_top one_ne_top (hk b))
  have fin' : ∀ {k : β → ℝ≥0∞}, (∀ b, k b ≤ 1) → Ex p k ≠ ∞ := fun hk =>
    ne_top_of_le_ne_top one_ne_top (ex_le_of_le p fun b _ => hk b)
  rw [← ENNReal.tendsto_toReal_iff (fun i => fin' (hf i)) (fin' hg)]
  simp only [Ex, ENNReal.tsum_toReal_eq (fin hg), ENNReal.tsum_toReal_eq (fin (hf _))]
  refine tendsto_tsum_of_dominated_convergence (bound := fun b => (p b).toReal)
    (ENNReal.summable_toReal p.tsum_coe_ne_top) (fun b => ?_) (.of_forall fun i b => ?_)
  · exact (ENNReal.tendsto_toReal (fin hg b)).comp
      (ENNReal.Tendsto.const_mul (h b) (.inr (p.apply_ne_top b)))
  · rw [Real.norm_of_nonneg toReal_nonneg]
    exact toReal_mono (p.apply_ne_top b) (mul_le_of_le_one_right' (hf i b))

theorem mean_out (c : Comp Q R α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (L : Log Q R) :
    Mean (fun H => Ex (c.eval (L.overlay H)) g) (Ex (out (unif R) c L) g) := by
  have le1 : ∀ p : PMF α, Ex p g ≤ 1 := fun p => ex_le_of_le p fun a _ => hg a
  induction c generalizing L with
  | pure a => simp [Mean, ex_pure, ex_const]
  | sample p k ih =>
    simp only [Mean, Comp.eval_sample, out_sample, ex_bind]
    simp only [Hidden.ex_comm (window R _) p]
    exact tendsto_ex p (fun _ _ => ex_le_of_le _ fun _ _ => le1 _) fun b => ih b L
  | query q k ih =>
    simp only [Mean, Comp.eval_query, out_query, ex_bind]
    cases e : L.get q with
    | some r =>
      rw [ro_of_some _ e, ex_pure]
      simpa [Log.overlay, e, Mean] using ih r L
    | none =>
      rw [ro_of_none _ e, ex_map]
      refine Tendsto.congr' ?_ (tendsto_ex (unif R q)
        (fun _ _ => ex_le_of_le _ fun _ _ => le1 _) fun r => ih r (⟨q, r⟩ :: L))
      filter_upwards [eventually_ge_atTop {q}] with D hD
      rw [ex_window_update (Finset.singleton_subset_iff.1 hD)]
      refine ex_congr _ fun r _ => ex_congr _ fun H _ => ?_
      rw [Log.overlay_cons e]
      simp [Log.overlay, e]

namespace Mean
variable {f f' : (∀ q, R q) → ℝ≥0∞} {v v' ε : ℝ≥0∞}

theorem unique (h : Mean f v) (h' : Mean f v') : v = v' := tendsto_nhds_unique h h'

theorem congr (h : Mean f v) (e : ∀ H, f H = f' H) : Mean f' v := funext e ▸ h

theorem add (h : Mean f v) (h' : Mean f' v') : Mean (fun H => f H + f' H) (v + v') := by
  simpa only [Mean, ex_add] using Tendsto.add h h'

open Quantum in
theorem rt_le (h : Mean f v) (h' : Mean f' v') (le : ∀ H, rt (f H) ≤ rt (f' H) + ε) :
    rt v ≤ rt v' + ε := by
  have c : Continuous rt := ENNReal.continuous_rpow_const
  refine le_of_tendsto_of_tendsto' ((c.tendsto _).comp h) (((c.tendsto _).comp h').add_const ε)
    fun D => ?_
  have := rt_Ex_le (window R D) (f := f) (g := f') (e := fun _ => ε ^ 2) fun H _ => by
    rw [rt_of_sq]; exact le H
  rwa [ex_const, rt_of_sq] at this

end Mean

theorem pmf_ext_ex {p p' : PMF α} (h : ∀ g : α → ℝ≥0∞, (∀ a, g a ≤ 1) → Ex p g = Ex p' g) :
    p = p' := by
  classical
  refine close_zero (Close.of_le fun E => ?_)
  rw [pr_eq_ex, pr_eq_ex, h _ fun a => by split_ifs <;> simp, add_zero]

/-- Programs that agree on every function agree on the random oracle. -/
theorem out_congr_eval {c c' : Comp Q R α} {L L' : Log Q R}
    (h : ∀ H, c.eval (L.overlay H) = c'.eval (L'.overlay H)) :
    out (unif R) c L = out (unif R) c' L' :=
  pmf_ext_ex fun _ hg => (mean_out c hg L).unique ((mean_out c' hg L').congr fun H => by rw [h])

end Sylvanite
