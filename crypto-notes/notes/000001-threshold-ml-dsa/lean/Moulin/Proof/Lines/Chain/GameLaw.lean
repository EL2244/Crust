import Moulin.Proof.Lines.Chain.GameEnv
import Moulin.Proof.Window.BridgeGenB
open MoulinTracked.Rejection Moulin.Proof.Lines.Trees
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Game
open Classical MeasureTheory ProbabilityTheory Shared.Mldsa Moulin.Proof.Window.Gen Common Shared.Gauss.Core
open MoulinTracked.Rejection (Source Move View Environment history chance used attempt Bounded Fair Flat noise)
open Moulin.Rejection (Shown History Test real)
open Moulin.Proof.Lines.Trees (Tree I)
open scoped ENNReal

variable {n m : ℕ} {A Pub Sec : Type} [MeasurableSpace Pub] [Fintype Sec] (N : MoulinTracked.Rejection.Source Pub Sec m) (Ts : Fin n → Test A 1)

def reply (α : Fin n → Pub) (β : Fin n → Sec) (v : Move n m A) : Measure (Shown 1) :=
  Option.elim v (Measure.dirac (0, 0)) fun v => MoulinTracked.Rejection.attempt N (Ts v.1) v.2.2 (N.nonce (α v.1) (β v.1) v.2.1)
def Chances : Prop := ∀ i a x, 0 ≤ (Ts i).p a 0 x ∧ (Ts i).p a 0 x ≤ 1
theorem reply_prob (h : Chances Ts) (α : Fin n → Pub) (β : Fin n → Sec) (v : Move n m A) :
    IsProbabilityMeasure (reply N Ts α β v) := by
  rcases v with _ | ⟨i, j, a⟩
  · exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))
  · have hp := h i a (N.nonce (α i) (β i) j)
    have : IsProbabilityMeasure (noise N) := by unfold noise Common.normal; infer_instance
    have mf : Measurable fun ε : Moulin.Rejection.RealPair =>
        ((0 : Fin 1).succ, real (N.nonce (α i) (β i) j) + (Ts i).ν a + ε) := measurable_const.prodMk (measurable_const.add measurable_id)
    have : IsProbabilityMeasure ((noise N).map fun ε : Moulin.Rejection.RealPair =>
        ((0 : Fin 1).succ, real (N.nonce (α i) (β i) j) + (Ts i).ν a + ε)) := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 inferInstance
    refine ⟨?_⟩
    simp only [reply, Option.elim, MoulinTracked.Rejection.attempt, Fin.sum_univ_one]
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, ← ENNReal.ofReal_add hp.1 (sub_nonneg.2 hp.2)]
    simp
def kern (α : Fin n → Pub) (β : Fin n → Sec) : Kernel (Place n m A) (Shown 1) :=
  ⟨fun x => reply N Ts α β x.move, Measure.measurable_of_measurable_coe _ fun _ _ => .of_discrete⟩
theorem kern_markov (h : Chances Ts) (α : Fin n → Pub) (β : Fin n → Sec) : IsMarkovKernel (kern (m := m) N Ts α β) :=
  ⟨fun x => reply_prob N Ts h α β x.move⟩

variable [Countable Pub] [DiscreteMeasurableSpace Pub] (T : ℕ) (x0 : (Fin n → Pub) → Place n m A) {M : ℕ}
  (fit : ∀ α, Fit M (x0 α).used (x0 α).tree) (empty : ∀ α, (x0 α).used = ∅)
def nested (α : Fin n → Pub) (β : Fin n → Sec) : ∀ t, Measure (Nest T t) :=
  Renyi.law ((Measure.dirac ()).prod (Measure.pi fun _ => volume))
    (fun t => (kern N Ts α β).comap (replayed T x0 α t) (replayed_meas T x0 α t))
theorem history_eq (h : Chances Ts) (α : Fin n → Pub) (β : Fin n → Sec) : ∀ t,
    history N Ts (env T x0 fit empty) α β t = (nested N Ts T x0 α β t).map (view T α t)
  | 0 => by
    let g : (Fin T → I) → View (Fin T → I) Pub n 1 0 := fun ω => ((ω, α), Fin.elim0)
    have mg : Measurable g := (measurable_id.prodMk measurable_const).prodMk measurable_const
    show (Measure.pi fun _ => volume).map g =
      @Measure.map (Unit × (Fin T → I)) _ Prod.instMeasurableSpace _ (g ∘ Prod.snd) ((Measure.dirac ()).prod (Measure.pi fun _ => volume))
    rw [← Measure.map_map mg measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  | r + 1 => by
    have hK : IsMarkovKernel (kern (m := m) N Ts α β) := kern_markov N Ts h α β
    have := Renyi.finite_law ((Measure.dirac ()).prod (Measure.pi fun _ : Fin T => volume))
      (fun t => (kern N Ts α β).comap (replayed T x0 α t) (replayed_meas T x0 α t)) r
    let F (v : View (Fin T → I) Pub n 1 r) : Measure (View (Fin T → I) Pub n 1 (r + 1)) :=
      (reply N Ts α β ((env T x0 fit empty).σ r v)).map fun o => (v.1, Fin.snoc v.2 o)
    have mh (v : View (Fin T → I) Pub n 1 r) :
        Measurable fun o : Shown 1 => ((v.1, Fin.snoc v.2 o) : View (Fin T → I) Pub n 1 (r + 1)) :=
      (measurable_next T r).comp measurable_prodMk_left
    let Kσ : Kernel (View (Fin T → I) Pub n 1 r) (Shown 1) := (kern (m := m) N Ts α β).comap (now T x0 r) (now_meas T x0 r)
    have mF (S) (hS : MeasurableSet S) : Measurable fun v => F v S := by
      simp only [F, Measure.map_apply (mh _) hS]
      exact Kernel.measurable_kernel_prodMk_left (κ := Kσ) (measurable_next T r hS)
    change (history N Ts (env T x0 fit empty) α β r).bind F = _
    ext S hS
    rewrite [Measure.bind_apply hS (Measure.measurable_of_measurable_coe F mF).aemeasurable, history_eq h α β r,
      lintegral_map (mF S hS) (view_meas T α r), Measure.map_apply (view_meas T α (r + 1)) hS]
    refine Eq.trans ?_ (Measure.compProd_apply (view_meas T α (r + 1) hS)).symm
    refine lintegral_congr fun v => ?_
    simp only [F, Measure.map_apply (mh _) hS]
    show reply N Ts α β (now T x0 r (view T α r v)).move _ = reply N Ts α β (replayed T x0 α r v).move _
    rw [now_view]
    rfl
theorem history_won (h : Chances Ts) (α : Fin n → Pub) (β : Fin n → Sec) :
    history N Ts (env T x0 fit empty) α β T (now T x0 T ⁻¹' {x | x.tree = .leaf true}) =
      (x0 α).tree.valT (reply N Ts α β) T := by
  have : ∀ v, IsProbabilityMeasure (reply (m := m) N Ts α β v) := reply_prob N Ts h α β
  have : IsMarkovKernel (kern (m := m) N Ts α β) := kern_markov N Ts h α β
  have g := genLaw (Place n m A) I (Shown 1) Unit (.dirac ()) volume (kern N Ts α β) (fun _ => x0 α) Place.step T 0
    (.pure (x0 α)) (Place.law (reply N Ts α β)) measurable_const (by simp [PMF.toMeasure_pure]) step_meas step_range
    (step_law (reply N Ts α β)) (replayed_meas T x0 α) (replayed_range T x0 α) T le_rfl
  have e : now T x0 T ∘ view T α T = replayed T x0 α T := funext (now_view T x0 α T)
  rw [history_eq N Ts T x0 fit empty h α β T, Measure.map_apply (view_meas T α T) (now_meas T x0 T .of_discrete),
    ← Set.preimage_comp, e, ← Measure.map_apply (replayed_meas T x0 α T) .of_discrete]
  change ((nested N Ts T x0 α β T).map (replayed T x0 α T)) _ = _
  rw [nested, g, ← avg_run, PMF.toMeasure_apply _ .of_discrete]
  refine tsum_congr fun ⟨t, U⟩ => ?_
  rcases t with (_ | _) | _ <;> simp [Tree.won, Hop.indB]
theorem chance_won [Fintype Pub] (h : Chances Ts) :
    chance N Ts (env T x0 fit empty) T (now T x0 T ⁻¹' {x | x.tree = .leaf true}) =
      (∑ α, ∑ β, (x0 α).tree.valT (reply N Ts α β) T) / (Fintype.card (Fin n → Pub) * Fintype.card (Fin n → Sec)) := by
  unfold chance; simp only [history_won N Ts T x0 fit empty h]
end Moulin.Proof.Lines.Game

namespace Moulin.Proof.Lines.Game
open Classical MeasureTheory
open MoulinTracked.Rejection (Source Bounded Fair Flat chance used)
open Moulin.Rejection (Test)
open scoped ENNReal
variable {n m : ℕ} {A Pub Sec : Type} [MeasurableSpace Pub] [Countable Pub] [DiscreteMeasurableSpace Pub] [Fintype Pub]
  [Fintype Sec] [Countable A] (N : MoulinTracked.Rejection.Source Pub Sec m)
theorem tree_bound {B₀ : ℝ} {D : ℝ≥0∞} {bound : ℕ → ℕ → ℝ≥0∞ → ℝ≥0∞} (hb : Bounded N B₀ D bound fun _ _ => True)
    (mono : ∀ n Q, Monotone (bound n Q)) (Ts : Fin n → Test A 1) (Bs : Fin n → ℝ)
    (hT : ∀ i, 0 < Bs i ∧ Bs i ≤ B₀ ∧ Fair N (Ts i) (Bs i) ∧ Flat (Ts i) D) {M : ℕ}
    (x0 : (Fin n → Pub) → Place n m A) (fit : ∀ α, Fit M (x0 α).used (x0 α).tree) (empty : ∀ α, (x0 α).used = ∅) :
    (∑ α, ∑ β, (x0 α).tree.val (reply N Ts α β)) / (Fintype.card (Fin n → Pub) * Fintype.card (Fin n → Sec)) ≤
      bound n M ((∑ α, ∑ β, (x0 α).tree.val (reply N (fun i => (Ts i).ideal) α β)) /
        (Fintype.card (Fin n → Pub) * Fintype.card (Fin n → Sec))) := by
  have hr : Chances Ts := fun i a x => ⟨(hT i).2.2.1.p_nonneg a 0 x, by simpa using (hT i).2.2.1.p_le a x⟩
  have hi : Chances fun i => (Ts i).ideal := fun i a x => ⟨(hT i).2.2.1.p₀_nonneg a 0,
    by have := (hT i).2.2.1.p₀_le a; simp only [Fin.sum_univ_one] at this; show (Ts i).p₀ a 0 ≤ 1; linarith⟩
  set c : ℝ≥0∞ := Fintype.card (Fin n → Pub) * Fintype.card (Fin n → Sec)
  have e : (∑ α, ∑ β, (x0 α).tree.val (reply N Ts α β)) / c =
      ⨆ T, (∑ α, ∑ β, (x0 α).tree.valT (reply N Ts α β) T) / c := by
    simp only [Tree.val_eq]
    rw [← ENNReal.iSup_div]
    congr 1
    rw [← ENNReal.finsetSum_iSup_of_monotone fun α => ?_]
    · exact Finset.sum_congr rfl fun α _ => ENNReal.finsetSum_iSup_of_monotone fun β => Tree.valT_mono _
    · exact fun a b l => Finset.sum_le_sum fun β _ => Tree.valT_mono _ l
  rw [e]
  refine iSup_le fun T => ?_
  have used_le (v) : (used (env T x0 fit empty).σ T v).card ≤ M := by
    rw [show (env T x0 fit empty).σ = fun t v => (now T x0 t v).move from rfl, now_used T x0 empty]
    exact fit_card (now_fit T x0 fit T v)
  have := hb 1 le_rfl A (Fin T → I) n Ts Bs hT (env T x0 fit empty) T M trivial used_le
    (now T x0 T ⁻¹' {x | x.tree = .leaf true}) (now_meas T x0 T (MeasurableSet.of_discrete (s := {x : Place n m A | x.tree = .leaf true})))
  rw [chance_won N Ts T x0 fit empty hr, chance_won N _ T x0 fit empty hi] at this
  refine this.trans (mono n M ?_)
  gcongr with α _ β _
  exact Tree.valT_le_val (ϱ := reply N (fun i => (Ts i).ideal) α β) (x0 α).tree T
end Moulin.Proof.Lines.Game
