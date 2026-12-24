import Common.Hops.Proof.LawSim
import Moulin.Proof.First.Mean.Base
import Moulin.Proof.Majority.Stop.Plan
open Common Common.Hop Moulin.Base
noncomputable section
namespace MoulinMajority.Check.Stop
open Classical Finset
open scoped ENNReal
variable {α σ Q ι : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} {B B' : σ → Prop}

theorem reach_le_one (A : Prog Q R α) : ∀ s, reach h B A s ≤ 1 := by
  induction A with
  | ret a => intro s; simp only [reach]; split <;> simp
  | draw p k ih => intro s; exact mean_le_one _ fun b => ih b s
  | ask x k ih => intro s; simp only [reach]; split; exacts [le_rfl, mean_le_one _ fun r => ih _ _]
theorem reach_of (A : Prog Q R α) : ∀ s, B s → reach h B A s = 1 := by
  induction A with
  | ret a => intro s hs; exact if_pos hs
  | draw p k ih => intro s hs; simp only [reach, ih _ s hs, mean_const]
  | ask x k ih => intro s hs; exact if_pos hs
variable {Inv : σ → Prop}
theorem reach_mono (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (hB : ∀ s, Inv s → B s → B' s)
    (A : Prog Q R α) : ∀ s, Inv s → reach h B A s ≤ reach h B' A s := by
  induction A with
  | ret a =>
    intro s hs; simp only [reach]
    by_cases b : B s
    · rw [if_pos b, if_pos (hB s hs b)]
    · rw [if_neg b]; exact zero_le
  | draw p k ih => intro s hs; exact mean_mono _ fun b _ => ih b s hs
  | ask x k ih =>
    intro s hs
    by_cases b : B' s
    · rw [reach_of _ s b]; exact reach_le_one _ _
    · simp only [reach, if_neg b, if_neg fun e => b (hB s hs e)]
      exact mean_mono _ fun r hr => ih _ _ (keep x s hs r hr)
theorem reach_never (A : Prog Q R α) : ∀ s, reach h (fun _ => False) A s = 0 := by
  induction A with
  | ret a => intro s; exact if_neg id
  | draw p k ih => intro s; simp only [reach, ih, mean_const]
  | ask x k ih => intro s; simp only [reach, if_false, ih, mean_const]
theorem reach_zero (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (hB : ∀ s, Inv s → ¬ B s)
    (A : Prog Q R α) (s : σ) (hs : Inv s) : reach h B A s = 0 :=
  le_antisymm ((reach_mono keep hB A s hs).trans (reach_never A s).le) zero_le
theorem reach_sum (I : Finset ι) (B : ι → σ → Prop) (A : Prog Q R α) :
    ∀ s, reach h (fun z => ∃ i ∈ I, B i z) A s ≤ ∑ i ∈ I, reach h (B i) A s := by
  have hit (A : Prog Q R α) (s : σ) (e : ∃ i ∈ I, B i s) :
      reach h (fun z => ∃ i ∈ I, B i z) A s ≤ ∑ i ∈ I, reach h (B i) A s := by
    obtain ⟨i, hi, b⟩ := e
    refine (reach_le_one _ _).trans ((reach_of (h := h) A s b).ge.trans ?_)
    exact single_le_sum (f := fun i => reach h (B i) A s) (fun _ _ => zero_le) hi
  induction A with
  | ret a =>
    intro s
    by_cases e : ∃ i ∈ I, B i s
    · exact hit _ s e
    · simp only [reach, if_neg e]; exact zero_le
  | draw p k ih => intro s; simp only [reach, ← mean_sum]; exact mean_mono _ fun b _ => ih b s
  | ask x k ih =>
    intro s
    by_cases e : ∃ i ∈ I, B i s
    · exact hit _ s e
    · rw [sum_congr rfl fun i hi => show reach h (B i) (.ask x k) s = mean (h x s) fun r => reach h (B i) (k r.1) r.2 from
        if_neg fun b => e ⟨i, hi, b⟩, ← mean_sum]
      simp only [reach, if_neg e]
      exact mean_mono _ fun r _ => ih _ _
theorem val_le_reach {fin : α → σ → ℝ≥0∞} (hf : ∀ a s, fin a s ≤ 1) (keep : ∀ x s, Inv s → ∀ r ∈ (h' x s).support, Inv r.2)
    (same : ∀ x s, Inv s → ¬ B s → h x s = h' x s) (A : Prog Q R α) :
    ∀ s, Inv s → Hop.val h fin A s ≤ Hop.val h' fin A s + reach h' B A s := by
  have one (A : Prog Q R α) (s : σ) : Hop.val h fin A s ≤ 1 :=
    val_le_falls (fun _ => 1) hf (fun x s => (mean_const (h x s) 1).le) A s
  induction A with
  | ret a => intro s _; rw [val_ret, val_ret]; exact le_self_add
  | draw p k ih =>
    intro s hs; rw [val_draw, val_draw]
    exact (mean_mono p fun b _ => ih b s hs).trans (mean_add _ _ _).le
  | ask x k ih =>
    intro s hs
    by_cases b : B s
    · rw [reach_of _ s b]; exact (one _ s).trans le_add_self
    · rw [val_ask, val_ask, same x s hs b]
      simp only [reach, if_neg b]
      exact (mean_mono _ fun r hr => ih _ _ (keep x s hs r hr)).trans (mean_add _ _ _).le
end MoulinMajority.Check.Stop
