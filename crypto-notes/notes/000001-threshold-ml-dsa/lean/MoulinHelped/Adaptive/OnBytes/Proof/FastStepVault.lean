import MoulinHelped.Adaptive.OnBytes.Proof.FastStepLe
import MoulinHelped.Adaptive.OnBytes.Proof.LinkStepFall
/-! # A step of four rounds below the vault -/
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Step
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {tabs : Tabs G} {names : ℕ → Party G → Prop} {z z' : Stand G}
variable (k : Kit G) (g : (z : Ora ⊕ Cell) → Two Ora.Ans Cell.Ans z)

theorem fixed_padTabs (F₀ : Finset (Party G)) (l : Link G) (sig : l.party ∈ l.task.signers) :
    fixed g (padTabs F₀ l tabs) = match tabs.lookup (padKey l) with
      | some T => .pure (tabs, padL F₀ l T)
      | none => (unif (Table G)).map fun T => ((padKey l, T) :: tabs, padL F₀ l T) := by
  unfold padTabs
  rw [if_neg (not_not.2 sig)]
  rcases e : tabs.lookup (padKey l) with _ | T
  · simp only [if_true, fixed_map, sample, fixed, PMF.map_comp]
    congr 1; funext T; simp [padL]
    exact PMF.bind_pure _
  · simp only [e, reduceCtorEq, if_false, fixed_map, fixed_pure, PMF.pure_map, Option.getD_some, padL]

theorem fast_vault (x : Vault G) (l : Link G) (c : ℕ) (y : List ℕ × Bytes ⊕ Broadcast G) (v : Vals) (hsx : ∃ q, shortOf x = some (l, q))
    (h : SRel names tabs z z') (sig : (∃ q, pre c y z.s = some q) → l.party ∈ l.task.signers) (sh : HiddenStore G)
    (h₁ : ∀ q, pre c y z.s = some q → ∃ a, q.2.1.runs[q.1]? = some a ∧ a.party = l.party ∧ a.transcript.task = l.task ∧
      tabs.lookup (padKey l) = z'.links.lookup a.transcript) {F : Response G × Stand G × HiddenStore G × Tabs G → ℝ≥0∞}
    {F' : Response G × Stand G × HiddenStore G → ℝ≥0∞}
    (keep : ∀ r s₂ o, (r matches .sent _ → ∃ T, tabs.lookup (padKey l) = some T) →
      F (r, { z with s := s₂, opened := o }, sh, tabs) ≤ F' (r, { z' with s := s₂, opened := o }, sh))
    (grow : ∀ π r s₂ o d, (∃ q a, pre c y z.s = some q ∧ q.2.1.runs[q.1]? = some a ∧ a.transcript = d) → r matches .sent _ →
      z'.links.lookup d = none → tabs.lookup (padKey l) = none →
      F (r, { z with s := s₂, opened := o }, sh, (padKey l, π) :: tabs) ≤ F' (r, { z' with s := s₂, opened := o, links := z'.links ++ [(d, π)] }, sh)) :
    avg (fixed g (fastFilled x c y v (z, sh, tabs))) F ≤ avg (fixed g ((fun r => (r.1, r.2, sh)) <$> onOra (@iStep G (Bad.of z'.fallen) c y v z'))) F' := by
  obtain ⟨q₀, hq⟩ := hsx
  rw [h.fallen]
  letI := Bad.of z.fallen
  have hc : G.corrupt = z.fallen := by ext j; exact mem_bad
  unfold fastFilled
  rw [hq]
  simp only [Option.elim, StepCall.answer, bStep_eq, fixed_bind, fixed_map, fixed_ora, avgB, avgM,
    fixed_eval _ (noDraw_map _ (noDraw_bStep c y 0 z)), avg_pure, eval_map]
  have hS (x' : Vals) : fixed (fun z => g (.inl z)) (bStep c y x' z) = PMF.pure (eval (fun z => g (.inl z)) (bStep c y x' z)) :=
    fixed_eval _ (noDraw_bStep c y x' z)
  refine le_trans (le_of_eq ?_) (fast_core (fun z => g (.inl z)) c y v z z' tabs l h.s (by rw [h.eq]) hc h₁ (fun r t => F (r.1, r.2, sh, t))
    (fun r => F' (r.1, r.2, sh)) keep grow)
  split_ifs with hc hs hs
  · have sig' : l.party ∈ l.task.signers := sig (by
      rcases e : pre c y z.s with _ | q
      · simp [bStep, e, Sent] at hs
      · exact ⟨q, rfl⟩)
    rw [fixed_bind, fixed_padTabs g _ l sig']
    rcases e : tabs.lookup (padKey l) with _ | T
    · simp only [PMF.bind_map, Function.comp_def, fixed_map, fixed_ora, hS, avgB, PMF.pure_map, avg_pure]
    · simp only [PMF.pure_bind, fixed_map, fixed_ora, hS, avgM, avg_pure]
  · exact absurd (show Sent _ from hc) hs
  · exact absurd hs (show ¬ Sent _ from hc)
  · simp only [fixed_bind, fixed_pure, PMF.pure_bind, fixed_map, fixed_ora, hS, avgM, avg_pure]
end MoulinHelped.Adaptive.OnBytes.Linking.Step
