import RobustTables.Proof.Boards.Defs
import MoulinTables.Proof.Wire.Pads

/-! # Pads, beside tests on keys

A test reads no pad, and its rule reads who has sent and on which jobs. So the step that removes pads holds with tests, in both directions. -/
noncomputable section
namespace RobustTables.Boards
namespace Padding
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Under Blur Sim)
open scoped ENNReal
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (g : Board X.R → Probe X → Prop)
attribute [-instance] instDecidableEqSum

/-- The host of `run'`. -/
def host' (h : Host' X) : (x : Bytes ⊕ Post' X) → Board X.R → Prog (Pads.Z X.R) (Pads.V X.R) (Two (fun _ => Out) Post'.Reply x × Board X.R)
  | .inl z, B => (·, B) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, B => h x B
theorem pr_run' (h : Host' X) (D : Caller' X Prop) :
    Pr (run' h D) = (mean (lawWith (under (ro (Pads.ν X.R)) (host' h)) D ({}, fun _ => none)) fun r => ind r.1).toReal := by
  have e₀ : run' h D = Prod.fst <$> aside Table.law (D.serve (host' h) {}) :=
    congrArg (fun k : (x : Bytes ⊕ Post' X) → Board X.R → Prog (Pads.Z X.R) (Pads.V X.R) (Two (fun _ => Out) Post'.Reply x × Board X.R) =>
      Prod.fst <$> aside Table.law (D.serve k ({} : Board X.R))) (funext fun x => funext fun B => by cases x <;> rfl)
  have e : run' h D = aside Table.law (Prod.fst <$> D.serve (host' h) {}) := by
    rw [e₀]; simp only [aside, serve_map, Functor.map_map]
  have n : (World.romWith (Table.law (R := X.R))).env = Env.random (Pads.ν X.R) := congrArg Env.random (funext fun c => by cases c <;> rfl)
  refine ((congrArg Pr e).trans ((World.rom_pr _).symm.trans (Ladder.pr_aside _ _).symm)).trans ?_
  refine (congrArg (fun E : Env (Pads.Z X.R) (Pads.V X.R) => E.Pr (Prod.fst <$> D.serve (host' h) {})) n).trans ?_
  rw [Env.pr_eq_mean]
  refine congrArg _ ((mean_pure _ _).trans ?_)
  show mean (lawWith (ro (Pads.ν X.R)) (Prod.fst <$> D.serve (host' h) {}) (fun _ => none : Tab (Pads.V X.R))) (fun r => ind r.1) = _
  rw [mean_lawWith_map, mean_lawWith_serve]

/-- The real board with tests, where a party reads its own pads alone. -/
def few' : (x : Bytes ⊕ Post' X) → Board X.R → Prog (Pads.Z' X.R) (Pads.V' X.R) (Two (fun _ => Out) Post'.Reply x × Board X.R)
  | .inl z, B => Pads.few C C' (.inl z) B
  | .inr (.inl x), B => Pads.few C C' (.inr x) B
  | .inr (.inr y), B => (fun t : Prop => (t ∧ g B y, B)) <$> (y.truth C' : Prog (Pads.Z X.R) (Pads.V X.R) Prop).via Pads.up
theorem truth_split (y : Probe X) : (y.truth C' : Prog (Pads.Z X.R) (Pads.V X.R) Prop).via Pads.split = (y.truth C').via Pads.up := by
  simp only [Probe.truth, Firm.probed, via_map]
  exact congrArg _ (Pads.secrets_split (.step y.v))
theorem blur_few' (x : Bytes ⊕ Post' X) (B : Board X.R) :
    Blur (Pads.ν' X.R) ((host' (probing C' g (realBoard C C')) x B).via Pads.split) (few' C C' g x B) := by
  rcases x with z | x | y
  · exact Pads.blur_few C C' (.inl z) B
  · exact Pads.blur_few C C' (.inr x) B
  · simp only [host', probing, few', via_map, truth_split]
    exact .refl _
variable {C C' g}
theorem few_sim' {ε : ℝ} (F : Locks.Fine (R := X.R) C C' ε) (hg : ∀ B B' : Board X.R, B.who = B'.who → B.jobs = B'.jobs → g B = g B') :
    Sim (fun u u' => Pads.Inv C C' u.1 u.2 u'.1 u'.2) (under (ro (Pads.ν' X.R)) (few' C C' g))
      (under (ro (Pads.ν X.R)) (host' (probing C' g (padBoard C C')))) := by
  rintro (z | x | y) u u' h
  · exact Pads.few_sim F.ok F.rings F.sub F.card (.inl z) u u' h
  · exact Pads.few_sim F.ok F.rings F.sub F.card (.inr x) u u' h
  · have e : g u'.1 = g u.1 := (hg _ _ h.who (by rw [h.same])).symm
    refine Coupled.map ?_
    simp only [few', host', probing, e]
    exact Pads.quiet h (fun _ _ e => e) (y.truth C') fun t : Prop => t ∧ g u.1 y
/-- The step, for each rule that reads who has sent and the jobs alone. -/
theorem pads_rule {ε : ℝ} (F : Locks.Fine (R := X.R) C C' ε) (hg : ∀ B B' : Board X.R, B.who = B'.who → B.jobs = B'.jobs → g B = g B')
    (D : Caller' X Prop) : Pr (run' (probing C' g (realBoard C C')) D) = Pr (run' (probing C' g (padBoard C C')) D) := by
  have u : Under (under (ro (Pads.ν X.R)) (host' (probing C' g (realBoard C C')))) ({}, fun _ => none)
      (under (ro (Pads.ν X.R)) (host' (probing C' g (padBoard C C')))) ({}, fun _ => none) :=
    ((Pads.under_split _ _).trans (Blur.run (blur_few' C C' g) _ _)).trans ((few_sim' F hg).under
      ⟨rfl, ⟨fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩, fun _ => rfl, fun _ _ e => (e rfl).elim, fun _ _ e => by cases e⟩)
  rw [pr_run', pr_run']
  refine congrArg _ (le_antisymm (u Prop D ind ind_le_one) ?_)
  have a := u Prop D (fun t => ind (¬ t)) fun _ => ind_le_one _
  have b := mean_ind_add_not (lawWith (under (ro (Pads.ν X.R)) (host' (probing C' g (realBoard C C')))) D ({}, fun _ => none)) (·.1)
  have c := mean_ind_add_not (lawWith (under (ro (Pads.ν X.R)) (host' (probing C' g (padBoard C C')))) D ({}, fun _ => none)) (·.1)
  refine (ENNReal.add_le_add_iff_right (mean_ind_ne_top _ _)).1 (c.le.trans (b.ge.trans (add_le_add le_rfl a)))
end Padding

open MoulinTables.Wire in
theorem pads' : Pads' := fun _ _ C _ _ D F =>
  ⟨Padding.pads_rule F (fun _ _ _ _ => rfl) D, Padding.pads_rule F (fun B B' w j => by simp only [Opened, Locks.Complete, w, j]) D⟩

end RobustTables.Boards
