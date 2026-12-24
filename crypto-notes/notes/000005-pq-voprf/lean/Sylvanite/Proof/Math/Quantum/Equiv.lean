import Sylvanite.Proof.Math.Quantum.Step
import Sylvanite.Spec.Final.Quantum
import Sylvanite.Spec.Lemmas.Math.Quantum.Equiv
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Equiv
/-! The compressed oracle simulates the random oracle perfectly. -/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α β : Type} {L L' : Log Q R} {ψ : Vec (Bas R M)} {g : α → ℝ≥0∞}

/-- A program of the quantum random-oracle model as a game that programs nothing. -/
def ofProg (c : Prog R M Q R α) : Game R M α :=
  c.subst fun
    | .inl o => Comp.ask (Q := Op R M ⊕ AP R) (R := SumR OpR APR) (.inl o)
    | .inr q => Comp.ask (Q := Op R M ⊕ AP R) (R := SumR OpR APR) (.inr (.ask q))

theorem readAll_reads (l : List Q) : readAll askP l = reads (readAll (R := R) Comp.ask l) := by
  induction l with
  | nil => rfl
  | cons q l ih => simp only [readAll, ih, reads, Comp.subst_bind, Comp.subst_ask]; rfl

theorem run_reads (p : Comp Q R α) (L : Log Q R) : (reads p).run roP L = p.run (ro (unif R)) L := by
  rw [reads, Comp.run_subst]; simp only [askP, Comp.run_ask]; rfl

theorem qrom_eq_law (c : Prog R M Q R α) : (Final.qrom R M).run c = law (ofProg c) := by
  have : c.run (Final.qrom R M).step (M.init, []) = ((ofProg c).sim (step askP) M.init |>.run roP
      []).map fun o => (o.1.1, o.1.2, o.2) := by
    rw [ofProg, Comp.sim_subst, ← Comp.run_compose]
    congr 1
    funext x s
    rcases x with (I | q) | q
    · simp [Comp.compose, step]; rfl
    · simp only [Comp.compose, Comp.sim_ask, step, readAll_reads, Comp.run_map, run_reads]
      simp only [Final.qrom, Final.Model.extend, step, Comp.run_map]; rfl
    · simp only [Comp.compose, Comp.sim_ask, step, Comp.run_map, Comp.run_ask, PMF.map_comp]; rfl
  rw [law, den, Comp.run_map, PMF.map_comp]
  have e : (Final.qrom R M).init = PMF.pure (M.init, []) := PMF.pure_map ..
  refine ((congrArg (PMF.bind · _) e).trans (PMF.pure_bind ..)).trans ?_
  exact (congrArg (PMF.map Prod.fst) this).trans (PMF.map_comp ..)

end Sylvanite.Quantum
