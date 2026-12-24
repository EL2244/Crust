import Sylvanite.Spec.Final.Quantum
import Sylvanite.Spec.Lemmas.Math.Quantum.Window
import Sylvanite.Spec.Lemmas.Eqns.Math.Oracle.Eager
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Window
/-!
Running quantum programs with the hash function taken from the handler state (`stepAt`, `evalAt`, `lawAt`), and lemmas
equating these runs to denotations and to `qrom`.
-/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp
variable {Q Y : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q} {α σ : Type}
theorem Query.σ_congr (q : Query R M) {H H' : ∀ q, R q} (h : ∀ x ∈ M.D, H x = H' x) :
    q.σ H = q.σ H' := Equiv.ext fun w => q.reads H H' w fun x e => h x (q.dom w x e)

/-- An operation on the register when the hash function is `H`. -/
noncomputable def opAt (H : ∀ q, R q) : ∀ o : Op R M, Ket M.W → PMF (OpR o × Ket M.W)
  | .act I, ψ => I.born ψ
  | .query q, ψ => PMF.pure ((), ψ.perm (q.σ H))

/-- One call of a quantum program against a handler `h` whose state `s` fixes the hash function `H s`. -/
noncomputable def stepAt (H : σ → ∀ q, R q) (h : ∀ y, σ → PMF (RY y × σ)) :
    ∀ x : Op R M ⊕ Y, Ket M.W × σ → PMF (SumR OpR RY x × (Ket M.W × σ))
  | .inl o, s => (opAt (H s.2) o s.1).map fun r => (r.1, r.2, s.2)
  | .inr y, s => (h y s.2).map fun r => (r.1, s.1, r.2)

variable [DecidableEq Q] [∀ q, Nonempty (R q)]

theorem run_readAll {hash : ∀ q, Comp Y RY (R q)} {h : ∀ y, σ → PMF (RY y × σ)} {s : σ}
    {H : ∀ q, R q} (hh : ∀ q, (hash q).run h s = PMF.pure (H q, s)) (l : List Q) :
    ∃ H', (readAll hash l).run h s = PMF.pure (H', s) ∧ ∀ x ∈ l, H' x = H x := by
  induction l with
  | nil => exact ⟨_, rfl, by simp⟩
  | cons q qs ih =>
    obtain ⟨H', e, hH⟩ := ih
    refine ⟨Function.update H' q (H q), by simp [readAll, hh, e], fun x hx => ?_⟩
    by_cases e' : x = q
    · subst e'; simp
    · rw [Function.update_of_ne e']; exact hH x (by simpa [e'] using hx)

theorem compose_step {hash : ∀ q, Comp Y RY (R q)} {h : ∀ y, σ → PMF (RY y × σ)}
    {H : σ → ∀ q, R q} (hh : ∀ q s, (hash q).run h s = PMF.pure (H s q, s)) :
    compose (step (M := M) hash) h = stepAt H h := by
  funext x s
  rcases x with (I | q) | y
  · simp [compose, step, stepAt, opAt, PMF.map_comp, Function.comp_def]
  · obtain ⟨H', e, hH⟩ := run_readAll (hh · s.2) M.D.toList
    simp [compose, step, stepAt, opAt, e, PMF.pure_map,
      q.σ_congr fun x hx => hH x (Finset.mem_toList.2 hx)]
  · simp [compose, step, stepAt, PMF.map_comp, Function.comp_def]

theorem run_den {hash : ∀ q, Comp Y RY (R q)} {h : ∀ y, σ → PMF (RY y × σ)}
    {H : σ → ∀ q, R q} (hh : ∀ q s, (hash q).run h s = PMF.pure (H s q, s))
    (c : Prog R M Y RY α) (s : σ) :
    (den hash c).run h s = (c.run (stepAt H h) (M.init, s)).map fun o => (o.1, o.2.2) := by
  simp [den, run_sim, compose_step hh, PMF.map_comp, Function.comp_def]

theorem sim_step_liftR (hash : ∀ q, Comp Y RY (R q)) (c : Comp Y RY α) (ψ : Ket M.W) :
    (liftR c : Prog R M Y RY α).sim (step hash) ψ = (·, ψ) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => simp [liftR, step, map_def, ask] at ih ⊢; simp [ih]
  | sample p k ih => simp [liftR, map_def] at ih ⊢; simp [ih]

/-! ### Closed games -/

omit [∀ q, Nonempty (R q)] in
/-- The programmable oracle as a function that is updated. -/
noncomputable def tabP : ∀ x : AP R, (∀ q, R q) → PMF (APR x × ∀ q, R q)
  | .ask q, H => PMF.pure (H q, H)
  | .prog q r, H => PMF.pure ((), Function.update H q r)

/-- The law of a closed game from the function `H`. -/
noncomputable def lawAt (c : Game R M α) (H : ∀ q, R q) : PMF α :=
  (c.run (stepAt id tabP) (M.init, H)).map Prod.fst

omit [∀ q, Nonempty (R q)] in
theorem overlay_cons' (q : Q) (r : R q) (L : Log Q R) (H : ∀ q, R q) :
    Log.overlay (⟨q, r⟩ :: L) H = Function.update (L.overlay H) q r := by
  funext x
  by_cases e : x = q
  · subst e; simp [Log.overlay]
  · simp [Log.overlay, Log.get_cons_ne e, Function.update_of_ne e]

variable [∀ q, Fintype (R q)]

omit [∀ q, Fintype (R q)] in
theorem den_tabP (c : Game R M α) (H : ∀ q, R q) :
    ((den askP c).run tabP H).map Prod.fst = lawAt c H := by
  rw [run_den (H := id) fun q s => by simp [askP, tabP], PMF.map_comp]; rfl

/-! ### The model `qrom` -/
open Final

/-- A program of the model on the function `H`. -/
noncomputable def evalAt (c : Prog R M Q R α) (H : ∀ q, R q) : PMF α :=
  (c.run (stepAt (fun _ : Unit => H) fun q u => PMF.pure (H q, u)) (M.init, ())).map Prod.fst

omit [∀ q, Fintype (R q)] in
theorem eval_den (c : Prog R M Q R α) (H : ∀ q, R q) : (den ask c).eval H = evalAt c H := by
  have := congrArg (PMF.map Prod.fst) (eval_eq_run (H := H) (den ask c) ())
  rw [run_den (H := fun _ => H) fun q s => by simp, PMF.map_comp, PMF.map_comp] at this
  exact (PMF.map_id _).symm.trans this.symm

theorem qrom_run (c : Prog R M Q R α) : (qrom R M).run c = Sylvanite.out (unif R) (den ask c) [] := by
  have : (qrom R M).step = compose (step ask) (ro (unif R)) := by
    funext x s
    rcases x with o | q
    · rfl
    · simp [qrom, Model.extend, rom, compose, step, PMF.map_comp, Function.comp_def]
  have e : (qrom R M).run c = ((PMF.pure []).map (M.init, ·)).bind fun s =>
      (c.run (compose (step ask) (ro (unif R))) s).map Prod.fst := by rw [← this]; rfl
  rw [e, Sylvanite.out, den, run_map, run_sim, PMF.map_comp, PMF.map_comp, PMF.pure_map,
    PMF.pure_bind]
  rfl

theorem mean_qrom (c : Prog R M Q R α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    Mean (fun H => Ex (evalAt c H) g) (Ex ((qrom R M).run c) g) := by
  simpa only [qrom_run, Log.overlay_nil, eval_den] using mean_out (den ask c) hg []

/-- A program that does not program the oracle, as a game. -/
def toGame (c : Prog R M Q R α) : Game R M α :=
  c.subst fun
    | .inl o => ask (Q := Op R M ⊕ AP R) (R := SumR OpR APR) (.inl o)
    | .inr q => ask (Q := Op R M ⊕ AP R) (R := SumR OpR APR) (.inr (.ask q))

omit [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem lawAt_toGame (c : Prog R M Q R α) (H : ∀ q, R q) : lawAt (toGame c) H = evalAt c H := by
  rw [lawAt, evalAt, toGame, run_subst, ← run_map_state' (fun s : Ket M.W × Unit => (s.1, H))
    (h := stepAt (fun _ : Unit => H) fun q u => PMF.pure (H q, u)) _ c (M.init, ()), PMF.map_comp]
  · rfl
  rintro (o | q) s <;> simp [stepAt, tabP, PMF.map_comp, Function.comp_def, PMF.pure_map]

end Sylvanite.Quantum
