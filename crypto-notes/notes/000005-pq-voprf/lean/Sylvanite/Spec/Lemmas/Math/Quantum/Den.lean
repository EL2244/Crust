import Sylvanite.Spec.Lemmas.Math.Quantum.Born
/-!
Defines `kstep`, one quantum program call as a `KProg`. Relates runs under `step` to runs under `kstep`, giving `Ex`
over `den` as `wp` of `out f` at `M.init`.
-/
open ENNReal
namespace Sylvanite.Quantum
variable {Q Y σ α : Type} {R : Q → Type} {RY : Y → Type} [DecidableEq Q] [∀ q, Nonempty (R q)]
  {M : Reg Q} (hash : ∀ q, Comp Y RY (R q)) (g : ∀ y, σ → PMF (RY y × σ))

/-- One call of a quantum program when `g` answers the classical calls. -/
noncomputable def kstep : ∀ x : Op R M ⊕ Y, σ → KProg M.W (SumR OpR RY x × σ)
  | .inl (.act I), s => (·, s) <$> I.kraus
  | .inl (.query q), s => .sample ((readAll hash M.D.toList).run g s) fun o =>
      (·, o.2) <$> apply (permLin (q.σ o.1))
  | .inr y, s => Comp.coin (g y s)

theorem rep_step (x : Op R M ⊕ Y) (ψ : Ket M.W) (s : σ) :
    Rep (((step hash x ψ).run g s).map fun o => ((o.1.1, o.2), o.1.2)) (kstep hash g x s) ψ.1 := by
  intro f hf
  rcases x with (I | q) | y
  · simp only [step, kstep, Comp.run_coin, ex_map, wp_map]
    exact Rep.born I ψ (fun j => f (j, s)) fun _ => hf _
  · simp only [step, kstep, Comp.run_map, ex_map, wp_sample, wp_map, wp_apply, permLin_ket]
  · simp only [step, kstep, Comp.run_map, Comp.run_ask, ex_map, wp_coin]

/-- The run from any unit vector. -/
theorem rep_sim (c : Prog R M Y RY α) (ψ : Ket M.W) (s : σ) :
    Rep (((c.sim (step hash) ψ).run g s).map fun o => ((o.1.1, o.2), o.1.2))
      (c.sim (kstep hash g) s) ψ.1 := by
  induction c generalizing ψ s with
  | pure a => rw [Comp.sim_pure, Comp.run_pure, PMF.pure_map]; exact .pure _ _
  | sample p k ih =>
    rw [Comp.sim_sample, Comp.run_sample, PMF.map_bind]; exact .sample p fun b => ih b ψ s
  | query x k ih =>
    have := (rep_step hash g x ψ s).bind (q := fun o => (((k o.1.1).sim (step hash) o.2).run g
      o.1.2).map fun o => ((o.1.1, o.2), o.1.2)) fun a φ => ih a.1 φ a.2
    rw [PMF.bind_map, Function.comp_def, ← PMF.map_bind] at this
    rw [Comp.sim_query, Comp.run_bind]
    exact this

/-- The law of the result and of the handler's state. -/
theorem ex_den (c : Prog R M Y RY α) (s : σ) (f : α × σ → ℝ≥0∞) :
    Ex ((den hash c).run g s) f = wp (c.sim (kstep hash g) s) (out f) M.init.1 := by
  rw [← (rep_sim hash g c M.init s).ex_out, den, Comp.run_map, ex_map, ex_map]

end Sylvanite.Quantum
