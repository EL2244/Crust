import Sylvanite.Spec.Math.Quantum.Local
import Sylvanite.Spec.Lemmas.Eqns.Math.Oracle.Split
/-!
Translation `prog` of quantum programs along a `Local`; the translated adversary on `H₁` equals the original on `Φ H₁
H₂` with lazy `H₂`, and under `Law` QROM runs agree.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp Final
variable {Q Q₁ Q₂ G : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RG : G → Type}
  {α σ : Type}

variable [DecidableEq Q₁] [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

namespace Local
variable (S : Local R R₁ R₂) {M : Reg Q}

/-- The translation of a program. -/
noncomputable def prog (c : Prog R M Q R α) (L : Log Q₂ R₂ := []) : Prog R₁ (S.reg M) Q₁ R₁ α :=
  Prod.fst <$> c.sim S.step L

variable [DecidableEq Q] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₁ q)]

/-- The run on `H₁`, as a program over `Q₂`. -/
noncomputable def side₂ (H₁ : ∀ q, R₁ q) (h : ∀ g, σ → Comp Q₁ R₁ (RG g × σ)) :
    ∀ x : (Op R M ⊕ Q) ⊕ G, Ket M.W × σ → Comp Q₂ R₂ (SumR (SumR OpR R) RG x × (Ket M.W × σ))
  | .inl (.inl (.act I)), s => (fun o => (o.1, o.2, s.2)) <$> coin (I.born s.1)
  | .inl (.inl (.query q)), s => (fun H₂ => ((), s.1.perm (q.σ (S.Φ H₁ H₂)), s.2)) <$>
      readAll ask (M.D.biUnion S.side).toList
  | .inl (.inr q), s => (·, s) <$> (S.link q).subst (fixL' H₁)
  | .inr g, s => (fun o => (o.1, s.1, o.2)) <$> coin ((h g s.2).eval H₁)

theorem eval_side₂ (H₁ H₂) (h : ∀ g, σ → Comp Q₁ R₁ (RG g × σ)) (x : (Op R M ⊕ Q) ⊕ G) (s) :
    (S.side₂ H₁ h x s).eval H₂ = both (S.Φ H₁ H₂) (fun g s => (h g s).eval H₁) x s := by
  rcases x with ((I | q) | q) | g
  · simp [side₂, both, opAt]
  · obtain ⟨H', e, hH⟩ := run_readAll (R := R₂) (hash := ask) (h := fun q u => PMF.pure (H₂ q, u))
      (s := ()) (H := H₂) (by simp) (M.D.biUnion S.side).toList
    have e' := congrArg (PMF.map Prod.fst) ((eval_eq_run (H := H₂) _ ()).symm.trans e)
    rw [PMF.map_comp, PMF.pure_map] at e'
    have e'' := (PMF.map_id _).symm.trans e'
    have : q.σ (S.Φ H₁ H') = q.σ (S.Φ H₁ H₂) := q.σ_congr fun x hx =>
      S.dep x _ _ _ _ (fun _ _ => rfl) fun y hy =>
        hH y (Finset.mem_toList.2 (Finset.mem_biUnion.2 ⟨x, hx, hy⟩))
    simp [side₂, both, opAt, e'', PMF.pure_map, this]
  · simp [side₂, both, eval_fixL', S.link_eval, PMF.pure_map]
  · simp [side₂, both]

end Local

namespace Local
variable (S : Local R R₁ R₂) {M : Reg Q}
  [DecidableEq Q] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₁ q)]

theorem evalAt_adv (H₁) (h : ∀ g, σ → Comp Q₁ R₁ (RG g × σ))
    (A : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α) (L) (s : σ) :
    evalAt ((S.adv A L).sim (serveStep h) s) H₁ = Sylvanite.out (unif R₂)
      ((fun o => (o.1, o.2.2)) <$> A.sim (S.side₂ H₁ h) (M.init, s)) L := by
  rw [evalAt_serve, adv, run_map, run_sim, Sylvanite.out, run_map, run_sim]
  simp only [PMF.map_comp]
  rw [← run_map_state' (fun s : Log Q₂ R₂ × Ket M.W × σ => (s.2, s.1))
    (h := compose S.advStep _) _ A (L, M.init, s), PMF.map_comp]
  · rfl
  rintro (((I | q) | q) | g) ⟨L, ψ, s⟩
  · simp [compose, advStep, step, op, side₂, both, opAt, liftL, PMF.map_comp, Function.comp_def]
  · simp [compose, advStep, step, op, side₂, both, opAt, liftL, PMF.map_comp, Function.comp_def,
      PMF.map_bind, PMF.pure_map, query]
    rfl
  · have : ∀ {β} (c : Comp Q₁ R₁ β), (liftL (liftR c : Prog R₁ (S.reg M) Q₁ R₁ β)).run
        (both H₁ fun g s => (h g s).eval H₁) (ψ, s) = (c.eval H₁).map (·, ψ, s) := by
      intro β c
      rw [liftL, liftR, subst_subst, ← eval_eq_run, run_subst]
      simp [both]
    simp [compose, advStep, step, side₂, this, cl, eval_keepL, PMF.map_comp, Function.comp_def]
  · simp [compose, advStep, side₂, both, PMF.map_comp, Function.comp_def]

/-- If the challengers agree, the translated adversary on `H₁` is the adversary on `Φ H₁ H₂` for a lazily sampled
`H₂`. -/
theorem evalAt_adv_eq (H₁) (h : ∀ g, σ → Comp Q R (RG g × σ)) (h₁ : ∀ g, σ → Comp Q₁ R₁ (RG g × σ))
    (A : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α) (L : Log Q₂ R₂) (s : σ)
    (hh : ∀ H₂ g s, (h g s).eval (S.Φ H₁ (L.overlay H₂)) = (h₁ g s).eval H₁) :
    evalAt ((S.adv A L).sim (serveStep h₁) s) H₁ = Sylvanite.out (unif R₂)
      (((den ask (A.sim (serveStep h) s)).subst S.link).subst (fixL' H₁)) L := by
  rw [evalAt_adv]
  refine out_congr_eval fun H₂ => ?_
  rw [eval_fixL', eval_subst_of _ _ _ (S.link_eval H₁ _), eval_den, evalAt_serve, eval_map, eval_sim]
  simp only [eval_side₂, hh]

variable [∀ q, Fintype (R q)] [∀ q, Fintype (R₁ q)]

/-- From any tables. -/
theorem out_adv (h : ∀ g, σ → Comp Q R (RG g × σ)) (h₁ : ∀ g, σ → Comp Q₁ R₁ (RG g × σ))
    (A : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α) (L₁ : Log Q₁ R₁) (L₂ : Log Q₂ R₂) (s : σ)
    (hh : ∀ H₁ H₂ g s, (h g s).eval (S.Φ H₁ (L₂.overlay H₂)) = (h₁ g s).eval H₁) :
    Sylvanite.out (unif R₁) (den ask ((S.adv A L₂).sim (serveStep h₁) s)) L₁ =
      (((den ask (A.sim (serveStep h) s)).subst S.link).run
        (prodH (ro (unif R₁)) (ro (unif R₂))) (L₁, L₂)).map Prod.fst := by
  have := out_congr_eval (L := L₁) (L' := L₁) (c := den ask ((S.adv A L₂).sim (serveStep h₁) s))
    (c' := Prod.fst <$> ((den ask (A.sim (serveStep h) s)).subst S.link).sim
      (keepL (ro (unif R₂))) L₂) fun H₁ => by
    rw [eval_den, S.evalAt_adv_eq _ h h₁ A L₂ s (hh _), eval_map, eval_keepL, Sylvanite.out]
  rw [this, Sylvanite.out, run_map, run_keepL, PMF.map_comp, PMF.map_comp]
  rfl

theorem adv_liftL (c : Prog R M Q R α) (L : Log Q₂ R₂) :
    S.adv (G := G) (RG := RG) (liftL c) L = liftL (S.prog c L) := by
  simp only [adv, prog, liftL, sim_subst, subst_map, subst_sim, sim_ask]; rfl

theorem out_prog (c : Prog R M Q R α) (L₁ : Log Q₁ R₁) (L₂ : Log Q₂ R₂) :
    Sylvanite.out (unif R₁) (den ask (S.prog c L₂)) L₁ =
      (((den ask c).subst S.link).run (prodH (ro (unif R₁)) (ro (unif R₂))) (L₁, L₂)).map
        Prod.fst := by
  have := congrArg (PMF.map Prod.fst) (S.out_adv (G := Empty) (RG := Empty.elim) (σ := Unit)
    (fun g => g.elim) (fun g => g.elim) (liftL c) L₁ L₂ () fun _ _ g => g.elim)
  simpa only [adv_liftL, sim_serve_liftL, den_map, Sylvanite.out, subst_map, run_map, PMF.map_comp,
    Function.comp_def] using this

theorem qrom_prog {L₂} (law : S.Law L₂) (c : Prog R M Q R α) :
    (qrom R M).run c = (qrom R₁ (S.reg M)).run (S.prog c L₂) :=
  (qrom_run _).trans ((law _ _).symm.trans ((S.out_prog c [] L₂).symm.trans (qrom_run _).symm))

end Local
end Sylvanite.Quantum
