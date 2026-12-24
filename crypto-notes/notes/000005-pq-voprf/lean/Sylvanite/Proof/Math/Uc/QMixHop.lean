import Sylvanite.Proof.Math.Uc.QMixWorld
import Sylvanite.Proof.Math.Quantum.PrfGateAt
/-! A hop between the two worlds extends to programs with a further oracle. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp Final Final.Uc Privacy
variable {Ω Ω' C N P A σ α : Type} {RΩ : Ω → Type} {R' : Ω' → Type} {RC : C → Type} {RP : P → Type}
  [DecidableEq Ω] [DecidableEq Ω'] [DecidableEq P] [∀ c, Fintype (RΩ c)] [∀ c, Nonempty (RΩ c)]
  [∀ c, Fintype (R' c)] [∀ c, Nonempty (R' c)] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
attribute [local instance] sumFin sumNe

/-- The handler of `evalAt`. -/
noncomputable abbrev hAt {M : Reg Ω} (H : ∀ q, RΩ q) :
    ∀ x : Op RΩ M ⊕ Ω, Ket M.W × Unit → PMF (SumR OpR RΩ x × (Ket M.W × Unit)) :=
  stepAt (fun _ : Unit => H) fun q u => PMF.pure (H q, u)

theorem run_liftR_hAt {M : Reg Ω} {β} (H : ∀ q, RΩ q) (p : Comp Ω RΩ β) (s) :
    (liftR p : Prog RΩ M Ω RΩ β).run (hAt H) s = (p.eval H).map (·, s) := by
  obtain ⟨ψ, u⟩ := s
  rw [run_stepAt_liftR, eval_eq_run, PMF.map_comp]; rfl

theorem eval_liftL' {β} (H : ∀ q, RΩ q) (H' : ∀ p, RP p) (c : Comp Ω RΩ β) :
    (liftL c : Comp (Ω ⊕ P) (SumR RΩ RP) β).eval (joinH H H') = c.eval H :=
  eval_subst_of _ _ _ (fun _ => rfl) c

/-- A law on two oracles is the mean over the second. -/
theorem mean_second {M : Reg (Ω ⊕ P)} {M₀ : Reg Ω} {c : Prog (SumR RΩ RP) M (Ω ⊕ P) (SumR RΩ RP) α}
    {c₀ : (∀ p, RP p) → Prog RΩ M₀ Ω RΩ α} (h : ∀ H H', evalAt c (joinH H H') = evalAt (c₀ H') H)
    {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    Mean (fun H' => Ex ((qrom RΩ M₀).run (c₀ H')) g) (Ex ((qrom (SumR RΩ RP) M).run c) g) := by
  have e : ∀ d : Comp (Ω ⊕ P) (SumR RΩ RP) α, Sylvanite.out (unif (SumR RΩ RP)) d [] =
      Sylvanite.out (unif RP) (Prod.fst <$> d.sim (keepR (ro (unif RΩ))) []) [] := fun d => by
    have := congrArg (PMF.map Prod.fst) (run_ro_split (unif (SumR RΩ RP)) d [])
    rw [PMF.map_comp] at this
    rw [Sylvanite.out, Sylvanite.out, run_map, run_keepR, PMF.map_comp, PMF.map_comp]
    exact this
  rw [qrom_run, e]
  refine (mean_out _ hg []).congr fun H' => congrArg (Ex · g) ?_
  let k : ∀ q : Ω ⊕ P, Comp Ω RΩ (SumR RΩ RP q) := fun | .inl q => ask q | .inr p => .pure (H' p)
  have : (Prod.fst <$> (den ask c).sim (keepR (ro (unif RΩ))) []).eval H' =
      Sylvanite.out (unif RΩ) ((den ask c).subst k) [] := by
    rw [eval_map, eval_sim, Sylvanite.out, run_subst]
    congr 2; funext q L; cases q <;> simp [keepR, k, PMF.pure_map]
  rw [Log.overlay_nil, this, qrom_run]
  refine out_congr_eval fun H => ?_
  rw [Log.overlay_nil, eval_subst_of (H := joinH H H') H _ (by rintro (q | q) <;> rfl), eval_den, eval_den, h]

variable {M : Reg (Ω ⊕ P)}

/-- The further oracle replaced by the function `H`. -/
noncomputable def bake (H : ∀ p, RP p) : ∀ x : Op (SumR RΩ RP) M ⊕ ((C ⊕ N) ⊕ P),
    Prog RΩ M.left (C ⊕ N) (ROut RC N A) (SumR OpR (SumR (ROut RC N A) RP) x)
  | .inl (.act I) => ask (Q := Op RΩ M.left ⊕ _) (R := SumR OpR (ROut RC N A)) (.inl (.act I))
  | .inl (.query q) =>
    ask (Q := Op RΩ M.left ⊕ _) (R := SumR OpR (ROut RC N A)) (.inl (.query q.first)) >>= fun _ => (fun _ => ()) <$>
    ask (Q := Op RΩ M.left ⊕ _) (R := SumR OpR (ROut RC N A)) (.inl (.act (Instr.perm (q.second H))))
  | .inr (.inl x) => ask (Q := Op RΩ M.left ⊕ _) (R := SumR OpR (ROut RC N A)) (.inr x)
  | .inr (.inr p) => .pure (H p)

theorem Query.split (q : Query (SumR RΩ RP) M) (H H') :
    (q.first.σ H).trans (q.second H') = q.σ (joinH H H') := Equiv.ext fun w => by
  simp only [Equiv.trans_apply, Query.first, Query.second]
  rw [q.onB_apply, q.at_onB, q.onB_apply]
  rcases e : q.at' w with _ | c | c <;> simp [onRight] <;>
    exact q.reads _ _ _ fun x hx => by cases e.symm.trans hx <;> rfl

theorem Ket.perm_perm {W} [Fintype W] (ψ : Ket W) (e e' : Equiv.Perm W) :
    (ψ.perm e).perm e' = ψ.perm (e.trans e') := rfl

theorem bake_one (one : ∀ x : C ⊕ N, σ → Comp Ω RΩ (ROut RC N A x × σ)) (s₀)
    (c : Prog (SumR RΩ RP) M ((C ⊕ N) ⊕ P) (SumR (ROut RC N A) RP) α) (H H') :
    evalAt (Prod.fst <$> c.sim (onCalls (oneP one)) s₀) (joinH H H') =
      evalAt (M := M.left) (Prod.fst <$> (c.subst (bake H')).sim (onCalls one) s₀) H := by
  rw [evalAt, evalAt, run_map, run_map, run_sim, run_sim, run_subst]
  congr 4
  funext x s
  rcases x with (I | q) | x | p
  · simp [bake, compose, onCalls, stepAt, opAt]
  · simp [bake, compose, onCalls, stepAt, opAt, PMF.pure_map, born_perm, Ket.perm_perm]
    erw [Query.split, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  · simp only [bake, run_ask, compose, onCalls, oneP, run_liftR_hAt, eval_liftL']
  · simp only [bake, compose, onCalls, oneP, run_liftR_hAt, eval_map, eval_ask, PMF.pure_map]; rfl

variable (Ψ : Phys RΩ R' M.left C RC Ω' R') (out : N → Ψ.σ → Comp Ω' R' (Option A))

theorem run_lift {β} (c : Prog R' Ψ.reg Ω' R' β) (H H') (s) :
    (Ψ.lift (RP := RP) (RG := RP) c).run (hAt (M := Ψ.wide) (joinH H H')) s = c.run (hAt H) s := by
  rw [Phys.lift, run_subst]
  congr 1; funext x s
  rcases x with (I | q) | x <;> exact run_ask ..

theorem perm_onLeft {W Z W' : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z] [Fintype W']
    [DecidableEq W'] (e : W' ≃ W × Z) (σ : Equiv.Perm W) : (Instr.perm σ).onLeft e =
      Instr.perm ((e.trans (σ.prodCongr (.refl _))).trans e.symm) := by
  simp only [Instr.onLeft, Instr.perm]
  congr 1; funext _; ext v w
  simp [onLeft, Equiv.eq_symm_apply, Prod.ext_iff, ite_and]
  split_ifs <;> rfl

theorem bake_two (c : Prog (SumR RΩ RP) M ((C ⊕ N) ⊕ P) (SumR (ROut RC N A) RP) α) (H H') :
    evalAt (Prod.fst <$> c.sim (twoP Ψ out) Ψ.init) (joinH H H') =
      evalAt (Prod.fst <$> (c.subst (bake H')).sim (twoG Ψ out) Ψ.init) H := by
  rw [evalAt, evalAt, run_map, run_map, run_sim, run_sim, run_subst]
  congr 4
  funext x s
  rcases x with (I | q) | (x | n) | p
  · simp only [bake, run_ask]; rfl
  · simp only [bake, compose, twoP, twoG, Phys.step, Phys.beside, run_map, run_bind, run_ask,
      PMF.bind_map]
    erw [run_map, run_bind, run_lift, PMF.map_comp, PMF.map_bind]
    congr 1; funext o
    simp only [Function.comp_def]
    erw [run_map, run_map, run_ask, run_ask]
    have b : (((Instr.perm (q.second H')).onLeft Ψ.e).born o.2.1).map Prod.snd =
        PMF.pure (o.2.1.perm ((Ψ.rest q).σ (joinH H H'))) := by
      erw [perm_onLeft, born_perm, PMF.pure_map]; rfl
    have := congrArg (PMF.map fun ψ => ((), o.1, ψ, o.2.2)) b
    simp only [stepAt, opAt]
    erw [PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.pure_map]
    erw [PMF.map_comp, PMF.pure_map] at this
    exact this.symm
  · simp only [bake, run_ask, compose, twoP, twoG, Phys.step, Phys.beside]
    erw [run_lift]
  · simp only [bake, run_ask, compose, twoP, twoG, run_map, run_liftR_hAt, eval_liftL']
  · simp [bake, compose, twoP, Phys.step, Phys.beside, stepAt, PMF.pure_map, joinH]

theorem cost_bake {a n} {w : C ⊕ N → ℕ} {c : Prog (SumR RΩ RP) M ((C ⊕ N) ⊕ P) (SumR (ROut RC N A) RP) α}
    (h : c.Cost (weight a (Sum.elim w fun _ => 0)) n) (H) : (c.subst (bake H)).Cost (weight a w) n := by
  refine Cost.subst ?_ h
  rintro ((I | q) | x | p)
  exacts [Cost.ask _, (Cost.ask _).bind (m := 0) fun _ => (Cost.ask _).map _, Cost.ask _, .pure _ _]

end Sylvanite.Quantum
