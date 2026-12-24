import Sylvanite.Proof.Math.Uc.QMixTwoDefs
import Sylvanite.Proof.Math.Quantum.ClaimTools
/-! Programmed entries on a composed oracle, as programmed entries on its first part. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Unp
open Quantum Privacy
open Sylvanite.Comp hiding pure
variable {Q Q₁ Q₂ G σ α : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RG : G → Type}
  [DecidableEq Q] [DecidableEq Q₁] [DecidableEq Q₂] {M : Reg Q}

theorem eval_onPatch (P : Log Q R) (c : Comp Q R α) (H) :
    (onPatch P c).eval H = c.eval (P.overlay H) :=
  eval_subst_of _ _ _ (fun q => by cases e : P.get q <;> simp [Log.overlay, e]) c

/-- One step of `patched` on a function. -/
noncomputable def patchedAt (H : ∀ q, R q) (b : G → Bool)
    (h : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)) :
    ∀ x : Op R M ⊕ G, (Log Q R × σ) × Ket M.W → PMF (SumR OpR RG x × ((Log Q R × σ) × Ket M.W))
  | .inl o, s => (opAt (s.1.1.overlay H) o s.2).map fun r => (r.1, s.1, r.2)
  | .inr g, s => ((h g s.1.2).eval (if b g then H else s.1.1.overlay H)).map fun o =>
      (o.1.1, (o.2 ++ s.1.1, o.1.2), s.2)

variable [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem evalAt_patched (H) (b : G → Bool) (h : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R))
    (c : Comp (Op R M ⊕ G) (SumR OpR RG) α) (s) :
    evalAt (c.sim (patched b h) s) H =
      (c.run (patchedAt H b h) (s, M.init)).map fun o => (o.1, o.2.1) := by
  rw [evalAt, run_sim, PMF.map_comp,
    ← run_map_state' (fun s : (Log Q R × σ) × Ket M.W × Unit => (s.1, s.2.1))
    (h := compose (patched b h) _) _ c (s, M.init, ()), PMF.map_comp]
  · rfl
  rintro ((I | q) | g) ⟨s, ψ, u⟩
  · simp [compose, patched, stepAt, patchedAt, opAt, PMF.map_comp, Function.comp_def]
  · simp [compose, patched, stepAt, patchedAt, opAt, PMF.pure_map, overQuery]
    rfl
  · simp only [compose, patched, patchedAt, run_map, run_stepAt_liftR, eval_eq_run, PMF.map_comp,
      Function.comp_def]
    split_ifs
    · rfl
    · rw [eval_onPatch]

variable (S : Local R R₁ R₂) [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]
  [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

/-- The queries, when the second part is `H₂`. -/
def raiseOps (H₂ : ∀ q, R₂ q) (c : Comp (Op R M ⊕ G) (SumR OpR RG) α) :
    Comp (Op R₁ (S.reg M) ⊕ G) (SumR OpR RG) α :=
  c.subst fun
    | .inl (.act I) => ask (Q := Op R₁ (S.reg M) ⊕ G) (R := SumR OpR RG) (.inl (.act I))
    | .inl (.query q) =>
      ask (Q := Op R₁ (S.reg M) ⊕ G) (R := SumR OpR RG) (.inl (.query (S.query q H₂)))
    | .inr g => ask (Q := Op R₁ (S.reg M) ⊕ G) (R := SumR OpR RG) (.inr g)

theorem raiseOps_cost (H₂) {c : Comp (Op R M ⊕ G) (SumR OpR RG) α} {a n} {w : G → ℕ}
    (h : c.Cost (weight a w) n) : (raiseOps S H₂ c).Cost (weight a w) n :=
  Cost.subst (by rintro ((I | q) | g) <;> exact Cost.ask _) h

/-- `low` turns entries of the first part into entries of the whole. -/
structure Lowers (H₂ : ∀ q, R₂ q) (low : Log Q₁ R₁ → Log Q R) : Prop where
  nil : low [] = []
  append : ∀ E E', low (E ++ E') = low E ++ low E'
  overlay : ∀ E H₁, (low E).overlay (S.Φ H₁ H₂) = S.Φ (E.overlay H₁) H₂

variable {S} {H₂ : ∀ q, R₂ q} {low : Log Q₁ R₁ → Log Q R}
  {h : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)} {h₁ : ∀ g, σ → Comp Q₁ R₁ ((RG g × σ) × Log Q₁ R₁)}

theorem evalAt_lower (hl : Lowers S H₂ low)
    (hh : ∀ g s H₁, (h g s).eval (S.Φ H₁ H₂) = ((h₁ g s).eval H₁).map (Prod.map id low))
    (b : G → Bool) (c : Comp (Op R M ⊕ G) (SumR OpR RG) α) (s : σ) (H₁) :
    evalAt (Prod.fst <$> c.sim (patched b h) ([], s)) (S.Φ H₁ H₂) =
      evalAt (Prod.fst <$> (raiseOps S H₂ c).sim (patched b h₁) ([], s)) H₁ := by
  have m : ∀ {Q} {R : Q → Type} [DecidableEq Q] {M : Reg Q} {β γ} (f : β → γ) (c : Prog R M Q R β) H,
      evalAt (f <$> c) H = (evalAt c H).map f := fun f c H => by
    simp [evalAt, PMF.map_comp, Function.comp_def]
  rw [m, m, evalAt_patched, evalAt_patched, raiseOps, run_subst, PMF.map_comp, PMF.map_comp,
    ← hl.nil, ← run_map_state' (fun s : (Log Q₁ R₁ × σ) × Ket M.W => ((low s.1.1, s.1.2), s.2))
      (h' := patchedAt (S.Φ H₁ H₂) b h) _ c (([], s), M.init), PMF.map_comp]
  · rfl
  rintro ((I | q) | g) ⟨⟨E, s⟩, ψ⟩
  · simp [patchedAt, opAt, PMF.map_comp, Function.comp_def]
  · simp [patchedAt, opAt, PMF.pure_map, hl.overlay, Local.query]
  · simp only [run_ask, patchedAt, hl.overlay, PMF.map_comp, Function.comp_def]
    split_ifs <;> simp [hh, PMF.map_comp, Function.comp_def, hl.append]

variable (S) in
/-- Closeness for every value of the second part is closeness. -/
theorem close_of_local (law : S.Law) {c c' : Prog R M Q R α} {M₁ : Reg Q₁}
    {d d' : (∀ q, R₂ q) → Prog R₁ M₁ Q₁ R₁ α} {ε : ℝ≥0∞}
    (e : ∀ H₁ H₂, evalAt c (S.Φ H₁ H₂) = evalAt (d H₂) H₁)
    (e' : ∀ H₁ H₂, evalAt c' (S.Φ H₁ H₂) = evalAt (d' H₂) H₁)
    (hc : ∀ H₂, Close ε ((qrom R₁ M₁).run (d H₂)) ((qrom R₁ M₁).run (d' H₂))) :
    Close ε ((qrom R M).run c) ((qrom R M).run c') := by
  have mean : ∀ (c : Prog R M Q R α) (d : (∀ q, R₂ q) → Prog R₁ M₁ Q₁ R₁ α),
      (∀ H₁ H₂, evalAt c (S.Φ H₁ H₂) = evalAt (d H₂) H₁) → ∀ E : α → Prop,
      Mean (fun H₂ => Pr ((qrom R₁ M₁).run (d H₂)) E) (Pr ((qrom R M).run c) E) := by
    intro c d e E
    rw [qrom_run c, ← law]
    let x := (den ask c).subst S.link
    have e1 : (x.run (prodH (ro (unif R₁)) (ro (unif R₂))) ([], [])).map Prod.fst =
        Sylvanite.out (unif R₂) (Prod.fst <$> x.sim (keepR (ro (unif R₁))) []) [] := by
      rw [Sylvanite.out, run_map, run_keepR, PMF.map_comp, PMF.map_comp]; rfl
    rw [e1]
    refine (mean_pr_out _ E).congr fun H₂ => ?_
    have e2 : (Prod.fst <$> x.sim (keepR (ro (unif R₁))) []).eval H₂ =
        Sylvanite.out (unif R₁) (x.subst (Local.fixR' H₂)) [] := by
      generalize x = y
      rw [eval_map, eval_sim, Sylvanite.out, run_subst]
      congr 2
      funext q L
      rcases q with q | q <;> simp [keepR, Local.fixR', PMF.pure_map]
    rw [e2]
    refine congrArg (Pr · E) (Eq.trans (out_congr_eval fun H₁ => ?_) (qrom_run (d H₂)).symm)
    rw [Log.overlay_nil, Local.eval_fixR', eval_subst_of _ _ _ (S.link_eval H₁ _), eval_den, eval_den, e]
  exact fun E => ⟨(mean c d e E).le_add (mean c' d' e' E) fun H₂ => (hc H₂ E).1,
    (mean c' d' e' E).le_add (mean c d e E) fun H₂ => (hc H₂ E).2⟩

/-- The same for two ways to run the calls of one program. -/
theorem patched_close (law : S.Law) {low : (∀ q, R₂ q) → Log Q₁ R₁ → Log Q R}
    (hl : ∀ H₂, Lowers S H₂ (low H₂)) {h h' : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)}
    {h₁ h₁' : (∀ q, R₂ q) → ∀ g, σ → Comp Q₁ R₁ ((RG g × σ) × Log Q₁ R₁)}
    (hh : ∀ H₂ g s H₁, (h g s).eval (S.Φ H₁ H₂) = ((h₁ H₂ g s).eval H₁).map (Prod.map id (low H₂)))
    (hh' : ∀ H₂ g s H₁, (h' g s).eval (S.Φ H₁ H₂) = ((h₁' H₂ g s).eval H₁).map (Prod.map id (low H₂)))
    {b b' : G → Bool} {c : Comp (Op R M ⊕ G) (SumR OpR RG) α} {s : σ} {ε : ℝ≥0∞}
    (hc : ∀ H₂, Close ε (patchedLaw b (h₁ H₂) (raiseOps S H₂ c) s)
      (patchedLaw b' (h₁' H₂) (raiseOps S H₂ c) s)) :
    Close ε (patchedLaw b h c s) (patchedLaw b' h' c s) :=
  close_of_local S law (fun H₁ H₂ => evalAt_lower (hl H₂) (hh H₂) b c s H₁)
    (fun H₁ H₂ => evalAt_lower (hl H₂) (hh' H₂) b' c s H₁) hc

end Sylvanite.Final.Uc.Unp
