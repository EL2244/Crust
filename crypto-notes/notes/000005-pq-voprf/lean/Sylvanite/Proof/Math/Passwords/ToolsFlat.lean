import Sylvanite.Proof.Math.Passwords.ToolsAvg
import Sylvanite.Proof.Math.Final.Basic
/-! Programs of `Effect.model` as classical programs; transfer, conditioning, renaming. -/
open ENNReal MeasureTheory
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Sylvanite.Comp
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {blank : O}
  {G G' P P' σ α β γ : Type} {RG : G → Type} {RG' : G' → Type} {RP : P → Type} {RP' : P' → Type}

/-- Oracle queries pass, the others go to `g`. -/
def pass (g : ∀ q, Comp (X ⊕ G') (SumR (RX O) RG') (RG q)) :
    ∀ q : X ⊕ G, Comp (X ⊕ G') (SumR (RX O) RG') (SumR (RX O) RG q)
  | .inl x => Comp.ask (Q := X ⊕ G') (R := SumR (RX O) RG') (.inl x)
  | .inr q => g q

/-- `c` does not use the effect, and is `c₀` without it. -/
def Plain (c : (ef.model blank).Adv G RG α) (c₀ : Comp (X ⊕ G) (SumR (RX O) RG) α) : Prop :=
  ∀ t, c.sim (ef.lower blank) t = (·, t) <$> c₀

namespace Plain
theorem pure (a : α) : Plain (.pure a : (ef.model blank).Adv G RG α) (.pure a) := fun _ => rfl
theorem call (q : G) : Plain (Model.call q : (ef.model blank).Adv G RG _)
    (Comp.ask (Q := X ⊕ G) (R := SumR (RX O) RG) (.inr q)) := fun _ => rfl
theorem bind {c : (ef.model blank).Adv G RG α} {c₀} (h : Plain c c₀) {f : α → (ef.model blank).Adv G RG β} {f₀}
    (hf : ∀ a, Plain (f a) (f₀ a)) : Plain (c >>= f) (c₀ >>= f₀) := fun t => by
  simp [h t, hf _ t]
theorem map {c : (ef.model blank).Adv G RG α} {c₀} (h : Plain c c₀) (f : α → β) : Plain (f <$> c) (f <$> c₀) :=
  h.bind fun _ => pure _
end Plain

theorem sim_via {g : ∀ q, (ef.model blank).Adv G' RG' (RG q)} {g₀} (h : ∀ q, Plain (g q) (g₀ q))
    (c : (ef.model blank).Adv G RG α) (t) :
    (via g c).sim (ef.lower blank) t = (c.sim (ef.lower blank) t).subst (pass g₀) := by
  rw [via, sim_subst, subst_sim]
  congr 1; funext q t
  rcases q with (e | x) | q
  · exact (bind_pure' _).trans (subst_subst (fun x => Comp.ask (Q := X ⊕ G) (R := SumR (RX O) RG) (.inl x))
      (pass g₀) ((ef.impl e.1 t).subst (masked blank e.2))).symm
  · rfl
  · exact (h q t).trans (by simp [Effect.lower, pass])

theorem flat_via {g : ∀ q, (ef.model blank).Adv G' RG' (RG q)} {g₀} (h : ∀ q, Plain (g q) (g₀ q))
    (c : (ef.model blank).Adv G RG α) : ef.flat blank (via g c) = (ef.flat blank c).subst (pass g₀) := by
  simp [Effect.flat, sim_via h]

@[simp] theorem flat_map (f : α → β) (c : (ef.model blank).Adv G RG α) :
    ef.flat blank (f <$> c) = f <$> ef.flat blank c := by simp [Effect.flat]

theorem ev_eq_eval (ω : Fns O RP) (c : (ef.model blank).Adv P RP α) : ef.ev blank ω c = (ef.flat blank c).eval ω := by
  rw [Effect.flat, eval_map, eval_sim]; rfl

variable [DecidableEq P] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
  [DecidableEq P'] [∀ p, Fintype (RP' p)] [∀ p, Nonempty (RP' p)]

theorem runP_eq_out (c : (ef.model blank).Adv P RP α) : runP (ef.model blank) c = out (unif _) (ef.flat blank c) [] := by
  have h1 : runP (ef.model blank) c = (c.run (prodH (ef.model blank).step (ro (unif RP))) ((ef.t₀, []), [])).map Prod.fst := by
    have : serve (fun p L => Comp.coin (ro (unif RP) p L)) c [] = c.sim (keepL (ro (unif RP))) [] := by
      unfold serve; congr 1; funext q L; rcases q with q | q <;> rfl
    have hi : ∃ s₀ : (ef.model blank).σ, (ef.model blank).init = PMF.pure s₀ ∧ s₀ = (ef.t₀, []) := ⟨_, PMF.pure_map _ _, rfl⟩
    obtain ⟨s₀, hi, hs⟩ := hi
    rw [runP, this, Model.run, hi, PMF.pure_bind, run_map, run_keepL, PMF.map_comp, PMF.map_comp, hs]; rfl
  have h2 := congrArg (PMF.map Prod.fst) (run_ro_split (unif (SumR (RX O) RP)) (ef.flat blank c) [])
  rw [PMF.map_comp] at h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [Effect.flat, run_map, run_sim, PMF.map_comp, PMF.map_comp]
  refine Eq.trans ?_ (congrArg _ (run_map_state' (h := prodH (ef.model blank).step (ro (unif RP)))
    (fun s : (ef.τ × Log X (RX O)) × Log P RP => (s.1.1, s.1.2, s.2)) ?_ c ((ef.t₀, []), [])))
  · rw [PMF.map_comp]; rfl
  rintro ((e | x) | p) ⟨⟨t, L⟩, L'⟩
  · refine Eq.trans ?_ (congrArg _ (run_liftL (ro (unif (RX O))) (ro (unif RP))
      ((ef.impl e.1 t).subst (masked blank e.2)) L L')).symm
    simp only [prodH, Effect.model, Model.extend, rom, PMF.map_comp]; rfl
  · simp only [prodH, Effect.model, Model.extend, rom, PMF.map_comp, compose, Effect.lower, run_map,
      run_ask]; rfl
  · simp only [prodH, PMF.map_comp, compose, Effect.lower, run_map, run_ask]; rfl

theorem runP_alone (c : (ef.model blank).Prog α) : runP (ef.model blank) (alone (RG := RP) c) = (ef.model blank).run c := by
  rw [runP]; congr 1
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query _) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

/-- What holds under all fixed functions holds on average. -/
theorem transfer_sum {ι : Type} (s : Finset ι) {A : ι → Type} {c : (ef.model blank).Adv P RP α} {E : α → Prop}
    {d : ∀ i, (ef.model blank).Adv P RP (A i)} {F : ∀ i, A i → Prop} {ε : ℝ≥0∞}
    (h : ∀ ω, Pr (ef.ev blank ω c) E ≤ ∑ i ∈ s, Pr (ef.ev blank ω (d i)) (F i) + ε) :
    Pr (runP (ef.model blank) c) E ≤ ∑ i ∈ s, Pr (runP (ef.model blank) (d i)) (F i) + ε := by
  simp only [runP_eq_out, ev_eq_eval] at h ⊢
  exact out_transfer s h

theorem transfer₀ {c : (ef.model blank).Adv P RP α} {E} {ε : ℝ≥0∞} (h : ∀ ω, Pr (ef.ev blank ω c) E ≤ ε) :
    Pr (runP (ef.model blank) c) E ≤ ε := by
  simpa using transfer_sum (ι := Empty) ∅ (A := fun _ => α) (d := fun _ => c) (F := fun _ => E)
    (c := c) (E := E) (ε := ε) (by simpa using h)

theorem transfer₁ {c : (ef.model blank).Adv P RP α} {c₁ : (ef.model blank).Adv P RP β} {E E₁} {ε : ℝ≥0∞}
    (h : ∀ ω, Pr (ef.ev blank ω c) E ≤ Pr (ef.ev blank ω c₁) E₁ + ε) :
    Pr (runP (ef.model blank) c) E ≤ Pr (runP (ef.model blank) c₁) E₁ + ε := by
  simpa using transfer_sum (ι := Unit) Finset.univ (A := fun _ => β) (d := fun _ => c₁)
    (F := fun _ => E₁) (c := c) (E := E) (ε := ε) (by simpa using h)

theorem transfer₂ {c : (ef.model blank).Adv P RP α} {c₁ : (ef.model blank).Adv P RP β} {c₂ : (ef.model blank).Adv P RP γ} {E E₁ E₂} {ε : ℝ≥0∞}
    (h : ∀ ω, Pr (ef.ev blank ω c) E ≤ Pr (ef.ev blank ω c₁) E₁ + Pr (ef.ev blank ω c₂) E₂ + ε) :
    Pr (runP (ef.model blank) c) E ≤ Pr (runP (ef.model blank) c₁) E₁ + Pr (runP (ef.model blank) c₂) E₂ + ε := by
  simp only [runP_eq_out, ev_eq_eval, pr_out] at h ⊢
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ (meas_pr_eval _ _)]
  simp

theorem runP_congr {c c' : (ef.model blank).Adv P RP α} (h : ∀ ω, ef.ev blank ω c = ef.ev blank ω c') :
    runP (ef.model blank) c = runP (ef.model blank) c' := by
  simp only [runP_eq_out, ev_eq_eval] at h ⊢
  exact out_congr_eval h

/-- Cells may be renamed, and their values computed from larger uniform ones. -/
theorem reindex {ι : P → P'} (hι : Function.Injective ι) (g : ∀ p, RP' (ι p) → RP p)
    (hg : ∀ p, (unif RP' (ι p)).map (g p) = unif RP p) (c : (ef.model blank).Adv P RP α) :
    runP (ef.model blank) (via (fun p => g p <$> Model.call (ι p)) c) = runP (ef.model blank) c := by
  rw [runP_eq_out, runP_eq_out, flat_via fun p => (Plain.call _).map _,
    ← out_reindex (R := SumR (RX O) RP) (R' := SumR (RX O) RP') (ι := Sum.map id ι)
      (Function.injective_id.sumMap hι) (fun | .inl _ => id | .inr p => g p)
      (by rintro (x | p); exacts [PMF.map_id _, hg p])]
  congr 2; funext q; rcases q with x | p <;> rfl

/-- The left private cells first. -/
def front : X ⊕ (P ⊕ P') → P ⊕ (X ⊕ P')
  | .inl x => .inr (.inl x)
  | .inr (.inl p) => .inl p
  | .inr (.inr p) => .inr (.inr p)

def frontG : ∀ q : X ⊕ (P ⊕ P'),
    SumR RP (SumR (RX O) RP') (front q) → SumR (RX O) (SumR RP RP') q
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr _) => id

/-- The flat program with the left private cells first. -/
noncomputable def flatF (c : (ef.model blank).Adv (P ⊕ P') (SumR RP RP') α) :
    Comp (P ⊕ (X ⊕ P')) (SumR RP (SumR (RX O) RP')) α :=
  (ef.flat blank c).subst fun q => frontG q <$> Comp.ask (front q)

theorem runP_front (c : (ef.model blank).Adv (P ⊕ P') (SumR RP RP') α) : runP (ef.model blank) c = out (unif _) (flatF c) [] := by
  rw [runP_eq_out, flatF, out_reindex]
  · rintro (x | p | p) (y | q | q) <;> simp [front]
  · rintro (x | p | p) <;> exact PMF.map_id _

theorem runP_fix (c : (ef.model blank).Adv (P ⊕ P') (SumR RP RP') α) (F) :
    runP (ef.model blank) (via (fixP F) c) = out (unif _) ((flatF c).subst (fixC F)) [] := by
  rw [runP_eq_out, flat_via (g₀ := fun | .inl p => .pure (F p) | .inr p => Comp.ask (Q := X ⊕ P') (R := SumR (RX O) RP') (.inr p))
    (by rintro (p | p); exacts [.pure _, .call _]), flatF, subst_subst]
  congr 2; funext q; rcases q with x | p | p <;> rfl

theorem pr_fix (c : (ef.model blank).Adv (P ⊕ P') (SumR RP RP') α) (E) :
    Pr (runP (ef.model blank) c) E = ∫⁻ F, Pr (runP (ef.model blank) (via (fixP F) c)) E ∂fnLaw RP := by
  simp only [runP_fix, runP_front c, pr_out_fix]

/-- Conditioning on a part of the private function. -/
theorem fix_le {c : (ef.model blank).Adv (P ⊕ P') (SumR RP RP') α} {c₁ : (ef.model blank).Adv (P ⊕ P') (SumR RP RP') β} {E E₁}
    {ε : ℝ≥0∞} (h : ∀ F, Pr (runP (ef.model blank) (via (fixP F) c)) E ≤ Pr (runP (ef.model blank) (via (fixP F) c₁)) E₁ + ε) :
    Pr (runP (ef.model blank) c) E ≤ Pr (runP (ef.model blank) c₁) E₁ + ε := by
  rw [pr_fix c, pr_fix c₁]
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_add_right _ measurable_const]; simp

theorem eager [Fintype P] (c : (ef.model blank).Adv (P ⊕ P') (SumR RP RP') α) :
    runP (ef.model blank) c = (PMF.uniformOfFintype (∀ p, RP p)).bind fun F => runP (ef.model blank) (via (fixP F) c) := by
  simp only [runP_fix, runP_front c, out_eager]

end Sylvanite.Pw
