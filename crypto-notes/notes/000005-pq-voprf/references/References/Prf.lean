import Sylvanite.Spec.Games
import References.Oracle
import VCVio.CryptoFoundations.PRF
/-! `prfAdv` against VCVio's experiments for a PRF. VCVio gives the function and the random function one range. Here the random function has
values in the roots of unity, and the PRF has the value zero as well, so the two experiments are taken at their own ranges. -/
open OracleComp OracleSpec Sylvanite PRFScheme
namespace References.Prf
open Oracle
variable {D M F α : Type}

/-- The adversary `A`, when the answers of its function come through `c`. -/
def through (c : M → F) (A : OracleComp (PRFOracleSpec D F) α) : OracleComp (PRFOracleSpec D M) α :=
  simulateQ (spec := PRFOracleSpec D F) (r := OracleComp (PRFOracleSpec D M)) (fun
    | .inl n => liftM ((PRFOracleSpec D M).query (.inl n))
    | .inr d => c <$> functionQuery d) A

theorem real_eq (prf : PRFScheme α D F) (k : α) (A : PRFAdversary D F) :
    lawOf (simulateQ (prf.prfRealQueryImpl k) A) = (toComp (R := fun _ => F) A).eval (prf.eval k) := by
  induction A using OracleComp.inductionOn with
  | pure a => simp [toComp_pure, Comp.eval]
  | query_bind t f ih =>
    rcases t with n | d
    · erw [toComp_inl, simulateQ_bind, simulateQ_spec_query]
      simp only [lawOf, liftM_bind, Comp.eval] at ih ⊢
      refine congrArg₂ PMF.bind ?_ (funext ih)
      ext x; erw [← pr_law, show prf.prfRealQueryImpl k (.inl n) = liftM (unifSpec.query n) from rfl]; simp
    · erw [toComp_inr, simulateQ_bind, simulateQ_spec_query, prfRealQueryImpl_apply_inr, pure_bind, ih]; rfl

theorem eval_through (c : M → F) (g : D → M) (A : OracleComp (PRFOracleSpec D F) α) :
    (toComp (R := fun _ => M) (through c A)).eval g = (toComp (R := fun _ => F) A).eval fun d => c (g d) := by
  induction A using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t f ih =>
    rcases t with n | d
    · exact congrArg (PMF.bind _) (funext ih)
    · exact ih _

variable [DecidableEq D] [Fintype D] [Fintype M] [Nonempty M]

/-- The table `L` laid over `g`. -/
def atop (L : Log D fun _ => M) (g : D → M) (d : D) : M := (L.get d).getD (g d)

theorem bind_update (d : D) (ψ : (D → M) → PMF α) :
    ((PMF.uniformOfFintype M).bind fun u => (PMF.uniformOfFintype (D → M)).bind fun g => ψ (Function.update g d u)) =
      (PMF.uniformOfFintype (D → M)).bind ψ := by
  let e : M × (D → M) ≃ M × (D → M) :=
    ⟨fun p => (p.2 d, Function.update p.2 d p.1), fun p => (p.2 d, Function.update p.2 d p.1), fun p => by simp, fun p => by simp⟩
  ext x
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, ← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod (f := fun u g => _), ← e.tsum_eq, ENNReal.tsum_prod']
  simp [e, ← Finset.mul_sum]
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

-- The lazy oracle is a function drawn at the start.
theorem lazy_eq (c : Comp D (fun _ => M) α) (L : Log D fun _ => M) :
    (c.run (ro (unif _)) L).map Prod.fst = (PMF.uniformOfFintype (D → M)).bind fun g => c.eval (atop L g) := by
  induction c generalizing L with
  | pure a => simp [Comp.run, Comp.eval, PMF.pure_map]
  | sample p k ih => simp only [Comp.run, Comp.eval, PMF.map_bind, ih]; exact PMF.bind_comm ..
  | query d k ih =>
    simp only [Comp.run, Comp.eval, PMF.map_bind, ih, ro]
    cases h : L.get d with
    | some r => simp [atop, h]
    | none =>
      rw [← bind_update d fun g => (k (atop L g d)).eval (atop L g)]
      simp only [PMF.bind_map, Function.comp_def]
      congr; funext u; congr; funext g
      have : atop (⟨d, u⟩ :: L) g = atop L (Function.update g d u) := funext fun x => by
        by_cases e : x = d
        · subst e; simp [atop, h]; simp [Log.get]
        · rw [atop, atop, Function.update_of_ne e]; congr 1; exact List.dlookup_cons_ne L ⟨d, u⟩ e
      rw [this]; simp [atop, h]

/-- For every adversary of VCVio, `prfAdv` is the distance between its real experiment for `a ↦ χ(k + a)` and its ideal experiment over the roots of unity. -/
theorem prf_eq (P : Params) [SampleableType P.Mu] (A : PRFAdversary P.F P.F) :
    (prfAdv P (toComp (R := fun _ => P.F) A)).toReal =
      (prfRealExp ⟨anyOf P.F, fun k a => P.chi (k + a)⟩ A).boolDistAdvantage (prfIdealExp (through (M := P.Mu) Subtype.val A)) := by
  refine adv_eq _ _ _ _ ?_ ?_
  · rw [pr_law, prfRealExp, lawOf, liftM_bind]
    exact congrArg (· true) (congrArg₂ PMF.bind (law_uniform P.F) (funext fun k => real_eq _ k A))
  · erw [pr_law, prfIdealExp, StateT.run'_eq, law_map, ro_agrees (R := fun _ => P.Mu) _ [], PMF.map_comp, lazy_eq]
    exact congrArg (· true) (congrArg (PMF.bind _) (funext fun g => eval_through _ g A))

end References.Prf
