import Sylvanite.Proof.Math.Quantum.LocalInst
import Sylvanite.Proof.Math.Quantum.SearchLaw
/-! Conditioning on part of the oracle. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp Final Privacy
variable {Q Q₁ Q₂ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {α β : Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}

theorem mean_pr (c : Prog R M Q R α) (E : α → Prop) :
    Mean (fun H => Pr (evalAt c H) E) (Pr ((qrom R M).run c) E) := by
  classical
  simp only [pr_eq_ex]
  exact mean_qrom c fun a => by split_ifs <;> simp

theorem mean_pr_out (c : Comp Q R α) (E : α → Prop) :
    Mean (fun H => Pr (c.eval H) E) (Pr (Sylvanite.out (unif R) c []) E) := by
  classical
  simp only [pr_eq_ex]
  exact mean_out c (fun a => by split_ifs <;> simp) []

theorem evalAt_bind_liftR (c : Prog R M Q R α) (j : α → Comp Q R β) (H) :
    evalAt (c >>= fun a => liftR (j a)) H = (evalAt c H).bind fun a => (j a).eval H := by
  simp only [evalAt, run_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
  congr 1; funext ⟨a, ψ, u⟩
  rw [run_stepAt_liftR, eval_eq_run, PMF.map_comp, PMF.map_comp]; exact PMF.map_id _

theorem eval_readAll (l : List Q) (H : ∀ q, R q) :
    ∃ H', (readAll ask l).eval H = PMF.pure H' ∧ ∀ q ∈ l, H' q = H q := by
  induction l with
  | nil => exact ⟨_, rfl, by simp⟩
  | cons q l ih =>
    obtain ⟨H', e, h⟩ := ih
    refine ⟨Function.update H' q (H q), by simp [readAll, e], fun x hx => ?_⟩
    by_cases ex : x = q
    · subst ex; simp
    · rw [Function.update_of_ne ex]; exact h x ((List.mem_cons.1 hx).resolve_left ex)

theorem evalLog_readAll {l : List Q} {L : Log Q R} {H'} (h : L.evalLog (readAll ask l) = some H') :
    ∀ q ∈ l, L.get q = some (H' q) := by
  induction l generalizing H' with
  | nil => simp
  | cons q l ih =>
    simp only [readAll, Log.evalLog_bind, Log.evalLog_ask, Option.bind_eq_some_iff, pure_def, Log.evalLog_pure,
      Option.some.injEq] at h
    obtain ⟨r, hr, G, hG, rfl⟩ := h
    intro x hx
    by_cases ex : x = q
    · subst ex; simpa using hr
    · rw [Function.update_of_ne ex]; exact ih hG x ((List.mem_cons.1 hx).resolve_left ex)

theorem readAll_det (l : List Q) : (readAll (R := R) ask l).Det := by
  induction l with
  | nil => exact .pure _
  | cons q l ih => exact (Det.ask q).bind fun _ => ih.bind fun _ => .pure _

theorem readAll_qbound (l : List Q) : (readAll (R := R) ask l).QBound l.length := by
  induction l with
  | nil => exact .pure _ _
  | cons q l ih =>
    exact (Cost.ask q).bind' (fun _ => ih.bind (m := 0) fun _ => .pure _ _) (by simp [add_comm])

/-- Under a fixed `H`, a coin-free judge that decides `E` accepts with the probability of `E`. -/
theorem pr_judge (c : Prog R M Q R α) {j : α → Comp Q R Bool} {H} {E : α → Prop}
    (h : ∀ a, ∃ b, (j a).eval H = PMF.pure b ∧ (b = true ↔ E a)) :
    Pr (evalAt (c >>= fun a => liftR (j a)) H) (· = true) = Pr (evalAt c H) E := by
  classical
  rw [evalAt_bind_liftR, pr_bind_ex, pr_eq_ex]
  refine ex_congr _ fun a _ => ?_
  obtain ⟨b, e, hb⟩ := h a
  rw [e, Pr_pure]; simp only [hb]

namespace Local
variable [DecidableEq Q₁] [DecidableEq Q₂] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]
  [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] (S : Local R R₁ R₂)

/-- Answers the right queries from `H₂`. -/
def fixR' (H₂ : ∀ q, R₂ q) : ∀ q : Q₁ ⊕ Q₂, Comp Q₁ R₁ (SumR R₁ R₂ q)
  | .inl q => ask q
  | .inr q => .pure (H₂ q)

/-- The program when the right function is `H₂`. -/
noncomputable def fixed (H₂ : ∀ q, R₂ q) (c : Prog R M Q R α) : Prog R₁ (S.reg M) Q₁ R₁ α :=
  c.subst fun
    | .inl (.act I) => ask (Q := Op R₁ (S.reg M) ⊕ Q₁) (R := SumR OpR R₁) (.inl (.act I))
    | .inl (.query q) =>
      ask (Q := Op R₁ (S.reg M) ⊕ Q₁) (R := SumR OpR R₁) (.inl (.query (S.query q H₂)))
    | .inr q => liftR ((S.link q).subst (fixR' H₂))

theorem eval_fixR' (H₁ : ∀ q, R₁ q) (H₂ : ∀ q, R₂ q) (c : Comp (Q₁ ⊕ Q₂) (SumR R₁ R₂) α) :
    (c.subst (fixR' H₂)).eval H₁ = c.eval (joinH H₁ H₂) :=
  eval_subst_of _ _ _ (by rintro (q | q) <;> rfl) c

theorem evalAt_fixed (H₁ H₂) (c : Prog R M Q R α) :
    evalAt (S.fixed H₂ c) H₁ = evalAt c (S.Φ H₁ H₂) := by
  rw [evalAt, evalAt, fixed, run_subst]
  congr 2
  funext x s
  rcases x with (I | q) | q
  · exact run_ask ..
  · exact run_ask ..
  · obtain ⟨ψ, u⟩ := s
    rw [run_stepAt_liftR, eval_eq_run, eval_fixR', S.link_eval]
    simp [stepAt, PMF.pure_map]

theorem fixed_cost (H₂) {c : Prog R M Q R α} {n} (h : c.Cost (weight 1 fun _ => 1) n) :
    (S.fixed H₂ c).Cost (weight 1 fun _ => 1) n := by
  refine Cost.subst ?_ h
  rintro ((I | q) | q)
  · exact Cost.ask _
  · exact Cost.ask _
  · refine Cost.liftR (Cost.subst ?_ (S.link_cost q))
    rintro (q | q)
    exacts [Cost.ask _, .pure _ _]

theorem fixed_cost' (H₂) {w : Q → ℕ} (hw : ∀ q, (S.link q).Cost (Sum.elim (fun _ => 1) fun _ => 0) (w q))
    {c : Prog R M Q R α} {n} (h : c.Cost (weight 1 w) n) :
    (S.fixed H₂ c).Cost (weight 1 fun _ => 1) n := by
  refine Cost.subst ?_ h
  rintro ((I | q) | q)
  · exact Cost.ask _
  · exact Cost.ask _
  · refine Cost.liftR (Cost.subst ?_ (hw q))
    rintro (q | q)
    exacts [Cost.ask _, .pure _ _]

/-- A bound for every value of the right function is a bound. -/
theorem fix_le (law : S.Law) (c : Prog R M Q R α) (E : α → Prop) {ε : ℝ≥0∞}
    (h : ∀ H₂, Pr ((qrom R₁ (S.reg M)).run (S.fixed H₂ c)) E ≤ ε) :
    Pr ((qrom R M).run c) E ≤ ε := by
  rw [qrom_run, ← law]
  let d := (den ask c).subst S.link
  have e : (d.run (prodH (ro (unif R₁)) (ro (unif R₂))) ([], [])).map Prod.fst =
      Sylvanite.out (unif R₂) (Prod.fst <$> d.sim (keepR (ro (unif R₁))) []) [] := by
    rw [Sylvanite.out, run_map, run_keepR, PMF.map_comp, PMF.map_comp]; rfl
  rw [e]
  refine (mean_pr_out _ E).le_const fun H₂ => le_of_eq_of_le ?_ (h H₂)
  have e2 : ∀ d : Comp (Q₁ ⊕ Q₂) (SumR R₁ R₂) α, (Prod.fst <$> d.sim (keepR (ro (unif R₁))) []).eval H₂ =
      Sylvanite.out (unif R₁) (d.subst (fixR' H₂)) [] := by
    intro d
    rw [eval_map, eval_sim, Sylvanite.out, run_subst]
    congr 2
    funext q L
    rcases q with q | q <;> simp [keepR, fixR', PMF.pure_map]
  rw [e2]
  refine congrArg (Pr · E) (Eq.trans (out_congr_eval fun H₁ => ?_) (qrom_run _).symm)
  rw [Log.overlay_nil, eval_fixR', eval_subst_of _ _ _ (S.link_eval H₁ _), eval_den, eval_den,
    evalAt_fixed]

end Local
end Sylvanite.Quantum
