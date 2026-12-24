import Sylvanite.Proof.Math.Quantum.Hop
import Sylvanite.Proof.Math.Quantum.LocalInst
/-! Replacing honest parties that are close on a part of the oracle. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
open Privacy Final
variable {Q Q₁ Q₂ G σ α β : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RG : G → Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  [DecidableEq Q₁] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] {M : Reg Q}
  (S : Local R R₁ R₂)

theorem Local.sim_liftR (c : Comp Q R α) (L) :
    toGame ((liftR c : Prog R M Q R α).sim S.step L) = hon (c.sim S.cl L) := by
  have : ∀ {β} (c : Comp Q₁ R₁ β), toGame (M := S.reg M) (liftR c) = hon c := fun c => toGame_hon c
  rw [← this, liftR, sim_subst, liftR, subst_sim]
  congr 2; funext q L; exact sim_ask ..

theorem toGame_cost {c : Prog R M Q R α} {n} (h : c.Cost (weight 1 fun _ => 1) n) :
    (toGame c).Cost (wq fun _ => True) n := Cost.subst (by
  rintro (o | q)
  · exact (Cost.ask _).mono (by cases o <;> exact le_rfl)
  · exact (Cost.ask _).mono (by simp [wq, weight])) h

theorem Local.serve_close (law : S.Law) {h h' : ∀ g, σ → Comp Q R (RG g × σ)} {δ : ℝ≥0∞}
    {w wS : G → ℕ} {B : ℕ} (hh : ∀ g s, (h g s).QBound (w g)) (hh' : ∀ g s, (h' g s).QBound (w g))
    (e : ∀ g s L, QCC (M := S.reg M) (fun _ => True) (wS g * δ) B B
      (hon ((h g s).sim S.cl L)) (hon ((h' g s).sim S.cl L)))
    {A : (qrom R M).Adv G RG α} {qH n m : ℕ} (hA : Model.Hashes A qH) (hn : Model.Calls A w n)
    (hm : Model.Calls A wS m) (hB : qH + n ≤ B) (s : σ) :
    Close (m * δ) ((qrom R M).run (Model.serve h A s)) ((qrom R M).run (Model.serve h' A s)) := by
  let k (h : ∀ g, σ → Comp Q R (RG g × σ)) (x : (Op R M ⊕ Q) ⊕ G) (s : σ × Log Q₂ R₂) :=
    toGame ((fun o => (o.1.1, o.1.2, o.2)) <$> (serveStep h x s.1).sim S.step s.2)
  have eq : ∀ h, (qrom R M).run (Model.serve h A s) =
      Quantum.law (Comp.sim (k h) A (s, []) >>= fun o => .pure (o.1, o.2.1)) := fun h => by
    refine (S.qrom_prog law _).trans ((qrom_run_eq_law _).trans (congrArg (Quantum.law · []) ?_))
    have (A : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α) :
        toGame (S.prog (A.sim (serveStep h) s)) =
          Comp.sim (k h) A (s, []) >>= fun o => .pure (o.1, o.2.1) := ?_
    · exact (congrArg (fun c => toGame (S.prog c)) (Local.serve_eq h A s)).trans (this A)
    rw [Local.prog, sim_sim]
    simp only [toGame, subst_map, subst_sim, k, map_def, bind_assoc', subst_bind, pure_bind',
      subst_pure]
  have c : ∀ {h : ∀ g, σ → Comp Q R (RG g × σ)}, (∀ g s, (h g s).QBound (w g)) → ∀ x s,
      (k h x s).Cost (wq fun _ => True) (Sum.elim (Sum.elim (qrom R M).cost fun _ => 1)
        (fun _ => 0) x + Sum.elim (fun _ => 0) w x) := by
    intro h hh x s
    refine toGame_cost (Cost.map (Cost.sim S.step_cost ?_ _) _)
    rcases x with x | g
    · refine ((Cost.ask _).map _).mono ?_
      rcases x with (_ | _) | _ <;> exact le_rfl
    · exact (hh g s.1).liftR.mono (by simp)
  rw [eq, eq]
  refine QCC.close (TK := 0) (qcc_sim _ (Sum.elim (fun _ => 0) wS) (c hh) (c hh') (B := B) ?_
    (Cost.add hA hn) hm (by omega) _) fun _ => .pure _ _
  rintro (x | g) s
  · exact (WE.refl _).qcc
  · simp only [k, serveStep, map_def, toGame_bind, S.sim_liftR]
    exact QCC.left (m := 0) (by simpa using e g s.1 s.2) fun _ => .pure _ _

end Sylvanite.Quantum
