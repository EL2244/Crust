import Common.Tools.Law
import Common.Hops.Proof.LawVal
import Graupel.Proof.Top.NumSolvers
import Graupel.Statement.Challengers
/-! # Graupel: the problems are games that host quantum solvers -/
noncomputable section
namespace Graupel.Solver
open Classical Common Common.Threshold Common.Hop
open Graupel.Proof.Solver (Host beside capped served)

theorem serve_keep {Q α σ : Type} {R : Q → Type} (p : Prog Q R α) (s : σ) :
    p.serve (fun x s => (·, s) <$> call x) s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem lazy_decide {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) (T) :
    lazy ν ((fun ok : Prop => decide ok) <$> p) T true = lazy ν p T True := by
  rw [lazy_map, ← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext x; simp
theorem keyOnly_chance (P : (Rho × Mat) × Vec 6 Fq → Prog Bytes (fun _ => Out) (Bytes × Sig)) :
    World.rom.nma65 true P = keyOnly.chance P := by
  rw [keyOnly, chance_on]
  refine (congrArg (fun p : PMF Prop => (p True).toReal) (Env.law_random ..)).trans ?_
  refine congrArg ENNReal.toReal ((lazy_decide ..).symm.trans (congrArg (lazy _ · _ true) ?_))
  refine congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun s => ?_))
  refine (map_bind (m := Common.P) ..).trans (Eq.trans ?_ (congrArg (· >>= _) (serve_keep ..)).symm)
  exact (map_bind (m := Common.P) _ (P (a, image a.2 s)) _).trans
    ((bind_map_left (m := Common.P) ..).trans (congrArg _ (funext fun ⟨_, _⟩ => rfl))).symm
theorem countable_prf (x : PrfInput) : Countable x.Ans := by
  rcases x with ⟨_, _, _ | _ | _ | _, _⟩ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> infer_instance
theorem hosted {I Q α : Type} {R : Q → Type} {Γ : Game I R α} (h : ∀ z, Countable (Γ.V z)) : Hosted Γ :=
  have host : Host (fun _ => false) Γ := ⟨⟨id, fun _ _ h => by simp at h⟩, h⟩
  fun _ _ _ _ _ _ _ _ _ _ _ _ u => ⟨u.1.2.2.chance Γ host, fun G _ _ enc inj => (u.2 G enc inj).2.2.chance Γ host⟩
theorem games : Games := by
  refine ⟨keyOnly_chance, ⟨⟨fun _ => 1, fun x s _ => ⟨call (Sum.inr x), rfl, fun k => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun _ => inferInstanceAs (Countable Out)⟩, fun E F b => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · cases b
    exacts [hosted fun c => countable_prf c.2, hosted fun z => z.elim]
  all_goals exact hosted fun z => z.elim
theorem anyForger : AnyForger := fun _ _ _ _ _ _ _ _ _ _ _ _ h =>
  (h.1.2.2.chance keyOnly games.2.1).trans (keyOnly_chance _).symm
theorem forgerWins : ForgerWins := fun E F T N C B q d h M caps sends a =>
  (anyForger _ _ _ _ _ _ _ _ _ _ _ _ ((lifted E F T N C B q d h M caps sends).2.2.2.2.2.2.1 a)).trans
    (named E F T N C B.shadow).2.2.2.2.symm
theorem challengers : Challengers := ⟨games, anyForger, forgerWins⟩
end Graupel.Solver
