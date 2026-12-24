import Sylvanite.Proof.Math.Quantum.Window
import Sylvanite.Proof.Math.Oracle.Split
import Sylvanite.Spec.Final.Quantum
import Sylvanite.Spec.Lemmas.Math.Quantum.ClosureMore
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Closure
/-!
Lemmas on quantum programs: `den` commutes with a challenger that forwards the hash calls, and laws and QROM runs are
equal when they agree at every function. `serveChal` regroups the adversary's calls with the honest parties as a
challenger, and `toGame_serve` relates it to `Model.serve`.
-/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp
variable {Q Y Y' : Type} {R : Q → Type} {RY : Y → Type} {RY' : Y' → Type} {M : Reg Q}
  {α σ τ : Type}

variable [DecidableEq Q] [∀ q, Nonempty (R q)]

theorem sim_readAll {hash : ∀ q, Comp Y RY (R q)} {hash' : ∀ q, Comp Y' RY' (R q)}
    {k : ∀ y, τ → Comp Y' RY' (RY y × τ)} {t : τ}
    (hk : ∀ q, (hash q).sim k t = (·, t) <$> hash' q) (l : List Q) :
    (readAll hash l).sim k t = (·, t) <$> readAll hash' l := by
  induction l with
  | nil => rfl
  | cons q qs ih => simp [readAll, hk, ih, map_def]

/-- `den` commutes with a challenger that forwards the hash calls. -/
theorem den_sim {hash : ∀ q, Comp Y RY (R q)} {hash' : ∀ q, Comp Y' RY' (R q)}
    {k : ∀ y, τ → Comp Y' RY' (RY y × τ)} (hk : ∀ q t, (hash q).sim k t = (·, t) <$> hash' q)
    (c : Prog R M Y RY α) (t : τ) :
    (den hash c).sim k t = den hash' (c.sim (onCalls k) t) := by
  have : ∀ ψ : Ket M.W, (Prod.fst <$> c.sim (step hash) ψ).sim k t =
      Prod.fst <$> (c.sim (onCalls k) t).sim (step hash') ψ := by
    induction c generalizing t with
    | pure a => intro ψ; rfl
    | sample p f ih => intro ψ; simp only [map_def, sim_sample, sample_bind] at ih ⊢; simp [← ih]
    | query x f ih =>
      intro ψ
      simp only [map_def] at ih
      rcases x with (I | q) | y
      · simp [step, onCalls, map_def, coin, ← ih]
      · simp [step, onCalls, map_def, sim_readAll (hk · t), ← ih]
      · simp [step, onCalls, map_def, sim_step_liftR, ← ih]
  exact this _

variable [∀ q, Fintype (R q)]

theorem law_congr {M' : Reg Q} {c : Game R M α} {c' : Game R M' α} {L L' : Log Q R}
    (h : ∀ H, lawAt c (L.overlay H) = lawAt c' (L'.overlay H)) : law c L = law c' L' :=
  pmf_ext_ex fun _ hg => (mean_law c hg L).unique ((mean_law c' hg L').congr fun H => by rw [h])

open Final

theorem qrom_congr {M' : Reg Q} {c : Prog R M Q R α} {c' : Prog R M' Q R α}
    (h : ∀ H, evalAt c H = evalAt c' H) : (qrom R M).run c = (qrom R M').run c' :=
  pmf_ext_ex fun _ hg => (mean_qrom c hg).unique ((mean_qrom c' hg).congr fun H => by rw [h])

/-- The adversary's calls regrouped, and the honest parties as a challenger. -/
def serveChal {G : Type} {RG : G → Type} (k : ∀ g, σ → Comp (AP R) APR (RG g × σ)) :
    ∀ x : (Op R M ⊕ Q) ⊕ G, σ → Game R M (SumR (SumR OpR R) RG x × σ)
  | .inl (.inl o), s => (·, s) <$> ask (Q := Op R M ⊕ AP R) (R := SumR OpR APR) (.inl o)
  | .inl (.inr q), s => (·, s) <$> ask (Q := Op R M ⊕ AP R) (R := SumR OpR APR) (.inr (.ask q))
  | .inr g, s => inGame (k g s)

theorem toGame_serve {G : Type} {RG : G → Type} (h : ∀ g, σ → Comp Q R (RG g × σ))
    (A : (qrom R M).Adv G RG α) (s : σ) :
    toGame (Model.serve h A s) = Comp.sim (serveChal fun g s => reads (h g s)) A s := by
  refine (subst_sim _ _ _ _).trans ?_
  congr 1
  funext x s
  rcases x with (o | q) | g
  · rfl
  · rfl
  · have e : (inGame (reads (h g s)) : Game R M _) = (h g s).subst fun q =>
        ask (Q := Op R M ⊕ AP R) (R := SumR OpR APR) (.inr (.ask q)) := subst_subst _ _ _
    exact (subst_subst _ _ _).trans e.symm

end Sylvanite.Quantum
