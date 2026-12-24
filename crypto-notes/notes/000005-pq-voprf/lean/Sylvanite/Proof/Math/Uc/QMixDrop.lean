import Sylvanite.Proof.Math.Uc.QMixWorld
import Sylvanite.Proof.Math.Final.Basic
/-! The test after the middle game does not change the game's law. -/
namespace Sylvanite.Final.Uc
open Quantum Model Sylvanite.Comp
variable {Q O Leak α β : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {M : Reg Q}

theorem Mix.run_midJ {W : World Q R O} (D : Dummy S) (Y : Mix.Engine M W Leak) (v out u lim)
    (Z : Env (qrom R M) (fun _ => False) Leak α) (j : _ → Comp Q R β) {τ} (g) (t : τ) :
    ((Mix.midJ D Y v out u lim Z j).run g t).map (·.1.1) =
      ((Mix.mid D Y v out u lim Z).run g t).map Prod.fst := by
  simp only [Mix.midJ, Mix.mid, run_bind, run_map, PMF.map_bind, PMF.map_comp]
  congr 1; funext ⟨⟨made, t⟩, s⟩; congr 1; funext ⟨t, s⟩
  rw [PMF.map]; congr 1; funext ⟨⟨a, m, t⟩, s⟩
  exact PMF.map_const ..

variable {Ω C N σ : Type} {RΩ : Ω → Type} {RC : C → Type} [DecidableEq Ω] [∀ c, Fintype (RΩ c)]
  [∀ c, Nonempty (RΩ c)] [∀ c, Nonempty (RC c)] [∀ x, Fintype (XR R O x)] [∀ x, Nonempty (XR R O x)]
  {bytes : O → Bytes} {blank : O}
attribute [local instance] sumFin sumNe

theorem wOneP_midJ (one : ∀ x : C ⊕ N, σ → Comp Ω RΩ (ROut RC N O x × σ)) (s₀) (D : Dummy S)
    (V : Open R O RΩ RC M Leak) (nameOf v u lim) (Z : Env (qrom R M) (fun _ => False) Leak α)
    (j : _ → Comp Q R β) :
    (wOneP one s₀ (toProg (Mix.midJ D (V.engine bytes blank N) v (fun _ => outWide RC bytes blank nameOf)
      u lim Z j))).map Prod.fst = wOneP one s₀ (V.game bytes blank D nameOf v u lim Z) := by
  unfold wOneP Open.game toProg
  simp only [run_def, PMF.map_bind]
  congr 1; funext t
  simp only [run_map, PMF.map_comp]
  erw [Comp.run_sim, Comp.run_sim, Comp.run_subst, Comp.run_subst, PMF.map_comp, PMF.map_comp]
  exact Mix.run_midJ D (V.engine bytes blank N) v _ u lim Z j _ _

end Sylvanite.Final.Uc
