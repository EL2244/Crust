import Sylvanite.Spec.Code.Pw.Stretched
import Sylvanite.Proof.Impl.Pw.Joined
import Sylvanite.Proof.Impl.Pw.Clip
import Sylvanite.Proof.Impl.Pw.Suites
import Sylvanite.Proof.Math.Passwords.ArgonMean
/-!
Lemmas for `Raid.Stretched` on the code: the `exposed` game, where the adversary may also call the host, keeps
`Follows` and `Linear`.
-/
open ENNReal
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Final.Model Code
variable {G α : Type} {RG : G → Type}

theorem Follows.exposed {η K St SK} {ans : ∀ q : Call K St SK, η → q.Ans × η} {cg : CodeGame η G RG α} {g R}
    (h : Follows ans cg g R) : Follows ans (cg.exposed ans) g.exposed R where
  init := h.init
  step := by
    rintro (q | a) s s' hq e
    · exact h.step q s s' hq e
    · exact .det ((Agrees.rand_ask (.hard a.1 a.2.1 a.2.2)).map fun _ _ x => ⟨x, h.tick 1 s s' e⟩)
  tick _ _ _ e := e
  judge := h.judge

theorem exposed_linear {g : Game G RG α} (h : g.Linear) : g.exposed.Linear := fun K St SK => by
  obtain ⟨R, h₀, h₁, h₂, h₃⟩ := h K St SK
  refine ⟨R, h₀, ?_, fun _ _ _ _ => id, h₃⟩
  rintro (q | a) s s' T e
  · exact h₁ q s s' T e
  · exact .hard _ _ _ fun _ => .pure ⟨rfl, h₂ 1 s s' T e⟩

end Sylvanite.Impl.Pw
