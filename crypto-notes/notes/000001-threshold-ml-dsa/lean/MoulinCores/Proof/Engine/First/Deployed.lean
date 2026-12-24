import MoulinCores.Proof.Engine.Deployed
import MoulinCores.Statement.Engine.First.Translator

/-! # The first kind: the bound for one deployment -/
namespace MoulinCores.Run.First
open Deploy

theorem deployedBound (joined : JoinedOnEngine) : DeployedBound :=
  fun p F panel D N d k ε a ok tags sub serve rings C C' few e P h h' h'' m b hP hb => by
    obtain ⟨x, y⟩ := deploys p F D k ok
    have := (joined p F panel C C' (D.rules C C') N d P h h' h'' m a serve hP).1 k b ε ⟨x C C' (e ▸ (y C few).1), tags, sub⟩ rings hb
    rwa [engineError, bound_eq] at this

end MoulinCores.Run.First
