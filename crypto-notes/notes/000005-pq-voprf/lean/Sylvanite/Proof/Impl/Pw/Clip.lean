import Sylvanite.Spec.Code.Pw.Play
import Sylvanite.Proof.Impl.Pw.Stores
import Sylvanite.Proof.Math.Final.TransferRefine
import Sylvanite.Spec.Passwords.Claims
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Spec.Passwords.Login
/-! An adversary that answers its oversized calls itself keeps to the same budget. -/
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final
variable {η G α Leak : Type} {RG : G → Type} {M : Model Bytes H}

theorem CodeGame.clip_cost (g : CodeGame η G RG α) {A : Adv M Leak G RG α} {w n} (h : A.Cost w n) : (g.clip A).Cost w n :=
  Comp.Cost.subst (by
    rintro (q | q | q)
    · exact Comp.Cost.ask _
    · dsimp only; split_ifs; exacts [Comp.Cost.ask _, .pure ..]
    · exact Comp.Cost.ask _) h

theorem CodeGame.clip_covers (g : CodeGame η G RG α) {o : Oprf M Leak} {w b T} {A : Adv M Leak G RG α}
    (h : o.Covers w b T A) : o.Covers w b T (g.clip A) :=
  ⟨⟨g.clip_cost h.1.hash, g.clip_cost h.1.keys, g.clip_cost h.1.thefts, g.clip_cost h.1.own, g.clip_cost h.1.calls,
    h.1.pos⟩, h.2⟩

end Sylvanite.Impl.Pw
