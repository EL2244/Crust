import Gyre.Async.Proof.Keys.ReduceRest
import Gyre.Async.Proof.Keys.Rel
import Gyre.Async.Quantum.Proof.Rule.CoreTrade
open Common
noncomputable section
namespace Gyre.Async.Rule
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Coupling.Env L}

theorem side_sim (hE : E.Fit) {test : Test} (ht : Allowed test) :
    Side (I := I) E (simH E) (rec0, ist0) (fun ω f σ => Passes ω test f (E.p.keysIn E.u (E.c ω) σ))
      fun ω f g => Passes ω test f (g.2.order.map fun κ => (keyOf E ω κ, g.2.msgs κ)) where
  trade := simH_swap
  still _ _ _ := Iff.rfl
  carry _ n _ _ _ f hp hF hL e h := carry ht hE hL (rel_all hE hp hF hL n le_rfl) ⟨f, e, hF.luck, h⟩
end Gyre.Async.Rule
