import Sylvanite.Proof.Math.Passwords.HardenDefs
import Sylvanite.Proof.Math.Passwords.BridgeCostHarden
/-!
A cost bound for the simulator in the thief's game: `XCost a c` says that a step makes at most `a` queries per
unit of weight of an adversary's query and at most `c` per other call.
-/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final Final.Uc Final.Model Sylvanite.Comp

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  (hard : Stretch → Bytes → Bytes → Bytes) {Leak α : Type} {M : Model Bytes H} (S : Scheme Bytes H Leak)
  {X : Uc.Simulator M (ef.world ob blank) Leak} (ver : Bool) (shape : Bytes → Option Shape) (rates : Rate × Rate)
  (π : Par) {a c qH q : ℕ} {w : M.E ⊕ Bytes → ℕ}

variable (X) in
abbrev XCost (a c : ℕ) (u : M.E ⊕ Bytes → ℕ := Sum.elim M.cost fun _ => 1) : Prop := ∀ q s, (X.step q s).Cost
  (Sum.elim (Sum.elim (ef.world ob blank).M.cost fun _ => 1) fun _ => 1)
  (Sum.elim (fun q => a * u q) (fun _ => c) q)

end Sylvanite.Pw.Harden
