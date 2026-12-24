import Rime.Estimates.Proof.ExpandA.WitSpec
import Rime.Estimates.Repair.Proof.ExpandA.Game
noncomputable section
namespace Rime.Estimates.Repair.Wide
open Rime.Estimates.Wide
variable [Caps]
open Classical Function Shared.Games Common Rime.Estimates.Repair.Keygen
variable {G : Setting} {T : Signer G}
def lifting : (c : Call T) → Prog (Ask (Plain (T := T))) (Ask.Reply Call.Reply) c.Reply := fun c =>
  if h : Plain c then .ask (.send c h) .ret else match c with
    | .ora (.a rho) => expandA (fun p => .ask (.x p) .ret) rho
    | .ora (.h x) => .ask (.send (.ora (.h x)) nofun) .ret | .ora (.s x) => .ask (.send (.ora (.s x)) nofun) .ret
    | .ora (.f y) => .ask (.send (.ora (.f y)) nofun) .ret
    | .name _ => pure () | .start _ | .step .. | .request .. | .away .. | .publish .. | .give .. | .other .. | .bare .. => pure none
    | .recover .. | .reload .. => pure (false, []) | .take .. => pure (none, [], [])
/-- Under the premises of key generation, a win with a chance above 0 on typed oracles gives one with SHAKE128 under
ExpandA. -/
def Carried : Prop := ∀ G (T : Signer G) C' ld w c (B : Repair.Attacker T), Keygen.Fit T C' ld w →
  0 < (Repair.game T c).chance B → 0 < (game (Repair.game T c).last).chance fun vk => (B vk).via lifting
export Rime.Estimates.Wide (Tied Needed)
def Witnessed : Prop := Carried ∧ Tied ∧ Needed
end Rime.Estimates.Repair.Wide
