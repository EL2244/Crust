import Runs.Run
import Sponge.Machine
import Sponge.Sim
import Routines.Code.Pack
import Lang.KeccakProg
import Orc.OctetsDef
import Orc.Subst
import Lang.EraseDef
import Sponge.SignerStmt
import Signer.Spec
/-! Runs over the permutation. -/
namespace MlDsa.Processor
open Lang Classical
variable (c : Call) (k : Nat) (π : Sponge.St → Sponge.St)
/-- One step, with π at byte k of the image. -/
def Call.moveOn (s : State) : Option (Events × State) :=
  match (c.P.shell.drop 1).idxOf? s.rip.toNat with
  | some j => c.out (j + 1) s
  | none => if s.rip.toNat = c.P.code + k then c.permute π s else c.step s
/-- As Call.Runs. -/
inductive Call.RunsOn : State → Events → Prop
  | back {s} : s.rip.toNat = c.P.back → RunsOn s (c.last s)
  | stuck {s} : s.rip.toNat ≠ c.P.back → c.moveOn k π s = none → RunsOn s [.fault]
  | step {s t l r} : s.rip.toNat ≠ c.P.back → c.moveOn k π s = some (l, t) → RunsOn t r → RunsOn s (l ++ r)
/-- The events of the run, or a fault if the machine never stops. -/
noncomputable def Call.resultOn (s : State) : Events := if h : ∃ l, c.RunsOn k π s l then choose h else [.fault]
/-- The events of a call under the shell S. -/
noncomputable def Shell.resultOn {ε : Type} (B : Binary ε) (code : ε → Proc) (S : Shell ε) (e : ε) (ins : List Bytes) : Events :=
  (S.call B code e ins).resultOn k π (S.start e ins)
/-- One of the binaries B, with the permutation at byte at_ of its image. -/
noncomputable def resultsOn {ι ε : Type} (B : ι → Binary ε) (code : ε → Proc) (at_ : ι → Nat) (π : Sponge.St → Sponge.St) (x : ι × Shell ε)
    (e : ε) (ins : List Bytes) : Orc Events := .ret (x.2.resultOn (at_ x.1) π (B x.1) code e ins)
variable {ε : Type} (B : Binary ε) (code : ε → Proc)
open Sponge
/-- For every π: the events are those of the run whose oracles are the sponge over π, with G in the place of each call of a hash
function. -/
def Ends.Sponged (G : Dom → List Nat → List (List Nat)) : Prop :=
  ∀ π e P ins junk s, let c := B.call code e P ins junk true
    c.Ready s ins → Ev.fault ∉ trace (sponge π) (code e) ins → ∃ r v, c.RunsOn k π s r ∧ c.Runs (sponge π) s v ∧ r = replace G v
/-- The same bytes with their own code for Keccak-f have the events of the run under Keccak-f, with G in the place of each call. -/
def Ends.Permutes (G : List Nat → List (List Nat)) : Prop :=
  ∀ e P ins junk s O, let c := B.call code e P ins junk false
    c.Ready s ins → Ev.fault ∉ trace keccakOracle (code e) ins → ∃ u r, c.Runs O s u ∧ c.RunsOn k keccakF s r ∧ u = fill G r
end MlDsa.Processor
