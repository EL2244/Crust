import SpongeEnd.Stmt
import SpongeEnd.Keep
import Steps.Run
/-! Calls over the permutation on the relation. -/
namespace Threshold.Processor
open Lang
variable (c : Call) (k : Nat) (π : Sponge.St → Sponge.St)
/-- As Call.Runs. -/
abbrev Call.RunsOn : State → Events → Prop := c.Ends (c.moveOn k π)
open Sponge KCode.Ora
variable {ε : Type} (B : Binary ε) (code : ε → Proc) (bare : ε → Prop)
/-- As InPlaceOn and PermutesIn. -/
def EndsOn (F : ε → Place → List Nat → Tr) : Prop :=
  ∀ π, π firstBlock = keccakF firstBlock → ∀ e P ins junk s, let c := B.call code e P ins junk true
    let t := trace (Five.sponge π) (asking (code e)) ins
    c.Ready s ins → (bare e → ins.take 2 = [[], []]) → Ev.fault ∉ t → Few t →
    ∃ l, c.RunsOn k π s l ∧ let u := settle (ins.getD 0 [], ins.getD 1 []) l
      noLeak u = noLeak t ∧ u = unhash ((F e P c.lens).feed t).1
def EndsPermuted : Prop :=
  ∃ G, ∀ e P ins junk s O, let c := B.call code e P ins junk false
    c.Ready s ins → (bare e → ins.take 2 = [[], []]) → Ev.fault ∉ trace keccakOracle (code e) ins →
    ∃ l l', c.Runs O s l ∧ c.RunsOn k keccakF s l' ∧ l = fill G l'
end Threshold.Processor
namespace Threshold.Moulin.Perm.Free
open Processor

variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (at_ : ι → Nat)
/-- In the games over π a call gives the events of its run, and a fault if it has no run. -/
def Follows : Prop :=
  ∀ π x e s y, let ins := [s.1, s.2, y.inp, y.msg, y.priv, y.coins]
    let run := (x.2.call (B x.1) code e ins).RunsOn (at_ x.1) π (x.2.start e ins)
    (∀ l, run l → (machineP B code at_ π x).exec e s y = .ret (settle s l)) ∧
    ((¬ ∃ l, run l) → (machineP B code at_ π x).exec e s y = .ret (settle s [.fault]))
end Threshold.Moulin.Perm.Free
