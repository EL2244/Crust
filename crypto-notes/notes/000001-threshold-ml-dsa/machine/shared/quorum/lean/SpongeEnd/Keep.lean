import Sponge.FullDef
import Sponge.Machine
import MoulinBinary.Keep
/-! What a call of machine code does over a permutation, if its store stays in memory. -/
namespace Threshold.Processor
open Lang Sponge KCode.Ora

variable {ε : Type} (k : Nat) (B : Binary ε) (code : ε → Proc) (bare : ε → Prop)
/-- As the first part of InPlace, for each π that holds the pair of cSHAKE256: the program is that in which ML-KEM asks oracles, its oracles
are the five functions over π, and calls of hash functions show by their code. -/
def InPlaceOn (F : ε → Place → List Nat → Tr) : Prop :=
  ∀ π, π firstBlock = keccakF firstBlock → ∀ e P ins junk s, let c := B.call code e P ins junk true
    let t := trace (Five.sponge π) (asking (code e)) ins
    c.Ready s ins → (bare e → ins.take 2 = [[], []]) → Ev.fault ∉ t → Few t →
    let u := settle (ins.getD 0 [], ins.getD 1 []) (c.runOn k π s)
    noLeak u = noLeak t ∧ u = unhash ((F e P c.lens).feed t).1
/-- As Permutes, for commits that succeed. -/
def PermutesIn : Prop :=
  ∃ G, ∀ e P ins junk s O, let c := B.call code e P ins junk false
    c.Ready s ins → (bare e → ins.take 2 = [[], []]) → Ev.fault ∉ trace keccakOracle (code e) ins →
    c.events O s = fill G (c.runOn k keccakF s)
end Threshold.Processor
