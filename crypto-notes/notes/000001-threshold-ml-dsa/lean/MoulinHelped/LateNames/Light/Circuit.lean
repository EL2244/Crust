import MoulinHelped.LateNames.Light.Statement
import MoulinHelped.Sealed.Algorithm.Statement
/-! # Helped Moulin with tests of a verdict and late names: the circuits in the quantum bounds

The terms of the quantum bounds in `LateNames/Statement` are the advantages of named circuits, over each of the two simulators. Each circuit
makes two calls in two layers for each call of the adversary, under some one-to-one code of the answers, which need not be the standard one
for H, and a change of code costs a further factor 2 by hand. It keeps private random oracles and needs quantum-accessible memory and exact draws. Calls are counted, and memory and work are not.
`Sealed/Algorithm/Statement` defines the circuit. -/
noncomputable section
namespace MoulinHelped.LateNames
open MoulinMajority Common MoulinHelped.KeyOnly

/-- The term for key-only forgery is the advantage of the forger's circuit. -/
def ForgerInBound : Prop := ∀ (G : Setup) all κ (A : Quantum.Attacker Unit (Move G) Move.Reply Win) q d h N, G.Ok → Common.Sends Move.isOra A.shadow N →
  A.Caps Move.isOra 1 q d h → let F := KeyOnly.forger G.caps (innerLate G all κ A.shadow); let n := 4522 * (N + 2) + 1 * h
  let P (C) := World.rom.nma65 true F = World.rom.nma65 true C
  Sealed.Circuit (forgingAll G all κ) A q d n F P ∧
  Sealed.Circuit (LightSimulator.forgingLate G all κ) A q d n ((LightSimulator.forgingLate G all κ).run A.shadow) P
/-- The term for key recovery is the advantage of the finder's circuit. -/
def FinderInBound : Prop := ∀ (G : Setup) all κ (A : Quantum.Attacker Unit (Move G) Move.Reply Win) q d h N, G.Ok → Common.Sends Move.isOra A.shadow N →
  A.Caps Move.isOra 1 q d h → let F := finder G.caps (innerLate G all κ A.shadow); let n := 4522 * (N + 2) + 1 * h
  let P (C) := recover F = recover C
  Sealed.Circuit (findingAll G all κ) A q d n F P ∧
  Sealed.Circuit (LightSimulator.findingLate G all κ) A q d n ((LightSimulator.findingLate G all κ).run A.shadow) P
end MoulinHelped.LateNames
