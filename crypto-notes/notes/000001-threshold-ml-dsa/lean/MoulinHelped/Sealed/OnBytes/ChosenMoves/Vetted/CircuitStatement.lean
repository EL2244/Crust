import MoulinHelped.Sealed.OnBytes.ChosenMoves.Vetted.Statement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Algorithm.Statement
/-! # The circuits behind the layer that drops untrusted starts

The terms of the quantum bounds of `Vetted/Statement` are the advantages of named circuits, with the counts and the limits of `ChosenMoves/Algorithm/Statement`. The further layer forwards each call and keeps a classical list. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Vetted
open MoulinMajority Common Common.Threshold

/-- The term for key-only forgery in `UnforgeableQuantum` is the advantage of the named circuit, over each of the two simulators. -/
def ForgerInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) κ (A : Attacker K G Claim) q d h N, G.Ok →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let B := (RealKem.unlayer K (wire K G)).run ((relay T K G _).run ((vet K G _).run A.shadow)); let n := calls G N + 4 * h
  let P (C) := World.rom.nma65 true (forgerLate G κ B) = World.rom.nma65 true C
  Circuit ((vet K G _).comp ((relay T K G _).comp ((RealKem.unlayer K (wire K G)).comp (KeyOnly.forgingAll G false κ)))) A q d n (forgerLate G κ B) P ∧
  Circuit ((vet K G _).comp ((relay T K G _).comp ((RealKem.unlayer K (wire K G)).comp (LightSimulator.forgingLate G false κ)))) A q d n ((LightSimulator.forgingLate G false κ).run B) P
/-- The term for key-only forgery in `SecretQuantum` is the advantage of the finder's named circuit, followed by the classical step that signs, and the term for key recovery in
`SecretQuantumByFinder` is the advantage of this circuit alone. -/
def FinderInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) κ pre (A : Attacker K G (Guess G)) q d h N, G.Ok →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let B := (RealKem.exposing K (wire K G)).run ((relay T K G _).run ((vet K G _).run A.shadow)); let n := calls G N + 4 * h
  let P (C) := resigned G B pre κ = World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => C (k.1.2, k.2)) + 1 / 2 ^ 171 ∧
    KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B)) = KeyOnly.recover C
  Circuit ((vet K G _).comp ((relay T K G _).comp ((RealKem.exposing K (wire K G)).comp (KeyOnly.findingAll G true κ)))) A q d n (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B)) P ∧
  Circuit ((vet K G _).comp ((relay T K G _).comp ((RealKem.exposing K (wire K G)).comp (LightSimulator.findingLate G true κ)))) A q d n ((LightSimulator.findingLate G true κ).run B) P
/-- Each of the two advantages in IND-CCA2 is the advantage of the named circuit of its solver. -/
def SolversInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (α : Type) named (win : Goal (layered (wire K G)) α) m (A : Attacker K G α) q d h N, G.Ok →
  (∀ a g, Law.Calls (fun _ => true) (win a g) 5) → Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let L := (vet K G α).comp (attacking T K named win m); let n := solverCalls G N + 4 * h; let B := (relay T K G α).run ((vet K G α).run A.shadow)
  ∃ (V : Type) (_ : Fintype V) (_ : AddCommGroup V) (code : (β : Type) → β → V) (side : (z : L.Z) → L.V z → V), ∀ b,
    let C := Hop.general L (fun _ => false) A b n 4 (Hop.codes (fun y : ManyKeys.Ask _ => code y.Reply) side)
    Hop.Algorithm L.ν (fun _ => false) code side (2 * 4 * q) (2 * 4 * d) n ((ManyKeys.toMany (RealKem.kit K G m)).run ((RealKem.solver K named (wire K G) win).run B)) C ∧
      RealKem.advantage K (wire K G) named win m B = ManyKeys.cca K _ m fun i => aside L.ν (C.shadow i)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Vetted
