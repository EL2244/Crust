import MoulinMajority.Sealed.OnBytes.Chosen.Algorithm.Statement
/-! # Three further claims on the solvers for the sealed game on bytes with key generation -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Common Common.Threshold

/-- `SolversInBound` under each one-to-one code of the private answers. -/
def SolversUnderEachCode : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) named (win : Goal (layered (T.wire (G := G) K)) α) m (A : Attacker T K G α) q d h N, G.Ok →
  (∀ a g, Law.Calls (fun _ => true) (win a g) 5) → Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let L := attacking T K named win m; let n := solverCalls G N + 2 * h; let B := (relay T K G α).run A.shadow
  ∀ (V : Type) [Fintype V] [AddCommGroup V] (code : (β : Type) → β → V) (side : (z : L.Z) → L.V z → V), (∀ z, Function.Injective (side z)) → ∀ b,
    let C := Hop.general L (fun _ => false) A b n 2 (Hop.codes (fun y : ManyKeys.Ask _ => code y.Reply) side)
    Hop.Algorithm L.ν (fun _ => false) code side (2 * 2 * q) (2 * 2 * d) n ((ManyKeys.toMany (RealKem.kit K G m)).run ((RealKem.solver K named (T.wire K) win).run B)) C ∧
      RealKem.advantage K (T.wire K) named win m B = ManyKeys.cca K _ m fun i => aside L.ν (C.shadow i)
/-- An input of a further point names one such point, and no point of the game without key generation. -/
def FurtherInputsApart : Prop := ∀ (G : Setup) (T : Site) (pk : Party G → Bytes), G.Ok → ∀ (a : Atom G) f, a.input T pk = some f →
  (∀ a' : Atom G, a'.input T pk = some f → a = a') ∧ ¬ ∃ b : OnBytes.Atom G, b.input (T.setting pk) = some f
/-- The calls of each solver in the game of IND-CCA2, behind the relay, for N steps. -/
def SolversSend : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) named (win : Goal (layered (T.wire (G := G) K)) α) m, G.Ok →
  Hop.Sending (attacking T K named win m) Threshold.Move.isOracle (fun _ => false) fun N => (16 * G.n + 8192) * (G.n + N)
end MoulinMajority.Sealed.OnBytes.Chosen.Making
