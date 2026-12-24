import MoulinHelped.Sealed.OnBytes.ChosenMoves.Algorithm.Statement
/-! # Three further claims on the solvers for the sealed game of helped Moulin on bytes with chosen keys and resharing -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority Common Common.Threshold

/-- `SolversInBound` under each one-to-one code of the private answers. -/
def SolversUnderEachCode : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (α : Type) named (win : Goal (layered (wire K G)) α) m (A : Attacker K G α) q d h N, G.Ok →
  (∀ a g, Law.Calls (fun _ => true) (win a g) 5) → Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let L := attacking T K named win m; let n := solverCalls G N + 4 * h; let B := (relay T K G α).run A.shadow
  ∀ (V : Type) [Fintype V] [AddCommGroup V] (code : (β : Type) → β → V) (side : (z : L.Z) → L.V z → V), (∀ z, Function.Injective (side z)) → ∀ b,
    let C := Hop.general L (fun _ => false) A b n 4 (Hop.codes (fun y : ManyKeys.Ask _ => code y.Reply) side)
    Hop.Algorithm L.ν (fun _ => false) code side (2 * 4 * q) (2 * 4 * d) n ((ManyKeys.toMany (RealKem.kit K G m)).run ((RealKem.solver K named (wire K G) win).run B)) C ∧
      RealKem.advantage K (wire K G) named win m B = ManyKeys.cca K _ m fun i => aside L.ν (C.shadow i)
/-- The choice of the relay is a parse. If the keys have 1,568 bytes and differ, then under all masks an input names one atom at most. -/
def InputsApart : Prop := ∀ (G : Setup) (T : Site) (pk : Party G → Bytes) (g : Bool × Rear → Fin 2 → Fin 256), G.Ok → T.Codes G → (∀ j, (pk j).length = 1568) →
  Function.Injective pk → let top (m : Made) := T.top (g (decide (m.old = m.new), block 62 m.cx 0)) m
  ∀ (a a' : Atom G) f, a.input pk top = some f → a'.input pk top = some f → a = a'
/-- The calls of each solver in the game of IND-CCA2, behind the relay, for N steps. -/
def SolversSend : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (α : Type) named (win : Goal (layered (wire K G)) α) m, G.Ok →
  Hop.Sending (attacking T K named win m) Threshold.Move.isOracle (fun _ => false) fun N => (16 * G.n + 8192) * (G.n + N)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
