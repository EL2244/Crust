import MoulinMajority.Sealed.OnBytes.Moves.Algorithm.Statement
/-! # Three further claims on the solvers for the sealed game on bytes with key runs -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Common Common.Threshold

/-- `SolversInBound` under each one-to-one code of the private answers. -/
def SolversUnderEachCode : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) named (win : Goal (layered (wire G)) α) m (A : Attacker T K G α) q d h N, G.Ok →
  (∀ a g, Law.Calls (fun _ => true) (win a g) 5) → Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let L := attacking T K named win m; let n := solverCalls G N + 3 * h; let B := (relay T K G α).run A.shadow
  ∀ (V : Type) [Fintype V] [AddCommGroup V] (code : (β : Type) → β → V) (side : (z : L.Z) → L.V z → V), (∀ z, Function.Injective (side z)) → ∀ b,
    let C := Hop.general L (fun _ => false) A b n 3 (Hop.codes (fun y : ManyKeys.Ask _ => code y.Reply) side)
    Hop.Algorithm L.ν (fun _ => false) code side (2 * 3 * q) (2 * 3 * d) n ((ManyKeys.toMany (RealKem.kit K G m)).run ((RealKem.solver K named (wire G) win).run B)) C ∧
      RealKem.advantage K (wire G) named win m B = ManyKeys.cca K _ m fun i => aside L.ν (C.shadow i)
/-- The choice of the relay is a parse. If the keys have 1,568 bytes and differ, and the hashes v that it reads differ from committee to committee, then under each mask an input names one atom at most. -/
def InputsApart : Prop := ∀ (G : Setup) (T : Site) (pk : Party G → Bytes) (v : Party G → Dig) (g : Fin 2 → Fin 256), G.Ok → T.Codes G → (∀ j, (pk j).length = 1568) →
  Function.Injective pk → (∀ i j, v i = v j → G.committee i = G.committee j) → let cx (ρ : ℕ) : Bytes := (G.members ρ).min.elim [] fun j => List.ofFn (v j)
  ∀ (a a' : Atom G) f, a.input T pk cx (T.top g) = some f → a'.input T pk cx (T.top g) = some f → a = a'
/-- The calls of each solver in the game of IND-CCA2, behind the relay, for N steps. -/
def SolversSend : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) named (win : Goal (layered (wire G)) α) m, G.Ok →
  Hop.Sending (attacking T K named win m) Threshold.Move.isOracle (fun _ => false) fun N => (16 * G.n + 8192) * (G.n + N)
end MoulinMajority.Sealed.OnBytes.Moves.Making
