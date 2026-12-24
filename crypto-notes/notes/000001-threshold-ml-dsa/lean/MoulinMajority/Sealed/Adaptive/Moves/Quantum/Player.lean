import MoulinMajority.Sealed.Adaptive.Moves.Statement
import MoulinMajority.Adaptive.OnBytes.Quantum.Player
/-! # The adversary on bytes with all honest code, as a quantum player against the KEM

The box, its places and cells, and the code from calls of the KEM to calls of the box are those of `Adaptive/OnBytes/Quantum/Player`. The player runs the adversary once under the relay of
`Moves/Relay` and the code of `Moves/Solver`. A query of the PRF at the label of pair keys is one query of the box. A query to any other oracle is one call of an environment, which is handed the whole state of
this code. It finds the point that the input names, searches the lists of fallen parties, shown draws and shown coins, and makes at most two calls of private random oracles. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed
open Classical Common Moulin.Proof
open MoulinMajority.Adaptive.OnBytes (RingCall)
open MoulinMajority.Adaptive.OnBytes.Superposed (box toBox)
open Quantum (Code hosted)
open Moulin.Proof.Box (X)
variable {G : Setup} {α Z : Type} {T : Site} {K : MoulinMajority.Kem}

/-- A quantum adversary against the scheme on bytes. -/
abbrev Foe (T : Site) (K : MoulinMajority.Kem) (G : Setup) (α : Type) := Quantum.Attacker (Start (gear K G)) (Threshold.Move (onBytes T K G)) Threshold.Move.Reply α
/-- Code between the adversary and the KEM. -/
abbrev Above (T : Site) (K : MoulinMajority.Kem) (G : Setup) (α : Type) :=
  Common.Layer (Start (gear K G)) (Threshold.Move.Reply (S := onBytes T K G)) α (Party G → Bytes) (RingCall.Reply (G := G)) Bool
/-- The relay, the outer layer, the honest machines and the service, where fin judges the output. -/
def above (T : Site) (fin : α → Seats (gear K G) → X Bool) : Above T K G α := (relay T K G α).comp (upper (gear K G) fin)
variable (U : Above T K G α)
/-- A point of one of the private oracles, or an oracle call of the adversary with the state that its answer reads. -/
abbrev Side := U.Z ⊕ U.σ × Octet G
/-- The value at the point, or the answer to the call. -/
abbrev Side.Reply : Side U → Type := Two U.V fun x => Octet.Ans G x.2
/-- The answers, from the private oracles. -/
def Side.answer : (y : Side U) → Unit → Prog U.Z U.V (Side.Reply U y × Unit)
  | .inl z, _ => .ask z fun v => .ret (v, ())
  | .inr (s, x), _ => (fun r => (r.1, ())) <$> (U.host (.oracle x) s).via fun | .inl y => pure y.idle | .inr z => .ask z .ret
/-- The private oracles as an environment. -/
def side : Env (Side U) (Side.Reply U) := hosted (Env.random U.ν) (Side.answer U) ()
/-- A call of the code U. -/
def spread : (y : RingCall G ⊕ U.Z) → Prog (RingCall G ⊕ Side U) (Two RingCall.Reply (Side.Reply U)) (Two RingCall.Reply U.V y)
  | .inl y => .ask (.inl y) .ret | .inr z => .ask (.inr (.inl z)) .ret
/-- U, with each oracle call of the adversary answered by one call. -/
def toRing : Code (Start (gear K G)) (Threshold.Move.Reply (S := onBytes T K G)) α (Party G → Bytes) (Two (RingCall.Reply (G := G)) (Side.Reply U)) Bool where
  σ := U.σ
  first i := (U.first i).via (spread U)
  host
    | .oracle (.inr (.inl (.prf key w y))), s => if w = label "pair" then .ask (.inl (.ask key y)) fun u => .ret (u, s)
        else .ask (.inr (.inr (s, .inr (.inl (.prf key w y))))) fun u => .ret (u, s)
    | .oracle z, s => .ask (.inr (.inr (s, z))) fun u => .ret (u, s)
    | x, s => (U.host x s).via (spread U)
  last a s := (U.last a s).via (spread U)
/-- The calls that count: reads of the PRF at the label of pair keys, under any key. -/
def kemRead : RingCall G ⊕ Z → Bool | .inl (.ask ..) | .inl (.mine ..) | .inl (.theirs ..) => true | _ => false
/-- The adversary under U. Each branch is cut, with the output false, where it would pass n classical calls that count. -/
def ringed (A : Foe T K G α) (n : ℕ) := (A.inside (toRing U)).trimmed kemRead false n
/-- The player: the adversary's registers, operations, slots and layers, with all honest code between them. -/
def player (k : Adaptive.OnBytes.Kit G) (A : Foe T K G α) (n : ℕ) : (box k).Player (Side.Reply U) Bool := (ringed U A n).inside (toBox k _)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed
