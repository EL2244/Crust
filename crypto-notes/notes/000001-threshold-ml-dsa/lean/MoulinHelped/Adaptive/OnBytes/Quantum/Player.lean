import MoulinHelped.Adaptive.OnBytes.Statement
import Adaptive.Tables.Statement.CellsNamed
/-! # The adversary with all honest code, as a quantum player against ML-KEM

`Adaptive/Tables` prices the step from KEM secrets to tables for a player that holds all honest code. This file builds that player from an adversary
on bytes. A place is an ordered pair of hosts with a number below r, and a cell is a pair. All places are drawn at the start. The player runs the
adversary once under the wire, the vault, the steps and the safe, and turns each call of ML-KEM into calls of the box. A query to any other oracle is one
call of an environment, which is handed the whole state of this code, searches its list of opened calls of the source, and makes at most two calls of
random oracles. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed
open Classical Common Finset Shared.Games Moulin.Proof
open _root_.Adaptive.Tables (Box)
open Quantum (Code hosted)
open Moulin.Proof.Box (X)
variable {G : Setup} {α S : Type} {RS : S → Type} (k : Kit G)

/-- The places of ciphertexts. -/
abbrev Spot := {p // p ∈ k.pairs} × Fin k.r
/-- ML-KEM at all places. An input of the PRF has one key field, and a secret counts only on inputs that hold its ciphertext as one of their last two parts, so
two places may stand in one input. A key that is no
string of 32 bytes is read as a part of the input. -/
abbrev box : Box MoulinMajority.Coins :=
  { Sd := Dig, Cn := MoulinMajority.Coins, EK := Bytes, DK := Bytes, CT := Bytes, B := Party G, E := Spot k, X := Bytes × Option Bytes, Y := Stream, ν := 1
    gen := k.K.gen, enc := k.K.enc, dec := k.K.dec, dest := fun e => e.1.1.2, may := fun pub x _ e => x.2 = none ∧ pub.2 e ∈ tails x.1 }
/-- The cells are the ordered pairs of hosts. -/
abbrev pairCells : (box k).Cells := { Γ := {p // p ∈ k.pairs}, cell := Prod.fst, home := fun p => p.1.2, dest_cell := fun _ => rfl }

/-! ## From calls of ML-KEM to calls of the box -/
/-- The public data of all places, the places in use in their order, and the hosts that have fallen. -/
structure Book where (pub : (box k).Public) (made : List (Spot k) := []) (down : List (Party G) := [])
variable {k}
/-- The next place from g to h, if g may encapsulate to h. -/
def Book.next (b : Book k) (g h : Party G) : Option (Spot k) := let n := b.made.countP (·.1.1 = (g, h))
  if c : ((g, h) ∈ k.pairs ∧ n < k.r) ∧ k.host h = h ∧ g ∉ b.down ∧ h ∉ b.down then some (⟨_, c.1.1⟩, ⟨n, c.1.2⟩) else none
/-- The field and the rest of the input for a key in the open. -/
def inOpen (key y : Bytes) : (box k).Place × (box k).X := if key.length = 32 then (.str (key.getD · 0), y, none) else (.str 0, y, some key)
/-- The field and the rest of the input for the secret of encapsulation number n. -/
def Book.under (b : Book k) (n : ℕ) (y : Bytes) : (box k).Place × (box k).X := b.made[n]?.elim (inOpen [] y) fun e => (.sent e, y, none)
/-- The code toward the box. -/
abbrev ToBox (k : Kit G) (RS : S → Type) := Prog ((box k).Call S) (Box.Call.Reply (box k) RS)
/-- A query of the PRF. -/
def hashAt (x : (box k).Place × (box k).X) : ToBox k RS Stream := .ask (.hash (fun _ => x.1) x.2) fun y => .ret (y.getD 0)
/-- The answers to calls of ML-KEM. A fall corrupts the receiver, and the sender of each place in use that the host sent. -/
def Book.answer : (x : RingCall G ⊕ S) → Book k → ToBox k RS (Two RingCall.Reply RS x × Book k)
  | .inl (.ask key y), b => (·, b) <$> hashAt (inOpen key y)
  | .inl (.enc g h _), b => pure ((b.next g h).elim (none, b) fun e => (some (b.pub.2 e, b.made.length), { b with made := b.made ++ [e] }))
  | .inl (.mine n y), b => (·, b) <$> hashAt (b.under n y)
  | .inl (.theirs h ct y), b => .ask (.open h ct) fun r => (·, b) <$> hashAt (r.elim .got .str, y, none)
  | .inl (.fall h), b => .ask (.receiver h) fun seed => (fun c => ((seed, (c.getD · [])), { b with down := b.down ++ [h] })) <$>
      b.made.mapM fun e => if e.1.1.1 = h then .ask (.sender e) fun m => .ret (List.ofFn m) else pure []
  | .inr y, b => .ask (.other y) fun r => .ret (r, b)
/-- This code around a caller of ML-KEM. -/
def toBox (k : Kit G) (RS : S → Type) : Code (Party G → Bytes) (Two (RingCall.Reply (G := G)) RS) Bool (box k).Public (Box.Call.Reply (box k) RS) Bool :=
  ⟨Book k, fun pub => pure (pub.1, { pub := pub }), Book.answer, fun a _ => pure a⟩

/-! ## From moves on bytes to calls of ML-KEM -/
/-- Code between the adversary and ML-KEM. -/
abbrev Upper (G : Setup) (α : Type) := Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α (Party G → Bytes) (RingCall.Reply (G := G)) Bool
/-- The wire, the vault, the steps and the safe with fresh coins. -/
def upper (k : Kit G) (last : α → Stand G → X Bool) : Upper G α := (above k last).comp (safe k false)
variable (U : Upper G α)
/-- A point of one of the other oracles, or an oracle call of the adversary with the state that its answer reads. -/
abbrev Side := U.Z ⊕ U.σ × {x : ByteMove G // x.isOra}
/-- The value at the point, or the answer to the call. -/
abbrev Side.Reply : Side U → Type := Two U.V fun x => x.2.1.Reply
/-- The answers, from the other oracles. -/
def Side.answer : (y : Side U) → Unit → Prog U.Z U.V (Side.Reply U y × Unit)
  | .inl z, _ => .ask z fun v => .ret (v, ())
  | .inr (s, x), _ => (fun r => (r.1, ())) <$> (U.host x.1 s).via fun | .inl y => pure y.idle | .inr z => .ask z .ret
/-- The other oracles as an environment. -/
def side : Env (Side U) (Side.Reply U) := hosted (Env.random U.ν) (Side.answer U) ()
/-- A call of the code U. -/
def spread : (y : RingCall G ⊕ U.Z) → Prog (RingCall G ⊕ Side U) (Two RingCall.Reply (Side.Reply U)) (Two RingCall.Reply U.V y)
  | .inl y => .ask (.inl y) .ret | .inr z => .ask (.inr (.inl z)) .ret
/-- U, with each oracle call of the adversary answered by one call. -/
def toRing : Code (Party G → Bytes) (ByteMove.Reply (G := G)) α (Party G → Bytes) (Two (RingCall.Reply (G := G)) (Side.Reply U)) Bool where
  σ := U.σ
  first i := (U.first i).via (spread U)
  host
    | .fn (.prf key w y), s => if w = label "pair" then .ask (.inl (.ask key y)) fun u => .ret (u, s)
        else .ask (.inr (.inr (s, ⟨.fn (.prf key w y), rfl⟩))) fun u => .ret (u, s)
    | .fn f, s => .ask (.inr (.inr (s, ⟨.fn f, rfl⟩))) fun u => .ret (u, s)
    | .ora z, s => .ask (.inr (.inr (s, ⟨.ora z, rfl⟩))) fun u => .ret (u, s)
    | x, s => (U.host x s).via (spread U)
  last a s := (U.last a s).via (spread U)
variable {U}
/-- The calls that count: reads of the PRF at the label of pair keys, under any key, and the adversary's calls of the other oracles. -/
def counted : RingCall G ⊕ Side U → Bool | .inl (.ask ..) | .inl (.mine ..) | .inl (.theirs ..) | .inr (.inr _) => true | _ => false
/-- A quantum adversary on bytes. -/
abbrev Foe (G : Setup) (α : Type) := Quantum.Attacker (Party G → Bytes) (ByteMove G) ByteMove.Reply α
/-- The adversary under U. Each branch is cut, with the output false, where it would pass n classical calls that count. -/
def ringed (U : Upper G α) (A : Foe G α) (n : ℕ) := (A.inside (toRing U)).trimmed counted false n
/-- The player: the adversary's registers, operations, slots and layers, with all honest code between them. -/
def player (k : Kit G) (U : Upper G α) (A : Foe G α) (n : ℕ) : (box k).Player (Side.Reply U) Bool := (ringed U A n).inside (toBox k (Side.Reply U))
end MoulinHelped.Adaptive.OnBytes.Superposed
