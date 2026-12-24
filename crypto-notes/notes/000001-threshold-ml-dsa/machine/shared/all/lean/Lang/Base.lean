/-! Oracle points and events, shared by the language, the game and the specification. Core Lean only. -/
namespace Threshold

abbrev Bytes := List Nat

/-- The three extendable-output functions. -/
inductive Dom | shake256 | shake128 | cshake
  deriving DecidableEq, Repr, Inhabited

/-- An oracle point: function, input, number of the chunk of 64 bytes in the output stream. -/
abbrev XQ := Dom × Bytes × Nat
abbrev Chunk := Fin 64 → Fin 256
def Chunk.bytes (y : Chunk) : Bytes := (List.finRange 64).map fun i => (y i).val

universe u in
/-- The first n bytes of the stream of d on x, asked chunk by chunk. -/
def xof {m : Type → Type u} [Monad m] (ask : XQ → m Chunk) (d : Dom) (x : Bytes) (n : Nat) : m Bytes := do
  let ys ← (List.range ((n + 63) / 64)).mapM fun j => ask (d, x, j)
  pure ((ys.flatMap Chunk.bytes).take n)

/-- What a call does that can be seen from outside; σ is the type of stores. -/
inductive Ev (σ : Type)
  /-- branch conditions, loop bounds, addresses, lengths, shift amounts, operands of divisions -/
  | leak (words : List Nat)
  /-- a call of an extendable-output function: lengths of the parts of the input, length of the output -/
  | hash (d : Dom) (parts : List Nat) (out : Nat)
  /-- values that turn public -/
  | reveal (words : List Nat)
  /-- atomic durable write of the store -/
  | commit (store : σ)
  /-- a message, with a part for the network and a part for private channels -/
  | reply (pub sec : Bytes)
  /-- an access out of bounds or a result out of range -/
  | fault

/-- Leakage, as opposed to the events that the specification names. -/
def Ev.isLeak {σ : Type} : Ev σ → Bool
  | .leak _ | .hash .. => true
  | _ => false

end Threshold
