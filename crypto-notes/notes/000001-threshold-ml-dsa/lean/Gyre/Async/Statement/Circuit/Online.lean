import Gyre.Async.Statement.Circuit.Signing
import Gyre.Online.Statement
/-! # From the game of the signing circuit to the online game

This module turns an adversary of the game of the signing circuit into a forger of the online game (`Gyre.Online`).
The forger runs the preparation of each attempt itself and answers the calls of the hash with the function `H`. When
the adversary gives a prepared attempt its message, the forger sends the opened value D and the message to the online
game. It then passes the answer on to the adversary one opening at a time. -/
open Gyre.Async.Arith Common Common.Coin
noncomputable section
namespace Gyre.Async.Circuit
variable {Q α : Type} {R : Q → Type} (H : Bytes → Out)
/-- Turns a program with coin tosses and hash calls into a program that draws and computes. Each coin with bound `n`
becomes a uniform draw from `Fin (n + 1)`, and each hash call on `x` receives `H x`. -/
def drawn : Coin.P α → Common.Prog Q R α
  | .ret a => .ret a
  | .coin n k => .draw (Common.unif (Fin (n + 1))) fun i => drawn (k i)
  | .ask x k => drawn (k (H x))
/-- Gives the message of a forgery together with its signature, built from `ct`, `z` and `h`. -/
def pair (f : Forgery) : Bytes × Common.Sig := (f.msg, ⟨f.ct, f.z, f.h⟩)
/-- Runs an adversary against the online game, where `ts` holds the current state of each attempt, of type `Attempt`.
Coins become uniform draws, and hash calls receive the value of `H`. A step call on attempt `i` runs `next` on its
state, returns the result to the adversary and stores the new state of attempt `i`.

A message call with message `m` on a prepared attempt `i` sends the opened value `d` and `m` to the online game. The
forger reduces the second part of the answer modulo q and passes the answer to `shown`. It returns the result to the
adversary and stores the new state of attempt `i`. A message call on an attempt that is not prepared receives the
empty reply. At the end the run returns the message and signature of the forgery. -/
def online : Coin.Prog Call Call.Reply Forgery → (ℕ → Attempt) →
    Common.Prog (Empty ⊕ Gyre.Online.Ask) (Common.Two (fun _ => Unit) fun _ => Gyre.Online.Shown) (Bytes × Common.Sig)
  | .ret f, _ => .ret (pair f)
  | .coin n k, ts => .draw (Common.unif (Fin (n + 1))) fun i => online (k i) ts
  | .ask (.hash x) k, ts => online (k (H x)) ts
  | .ask (.step i) k, ts => drawn H (next Coin.call (ts i)) >>= fun r => online (k r.1) (Function.update ts i r.2)
  | .ask (.message i m) k, ts => match ts i with
    | .ret (some r) => .ask (.inr (r.d, m)) fun s => drawn H (next Coin.call (shown r.d s.1 (s.2.map Common.modq))) >>= fun r =>
        online (k r.1) (Function.update ts i r.2)
    | _ => online (k []) ts
/-- Builds the forger of the online game from the adversary `𝒜`, for the plain key generation with hash `H` and matrix
expansion `E`. On the public key `pk`, the forger runs `online` on `𝒜` and starts every attempt at `prepare pk.1.2`. -/
def toOnline (E : Seed → Arith.Mat) (𝒜 : Attacker) : Gyre.Online.Forger (.plain H E) := fun pk =>
  online H (𝒜 pk.1.1 pk.1.2 pk.2 []) fun _ => prepare pk.1.2
/-- For every `H`, `E` and adversary `𝒜`, the forger `toOnline H E 𝒜` wins the online game in the plain world exactly as
often as `𝒜` wins the circuit's game. This holds in the ordinary form and in the strong form. Whenever `Gives 𝒜 N`
holds, `Starts` holds for the forger with the same `N`, so the forger starts one attempt for each message. -/
def Online : Prop := ∀ H E 𝒜, let W := Common.World.plain H E
  PrH H (keyed wins E 𝒜) = W.Pr (Gyre.Online.game W false (toOnline H E 𝒜)) ∧
  PrH H (keyed winsStrongly E 𝒜) = W.Pr (Gyre.Online.game W true (toOnline H E 𝒜)) ∧
  ∀ N, Gives 𝒜 N → Gyre.Online.Starts W (toOnline H E 𝒜) N
end Gyre.Async.Circuit
