import Gyre.Party.Many.Witness.World
import Gyre.Party.Many.Witness.Carried
/-! # Witness and control for the game on bytes with many records

Each run is a fixed list of moves with no call of the hash. The chance is over the table, the seeds and the fresh bytes, and it is very small, since
the moves name the bytes that one outcome of these makes true. The KEM has one fixed secret, and each identity signature verifies. -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common
open Gyre.Party.Witness (toy decoder)
variable (H : Bytes → Out) (E : Rho → Mat) {Ends : Rho → Prop} (hE : ∀ rho, Ends rho) (w : Bool)
include hE

/-- Witness, for either width. Four honest parties sign link keys and make a key at 3 of 4. They move it to a record at 5 of 6 with one of
them, four newcomers and one key that is not honest. Each honest member of that record stores a share of the same secret under a new name.
This is the proof's run. The claim states what `Carried` holds, and `signs_moved` states the whole list of moves. -/
theorem moves_key (out) : ∃ l enc₀, l.length ≤ 146 ∧
    Premises w (setup w) toy 16 decoder enc₀ (script l out) (2 ^ 128) (2 ^ 40) (2 ^ 100) (2 ^ 100) 6 ∧
    0 < odds (cast w) w H E Ends (script l out) fun _ s => ∃ k old new P Q, Carried (cast w) w H E Ends l s k old new P Q :=
  (good_cast H E hE w).moves out
/-- Control. An adversary that meets the premises wins on any message under the name that has moved, with one key generation and no attempt to
sign. It holds a signature under one fixed key, which the parties make by luck. -/
theorem winnable (m : Bytes) : ∃ l name σ enc₀, l.length ≤ 146 ∧
    Premises w (setup w) toy 16 decoder enc₀ (script l (name, m, σ)) (2 ^ 128) (2 ^ 40) (2 ^ 100) (2 ^ 100) 6 ∧
    0 < odds (cast w) w H E Ends (script l (name, m, σ)) (fun y s => ∃ k old new P Q e, Carried (cast w) w H E Ends l s k old new P Q ∧
      y.1 = new.name ∧ Won (cast w) H E Ends 1 0 y s e ∧ e.record = second old.name ∧ e.root = old.name) ∧
    0 < game (setup w) toy 16 (fun g => machine (oracles toy g) H E Ends decoder) w H E 1 0 (script l (name, m, σ)) :=
  (good_cast H E hE w).wins m
end Gyre.Party.Many.Witness
