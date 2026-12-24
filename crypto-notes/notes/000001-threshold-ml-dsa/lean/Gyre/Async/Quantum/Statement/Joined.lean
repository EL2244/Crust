import Gyre.Async.Quantum.Statement.BuiltTwo
import Gyre.Async.Quantum.Statement.Counts
/-! # One claim for the quantum adversary itself, where a game takes programs with coins

This module defines when a family of classical programs with coins stands for a quantum adversary within a distance η
(`Stands`). It also defines when such programs meet a claim for every positive η (`Joined`). The games here take these
programs as their input. -/
open Common.Coin
noncomputable section
namespace Quantum
open Classical Common
variable {I Q α : Type} {R : Q → Type}
/-- The program family `c` stands for the adversary `A` within `η`.

- An adversary `B` plays `c` and has the registers, routines and counts of `A`.
- For each input, `c` lies within `η` of the shadow of `A`.
- For each input, `c` makes at most `a` calls of queries on which `o` is false, that is, it sends at most `a`
messages.
- For each game in which `A` has probability `x`, the probability that the game on `c` outputs true lies within `η` of
`x`.

Each solver that is built from the programs has a wrapper `w` that witnesses this for all program families. The solver
on any family equals the run of `w` on it. When the premise `P` holds, that run keeps within the counts of `w` and
within `n` calls.

On `c`, the solver has the distribution of the quantum program that `w` makes of `B`. It lies within `η` of the
quantum program that `w` makes of `A`. Both wrapped adversaries have `q` slots in `d` layers and routines of `j * k`
calls. When `P c` holds, the program made of `B` makes at most `n + k * h` classical calls of the problem's oracles.
No clause counts the calls of the program made of `A`. -/
structure Attacker.Stands (A : Attacker I Q R α) (o : Q → Bool) (j q d h a : ℕ) (η : ℝ) (B : Attacker I Q R α)
    (c : I → Coin.Prog Q R α) : Prop where
  like : A.Like B
  plays : B.Plays c
  near : ∀ i, Nearby η (A.shadow i) (ofCoins (c i))
  sends : ∀ i, (c i).Calls (!o ·) a
  games : ∀ (G : Type) (RG : G → Type) ν F x, A.ChanceIn (RG := RG) o ν F x →
    |x - (lazy ν (F c) (fun _ => none) true).toReal| ≤ η
  solvers : ∀ (G β : Type) (RG : G → Type) (K : Keeps R RG) mark k n P (F : (I → Coin.Prog Q R α) → Common.Prog G RG β),
    BuiltTwo K o mark k n P (fun c i => ofCoins (c i)) F → ∃ w : Wrap K I α β, w.Ok o mark k ∧
      (∀ c', let p i := ofCoins (c' i)
        Same (F c') (w.run p) ∧ (P c' → w.Counted o mark p (Nat.card K.Z + n) ∧ w.Calls o mark p n)) ∧
      Same (F c) (aside K.ν ((B.wrap w).shadow ())) ∧ Nearby η (F c) (aside K.ν ((A.wrap w).shadow ())) ∧
      (∀ D ∈ [A, B], (D.wrap w).Meets (fun _ => false) (Law.Plain (Sum.elim mark fun _ => true) · (j * k)) q d 0) ∧
      (P c → ((B.wrap w).tree ()).Live (Sum.elim mark fun _ => false) B.start (n + k * h))
/-- For each `η > 0`, some adversary `B` and some program family `c` stand for `A` within `η`, and `c` meets the claim. -/
def Attacker.Joined (A : Attacker I Q R α) (o : Q → Bool) (j q d h a : ℕ) (claim : (I → Coin.Prog Q R α) → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ B c, A.Stands o j q d h a η B c ∧ claim c
end Quantum
