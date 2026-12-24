import Refine.OwnKeys.Game
import Seed.OwnKeys.Timed.Statement
/-! # Late release in the secrecy game on bytes

The game of Refine.OwnKeys.Game under the votes of Seed.OwnKeys.Timed.Statement, at f = (N - 1) / 3 and T = N - f. The
adversary corrupts at most f parties, fixes a table at a threshold above f and up to its number of slots (Tables gives
f + 1 under the late rule) and schedules votes. Corruption shows the root, and the releases of other contexts are free. An honest vote that obeys the rule and carries the view u shows what the translated release returns on
the voter's root, also for a voter with no slot, for which the code shows zeros. Views count from 0, as in Carries, and
the context cx of u is fixed ahead. Signatures on votes are ideal, and the engine that keeps the rule is outside. -/
noncomputable section
namespace Refine.OwnKeys.OnBytes.Timed
open Aeneas Aeneas.Std Result Rust Classical Finset own_key_timelock
open Common (Prog)
open Seed.OwnKeys.Timed (closed Obeys)
variable {N : ℕ}

/-- The rules of the game on bytes, with a bound f on corrupt parties in place of the test Few. -/
def step (f : ℕ) : Call N → State N → State N
  | .corrupt j, s => Seed.OwnKeys.Timed.step f (.corrupt j : ModelCall N) s
  | .fix tb t, s => if t ≤ #{j | tb j ≠ .none} then Seed.OwnKeys.Timed.step f (.fix tb t : ModelCall N) s else s
  | c, s => c.step s
/-- The two moves that the reduction answers itself. -/
def refused (f : ℕ) : (c : Call N) → State N → Option c.Reply
  | .corrupt j, s => if #(insert j s.opened) ≤ f then none else some none
  | .fix _ t, _ => if f < t then none else some ()
  | _, _ => none
abbrev Adversary (N : ℕ) := Prog (Seed.OwnKeys.Timed.Call N (Call N)) (Seed.OwnKeys.Timed.Call.Reply Call.Reply Word) Bool

variable (hN : N ≤ 128) (k : MlKem) (cx : Long)
/-- The chance that 𝒜 returns true and u has no certificate, when the challenge follows the bit β. -/
def guess (X : Oracles N → Secrets N → Ext) (u : ℕ) (𝒜 : Adversary N) (β : Bool) : ℝ :=
  closed (Obeys (N - (N - 1) / 3)) (N - (N - 1) / 3) u (step ((N - 1) / 3))
    (fun (d : Oracles N × Secrets N) => @answer N hN cx (X d.1 d.2) β d.1 d.2)
    (fun d j => (returned (@table.release (X d.1 d.2) (d.2.root j) cx (index j))).getD 0) 𝒜

/-- Secrecy of the code until the certificate: the bound of OnBytes.Hidden, at the reduction that keeps the log. -/
def HiddenUntil : Prop := 0 < N → ∀ X, (∀ H z, Computes k cx (X H z) H z) → ∀ (u : ℕ) (𝒜 : Adversary N) (q : ℕ),
  𝒜.Calls (Seed.OwnKeys.Timed.Call.marked
    (· matches .announce _ | .seed _ | .expand _ | .mask _ | .wrap _ | .secret _ | .release _ | .verdict ..)) q →
    let ℬ := reduction cx (Seed.OwnKeys.Timed.reduction (N - (N - 1) / 3) u Call.step (refused ((N - 1) / 3)) 𝒜)
    |guess hN cx X u 𝒜 true - guess hN cx X u 𝒜 false| ≤
      ∑ j, (k.cca (Seed.OwnKeys.toCca point k ℬ j) true - k.cca (Seed.OwnKeys.toCca point k ℬ j) false) + N * k.fails +
        (3 * N + 2) * q / 2 ^ 256 + q / 3329 ^ 21 + (q + 3329 ^ 21) / 2 ^ 512
end Refine.OwnKeys.OnBytes.Timed
