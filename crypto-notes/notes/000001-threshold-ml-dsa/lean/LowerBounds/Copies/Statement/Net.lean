import Common.Dist
/-! # Processes, a network attacker, and worlds that do not hear each other

The bounds on capped keys, on restored backups and on prepared nonces rest on one move. The attacker copies the state
of its corrupt parties, runs one copy beside each honest process or group, and lets no message pass between these
worlds. An honest process cannot tell this from a run in which all others are down. This file states that exactly.

A process is one run of an honest party's code. A restart, or a copy started from a stored record, is a further process,
so results on restarts let a record be restored while its old process lives on, and more than once.
The attacker is everything else: the corrupt parties, the coordinator and the network. Keys, stored records, random
oracles and the attacker's coins are fixed first, so they lie in the first states of the processes and in the attacker's
strategy. Honest processes share these and the clock, which is the number of the step, and nothing else. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Function

/-- A network of honest processes. At step `t` the process `who t` reads the clock `t`, its state and one input. It draws fresh
coins, and gives its next state and one output. A process that has nothing to read gets an empty input. -/
structure Net (ι St In Out : Type) where
  who : ℕ → ι
  step : ℕ → St → In → PMF (St × Out)

/-- The states of all processes, with the outputs so far, oldest first. The length of the list is the clock. -/
abbrev Config (ι St Out : Type) := (ι → St) × List Out

/-- How the attacker parts the processes. At step `t` process `i` lies in the world `world t i`. Worlds may split at any time,
and never join again. -/
structure Worlds (ι W : Type) where
  world : ℕ → ι → W
  split : ∀ t i j, world (t + 1) i = world (t + 1) j → world t i = world t j

variable {ι W St In Out : Type}
namespace Net
variable (N : Net ι St In Out)

/-- One step. The attacker `A` reads all outputs so far and chooses the input. -/
def tick (A : List Out → In) (x : Config ι St Out) : PMF (Config ι St Out) :=
  (N.step x.2.length (x.1 (N.who x.2.length)) (A x.2)).map fun r =>
    (update x.1 (N.who x.2.length) r.1, x.2 ++ [r.2])

/-- `n` steps. -/
def run (A : List Out → In) : ℕ → Config ι St Out → PMF (Config ι St Out)
  | 0, x => PMF.pure x
  | n + 1, x => (N.tick A x).bind (run A n)
end Net

namespace Worlds
variable (π : Worlds ι W) (who : ℕ → ι)

/-- The outputs that the world of `i` hears: those of processes that were in the world of `i` when they spoke. -/
def heard (i : ι) (h : List Out) : List (Option Out) :=
  h.mapIdx fun t o => if π.world t (who t) = π.world t i then some o else none

/-- All that lies in the world of `i`: the states of its processes, and what it has heard. -/
def view (i : ι) (x : Config ι St Out) : (ι → Option St) × List (Option Out) :=
  (fun j => if π.world x.2.length j = π.world x.2.length i then some (x.1 j) else none, π.heard who i x.2)

/-- The attacker that plays the strategy `B` in the world of `i` alone, and cuts off all other processes: they get the
empty input `quiet`, and their outputs are not read. `B w` is the corrupt side's strategy in the world `w`. -/
def alone (B : W → List (Option Out) → In) (quiet : In) (i : ι) (h : List Out) : In :=
  if π.world h.length (who h.length) = π.world h.length i then B (π.world h.length i) (π.heard who i h) else quiet

/-- The attacker that plays all worlds at once. Each process is served by the strategy of its own world, on what that
world has heard. Each world starts from the same records of the corrupt parties, so this attacker copies them. -/
def merged (B : W → List (Option Out) → In) (h : List Out) : In :=
  B (π.world h.length (who h.length)) (π.heard who (who h.length) h)
end Worlds

/-- The distribution of two independent draws. -/
def both {α β : Type} (p : PMF α) (p' : PMF β) : PMF (α × β) := p.bind fun a => p'.map fun b => (a, b)

/-- **The merging lemma.** The world of each process has the same distribution when all worlds are played at once as
when it is played alone. -/
def Merging : Prop :=
  ∀ (ι W St In Out : Type) (N : Net ι St In Out) (π : Worlds ι W) (B : W → List (Option Out) → In) (quiet : In)
    (b : ι → St) (n : ℕ) (i : ι),
    (N.run (π.merged N.who B) n (b, [])).map (π.view N.who i) =
      (N.run (π.alone N.who B quiet i) n (b, [])).map (π.view N.who i)

/-- **Twin runs are independent.** Two worlds that are apart from the start run independently, given the first states,
and each has the distribution of its lone run. -/
def Independent : Prop :=
  ∀ (ι W St In Out : Type) (N : Net ι St In Out) (π : Worlds ι W) (B : W → List (Option Out) → In) (quiet : In)
    (b : ι → St) (n : ℕ) (i j : ι), π.world 0 i ≠ π.world 0 j →
    (N.run (π.merged N.who B) n (b, [])).map (fun x => (π.view N.who i x, π.view N.who j x)) =
      both ((N.run (π.alone N.who B quiet i) n (b, [])).map (π.view N.who i))
        ((N.run (π.alone N.who B quiet j) n (b, [])).map (π.view N.who j))
end LowerBounds.Copies
