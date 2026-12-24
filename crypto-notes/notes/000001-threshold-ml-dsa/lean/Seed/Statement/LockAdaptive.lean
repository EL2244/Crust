import Seed.Statement.Lock
/-! # The timelock when the row is picked after all offsets are seen

The protocol publishes the offsets of all keyed rows at once. In this game the adversary sees the squares, ω, t and
offset of any keyed row at any time after its dealing, with the true tail, and this changes nothing in the seed's game.
It names its row when it likes. From then on the row counts as a tested tail of the seed's game, so it must be closed
when it is named and the rule Safe keeps it closed. All else is as in Seed.Statement.Lock: one named row, one challenge,
and verdicts on the named row alone.

The reduction to the game of Seed.Statement.Lock guesses the row among the keyed rows of all sessions. A row that is
closed when it is named was closed all along, so on the runs that name the guessed row the reduction plays the game
exactly, and on the others it answers with a coin. As there, reductions draw random oracles' tables whole, and
Seed.Statement.Lazy shows them the same as reductions that draw lazily. -/
noncomputable section
namespace Seed.Setup
open Classical Common Seed.Keys
variable {S U V P K Y Lb C : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop)

/-- A call's step. Keys change nothing, and other calls step as in the lock. -/
def lateStep : p.LockCall K Lb C → p.LockState K Lb → p.LockState K Lb
  | .keys .., σ => σ
  | x, σ => lockStep keyed x σ

/-- A call's answer. Each keyed row of a session with its dealing shows its keys, and other calls are answered as in the
lock. -/
def lateReply (d : p.LockDraws K Y Lb C) (σ : p.LockState K Lb) : (x : p.LockCall K Lb C) → x.Reply Y
  | .keys s v => if keyed v then (σ.game.deal s).map fun D => ((fun i => (d.2.1 s v).1 i * (d.2.1 s v).1 i),
      (rowKey k d s v).map fun y => ((d.2.1 s v).2, y.1.2, pack y.2 - tail205 p (point d.1 s D v 0).2)) else none
  | x => lockReply k keyed d σ x

variable (S) in
/-- The keyed rows of all sessions. S names the sessions that are run, fixed ahead, and not all possible session ids. -/
abbrev KeyedRow := {y : S × V // keyed y.2}

variable [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
  [Fintype C] [Fintype Lb]
/-- The chance that the adversary guesses the bit. -/
def lateWin (𝒜 : p.LockAdversary K Y Lb C) : ℝ :=
  chance (fun d x σ => (lateReply k keyed d { lateStep keyed x σ with held := σ.held } x, lateStep keyed x σ)) {} 𝒜
    fun b d _ => b = d.2.2.2.1

/-- A call to the lock. -/
def askLock (x : p.LockCall K Lb C) : Prog (p.LockCall K Lb C) (LockCall.Reply Y) (x.Reply Y) := call x

/-- How the reduction with the guess g answers one call of 𝒜, on the state σ of this file's game, which the calls alone
fix. It names g in the lock before it asks for g's keys and when 𝒜 names g, answers names from σ, and passes on the
seal's hashes always and its other calls once 𝒜 has named a row. -/
def guessReply (g : S × V) (σ : p.LockState K Lb) :
    (x : p.LockCall K Lb C) → Prog (p.LockCall K Lb C) (LockCall.Reply Y) (x.Reply Y)
  | .game y => askLock (.game y)
  | .keys s v => if (s, v) = g then askLock (.name s v) >>= fun _ => askLock (.keys s v) else askLock (.keys s v)
  | .name s v => let named := (lateStep keyed (.name s v : p.LockCall K Lb C) σ).named.isSome
      if (s, v) = g then (fun _ => named) <$> askLock (.name s v) else pure named
  | .seal u => if σ.named.isSome then askLock (.seal u) else match u with
      | .start => pure (0, none) | .challenge .. => pure none | .verdict .. => pure none
      | .tag y => askLock (.seal (.tag y)) | .mask y => askLock (.seal (.mask y))
      | .reject y => askLock (.seal (.reject y))

variable [Nonempty (KeyedRow S keyed)]
/-- The adversary of the lock that guesses a keyed row, runs 𝒜 once, and gives 𝒜's bit if 𝒜 named that row and a coin
if not. -/
def toLock (𝒜 : p.LockAdversary K Y Lb C) : Prog (p.LockCall K Lb C) (LockCall.Reply Y) Bool := do
  let e ← sample (unif (KeyedRow S keyed × Bool))
  let r ← 𝒜.serve (fun x σ => (·, lateStep keyed x σ) <$> guessReply keyed e.1.1 σ x) {}
  pure (if r.2.named = some e.1.1 then r.1 else e.2)

variable (p K Y Lb) in
/-- Picking the row late multiplies the advantage by the number of keyed rows, exactly. -/
def LateClaim : Prop := ∀ 𝒜 : p.LockAdversary K Y Lb C,
  lateWin k keyed 𝒜 - 1 / 2 = Fintype.card (KeyedRow S keyed) * (lockWin k keyed (toLock keyed 𝒜) - 1 / 2)

variable (p K Y Lb) in
/-- The timelock from the seed's game to ML-KEM, with the row picked late among at most R keyed rows, in the adversary's
own counts of calls (as in LockEndToEnd). The dealing, the capsules and the draws of keys stay ideal,
and the term for H(seed; ·) is idle, since no seed is tested (LockMany drops it). The seal's terms are those of the written-out adversary toTimelock (toLock 𝒜). -/
def LateEndToEnd (N R : ℕ) (ε : ℝ) : Prop := p.Ok N ε → (∀ v, keyed v → 205 ≤ p.t v) →
  Fintype.card (KeyedRow S keyed) ≤ R → ∀ (𝒜 : p.LockAdversary K Y Lb C) (n m h r : ℕ),
    𝒜.Calls (onGame (· matches .hashKey .. | .hashPad ..)) n → 𝒜.Calls (onGame (· matches .hashSeed ..)) m →
    𝒜.Calls (onTimelock (· matches .tag _ | .mask _ | .reject _ | .verdict ..)) h →
    𝒜.Calls (onTimelock (· matches .verdict ..)) r →
      let ℬ := toTimelock k keyed (toLock keyed 𝒜)
      |lateWin k keyed 𝒜 - 1 / 2| ≤ R * ((n + Fintype.card S * N ^ 2) / Fintype.card K + m / Fintype.card Zp ^ p.a +
        (1 / 2 ^ 261 + |Timelock.cca k (Timelock.toCca k ℬ) true - Timelock.cca k (Timelock.toCca k ℬ) false| +
          |Timelock.cca k (Timelock.toFind k ℬ) true - Timelock.cca k (Timelock.toFind k ℬ) false| +
          Timelock.advG k ℬ + Timelock.advPrf k ℬ + Timelock.fails k + Timelock.failsStock k + 2 * (r + h) / 2 ^ 256))
end Seed.Setup
