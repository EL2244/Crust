import Seed.Statement.Game
import Seed.Statement.Timelock
/-! # The timelock end to end: a sealed message to a keyed row stays secret until the row opens

The game joins Seed.Statement.Game and Seed.Statement.Timelock, over F = Z_3329. Each keyed row of a session gets a key
from ideal shared values a and ω (Seed.Statement.Keys). The adversary plays the seed's game (but for its tests,
which this game does not offer) and sees each keyed row's squares, ω, t and offset pack(s) - tail, where the tail is
read from P_v(0). The keys of a row that is not named show its tail in the seed's game, so it can no longer be named. The
adversary names one keyed row, which then counts as a tested tail of the seed's game (so the rule Safe keeps it closed),
and asks for a challenge and verdicts on it. The row is named before its squares, ω, t and offset are seen. The protocol publishes all
offsets at once, so an adversary there picks its row after seeing them; a reduction that guesses the row pays a factor of
the number of keyed rows (Seed.Statement.LockAdaptive). One message is sealed to the named row, and
Seed.Statement.LockMany treats many messages and rows. The reductions draw random oracles' tables
whole for brevity, and Seed.Statement.Lazy shows them the same as reductions that draw lazily. -/
noncomputable section
namespace Seed.Setup
open Classical Common Seed.Keys
variable {S U V P K Y Lb C : Type} (p : Setup Zp S U V P) (k : Timelock.Kem C)

/-- The first 205 values of a tail, zeros past its end. -/
def tail205 {v : V} (y : p.Tail v) : Fin 205 → Zp := fun i => if h : i.val < p.t v then y ⟨i, h⟩ else 0

variable (K Lb C) in
inductive LockCall
  | game (x : p.Call K) | keys (s : S) (v : V) | name (s : S) (v : V) | seal (u : Timelock.Call Lb C)
variable {p} (Y) in
abbrev LockCall.Reply : p.LockCall K Lb C → Type
  | .game x => x.Reply Y
  | .keys .. => Option ((Fin 8224 → Zp) × Option ((Fin 44 → Zp) × Keys.Vec × (Fin 205 → Zp)))
  | .name .. => Bool
  | .seal u => u.Reply

variable (K Lb) in
/-- The seed's game state, the named row and the challenge held. -/
structure LockState where
  game : p.State K := {}
  named : Option (S × V) := none
  held : Timelock.Held Lb := none

/-- The draws: the seed's game, each row's shared values a and ω, and the seal's message, bit and tables. -/
abbrev LockDraws (K Y Lb C : Type) := p.Draws K Y × (S → V → (Fin 8224 → Zp) × (Fin 44 → Zp)) × Timelock.Word × Bool ×
  Timelock.Tables Lb C

variable {p}
/-- The key of a row, if its values give one. -/
def rowKey (d : p.LockDraws K Y Lb C) (s : S) (v : V) : Option (Timelock.Ek × Keys.Vec) :=
  (secret (d.2.1 s v).1).map (k.keyOf (rho (d.2.1 s v).2))

/-- A call's step. The seed's tests are refused. Keys of a row that is not named show its tail. Naming a row tests its
tail in the seed's game, and holds only if the game takes the test. -/
def lockStep (keyed : V → Prop) (x : p.LockCall K Lb C) (σ : p.LockState K Lb) : p.LockState K Lb := match x with
  | .game (.testSeed ..) | .game (.testTail ..) => σ
  | .game y => { σ with game := step σ.game Safe y }
  | .keys s v => if ¬ keyed v ∨ σ.named = some (s, v) then σ else { σ with game := step σ.game Safe (.tail s v) }
  | .name s v => if σ.named = none ∧ keyed v then
      let g := step σ.game Safe (.testTail s v)
      if (s, v) ∈ g.tailTests then { σ with game := g, named := some (s, v) } else σ else σ
  | .seal u => { σ with held := if σ.named.isSome then u.step σ.held else σ.held }

/-- The answer on the state that the call leaves, with the challenge held before it. keyed says which rows have keys. -/
def lockReply (keyed : V → Prop) (d : p.LockDraws K Y Lb C) (σ : p.LockState K Lb) :
    (x : p.LockCall K Lb C) → x.Reply Y
  | .game (.testSeed ..) => none
  | .game (.testTail ..) => none
  | .game y => reply σ.game true d.1 y
  | .keys s v => if keyed v ∧ ((s, v) ∈ σ.game.tails ∨ σ.named = some (s, v)) then
      (σ.game.deal s).map fun D => ((fun i => (d.2.1 s v).1 i * (d.2.1 s v).1 i),
        (rowKey k d s v).map fun y => ((d.2.1 s v).2, y.1.2, pack y.2 - tail205 p (point d.1 s D v 0).2)) else none
  | .name .. => σ.named.isSome
  | .seal u => match σ.named with
    | some (s, v) => Timelock.answer k (d.2.1 s v).1 (d.2.1 s v).2 (((rowKey k d s v).map (·.1.2)).getD 0)
        (k.encaps (((rowKey k d s v).map (·.1)).getD 0) d.2.2.1) d.2.2.2.1 d.2.2.2.2 σ.held u
    | none => match u with
      | .tag y => d.2.2.2.2.1 y | .mask y => d.2.2.2.2.2.1 y | .reject y => d.2.2.2.2.2.2 y | .start => (0, none)
      | .challenge .. => none | .verdict .. => none

variable [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
  [Fintype C] [Fintype Lb]
instance : Finite (p.LockDraws K Y Lb C) := by
  have : Finite (S → V → (Fin 8224 → Zp) × (Fin 44 → Zp)) := Pi.finite
  have : Finite (Timelock.Tables Lb C) := inferInstance
  exact inferInstance
instance : Fintype (p.LockDraws K Y Lb C) := .ofFinite _
abbrev LockAdversary (p : Setup Zp S U V P) (K Y Lb C : Type) := Prog (p.LockCall K Lb C) (LockCall.Reply Y) Bool
/-- The chance that the adversary guesses the bit. -/
def lockWin (keyed : V → Prop) (𝒜 : p.LockAdversary K Y Lb C) : ℝ :=
  chance (fun d x σ => (lockReply k keyed d { lockStep keyed x σ with held := σ.held } x, lockStep keyed x σ)) {} 𝒜
    fun b d _ => b = d.2.2.2.1

/-! ## The two reductions -/
/-- Own draws of a reduction for the keys and the seal. -/
abbrev KeyDraws (S V Lb C : Type) := (S → V → (Fin 8224 → Zp) × (Fin 44 → Zp)) × Timelock.Word × Bool × Timelock.Tables Lb C
instance : Finite (KeyDraws S V Lb C) := by
  have : Finite (S → V → (Fin 8224 → Zp) × (Fin 44 → Zp)) := Pi.finite
  exact inferInstance
instance : Fintype (KeyDraws S V Lb C) := .ofFinite _

/-- The adversary of the seed's game that plays the lock for 𝒜 with its own keys and seal. Naming a row asks the game
to test its tail, and the offset of the named row reads the answer. It says whether 𝒜 guessed its bit. -/
def toGame (keyed : V → Prop) (𝒜 : p.LockAdversary K Y Lb C) : p.Adversary K Y Bool := do
  let e ← sample (unif (KeyDraws S V Lb C))
  let key (s : S) (v : V) := (secret (e.1 s v).1).map (k.keyOf (rho (e.1 s v).2))
  let shown (s : S) (v : V) (τ : Fin 205 → Zp) : (Fin 8224 → Zp) × Option ((Fin 44 → Zp) × Keys.Vec × (Fin 205 → Zp)) :=
    ((fun i => (e.1 s v).1 i * (e.1 s v).1 i), (key s v).map fun y => ((e.1 s v).2, y.1.2, pack y.2 - τ))
  let r ← 𝒜.serve (fun x (st : Option (S × V) × (Fin 205 → Zp) × Timelock.Held Lb) => match x with
    | .game (.testSeed ..) => pure (none, st)
    | .game (.testTail ..) => pure (none, st)
    | .game y => (·, st) <$> call y
    | .keys s v => if ¬ keyed v then pure (none, st) else
        if st.1 = some (s, v) then pure (some (shown s v st.2.1), st)
        else (fun τ : Option (p.Tail v) => (τ.map fun τ' => shown s v (tail205 p τ'), st)) <$>
          call (Q := p.Call K) (R := Call.Reply Y) (Call.tail s v)
    | .name s v => if st.1 = none ∧ keyed v then
        (fun τ : Option (p.Tail v) => match τ with
          | some τ' => (true, some (s, v), tail205 p τ', st.2.2)
          | none => (false, st)) <$> call (Q := p.Call K) (R := Call.Reply Y) (Call.testTail s v)
        else pure (st.1.isSome, st)
    | .seal u => match st.1 with
      | some (s, v) => pure (Timelock.answer k (e.1 s v).1 (e.1 s v).2 (((key s v).map (·.1.2)).getD 0)
          (k.encaps (((key s v).map (·.1)).getD 0) e.2.1) e.2.2.1 e.2.2.2 st.2.2 u, st.1, st.2.1, u.step st.2.2)
      | none => pure (match u with
          | .tag y => e.2.2.2.1 y | .mask y => e.2.2.2.2.1 y | .reject y => e.2.2.2.2.2 y | .start => (0, none)
          | .challenge .. => none | .verdict .. => none, st)) (none, 0, none)
  pure (r.1 == e.2.2.1)

/-- The adversary of the seal's game that plays the lock for 𝒜 with its own seed's game and keys, the seal's key on the
named row and a uniform offset there. It forwards the seal's hashes always, and its other calls once a row is named. -/
def toTimelock (keyed : V → Prop) (𝒜 : p.LockAdversary K Y Lb C) : Prog (Timelock.Call Lb C) Timelock.Call.Reply Bool := do
  let e ← sample (unif (p.Draws K Y × KeyDraws S V Lb C × (Fin 205 → Zp)))
  let d : p.LockDraws K Y Lb C := (e.1, e.2.1.1, 0, false, e.2.1.2.2.2)
  let r ← 𝒜.serve (fun x (σ : p.LockState K Lb) => match x with
    | .seal u => (·, lockStep keyed x σ) <$> (if σ.named.isSome then call u else match u with
        | .start => pure (0, none) | .challenge .. => pure none | .verdict .. => pure none
        | .tag y => call (Timelock.Call.tag y) | .mask y => call (Timelock.Call.mask y) | .reject y => call (Timelock.Call.reject y))
    | .keys s v => if σ.named = some (s, v) ∧ keyed v then
        (fun st : (Fin 8224 → Zp) × Option ((Fin 44 → Zp) × Keys.Vec) =>
          ((σ.game.deal s).map fun _ => (st.1, st.2.map fun y => (y.1, y.2, e.2.2)), σ)) <$>
          call (Q := Timelock.Call Lb C) (R := Timelock.Call.Reply) Timelock.Call.start
        else
          let y : p.LockCall K Lb C := .keys s v
          pure (lockReply k keyed d { lockStep keyed y σ with held := σ.held } y, lockStep keyed y σ)
    | x => pure (lockReply k keyed d { lockStep keyed x σ with held := σ.held } x, lockStep keyed x σ)) {}
  pure r.1

/-- The lock's advantage is at most the seed's game's advantage of toGame plus the seal's advantage of toTimelock, when
keyed rows have tails of 205 values or more. -/
def LockClaim (keyed : V → Prop) : Prop := (∀ v, keyed v → 205 ≤ p.t v) → ∀ 𝒜 : p.LockAdversary K Y Lb C,
  |lockWin k keyed 𝒜 - 1 / 2| ≤ |play Safe true (toGame k keyed 𝒜) (fun b _ _ => b = true) -
    play Safe false (toGame k keyed 𝒜) (fun b _ _ => b = true)| + |Timelock.win k (toTimelock k keyed 𝒜) - 1 / 2|

/-- Marks the calls to the seed's game that o marks. -/
def onGame (o : p.Call K → Bool) : p.LockCall K Lb C → Bool | .game y => o y | _ => false
/-- Marks the calls to the seal's game that o marks. -/
def onTimelock (o : Timelock.Call Lb C → Bool) : p.LockCall K Lb C → Bool | .seal u => o u | _ => false

variable (p K Y Lb) in
/-- The timelock end to end, in the adversary's own counts: n bounds its calls of H(key; ·) and H(pad; ·), m those of
H(seed; ·), r its verdicts, and h its calls of H(tag; ·), H(mask; ·) and H(reject; ·) with the verdicts. The bound is the
seed's game's and the seal's, the latter for the written-out adversary toTimelock. -/
def LockEndToEnd (keyed : V → Prop) (N : ℕ) (ε : ℝ) : Prop := p.Ok N ε → (∀ v, keyed v → 205 ≤ p.t v) →
  ∀ (𝒜 : p.LockAdversary K Y Lb C) (n m h r : ℕ),
    𝒜.Calls (onGame (· matches .hashKey .. | .hashPad ..)) n → 𝒜.Calls (onGame (· matches .hashSeed ..)) m →
    𝒜.Calls (onTimelock (· matches .tag _ | .mask _ | .reject _ | .verdict ..)) h → 𝒜.Calls (onTimelock (· matches .verdict ..)) r →
      let ℬ := toTimelock k keyed 𝒜
      |lockWin k keyed 𝒜 - 1 / 2| ≤ (n + Fintype.card S * N ^ 2) / Fintype.card K + m / Fintype.card Zp ^ p.a +
        (1 / 2 ^ 261 + |Timelock.cca k (Timelock.toCca k ℬ) true - Timelock.cca k (Timelock.toCca k ℬ) false| +
          |Timelock.cca k (Timelock.toFind k ℬ) true - Timelock.cca k (Timelock.toFind k ℬ) false| + Timelock.advG k ℬ + Timelock.advPrf k ℬ +
          Timelock.fails k + Timelock.failsStock k + 2 * (r + h) / 2 ^ 256)
end Seed.Setup
