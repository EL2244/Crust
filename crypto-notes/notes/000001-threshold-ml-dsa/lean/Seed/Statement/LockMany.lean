import Seed.Statement.LockAdaptive
/-! # The timelock with many messages and many rows

The adversary plays the seed's game (but for its tests) and sees the squares, ω, t and offset of any keyed row after its
dealing, with the true tail. It names rows when it likes, and a named row counts as a tested tail of the seed's game, so
the rule Safe keeps it closed. It asks for up to Q challenges on named rows: each seals the first or the second of two
messages, by one bit for all. It asks for verdicts on any keyed row, named or not, for any label and bytes but those of
a challenge on that row. H(reject; ·) reads the session and the row, as in the specification. Labels are free, so they
may repeat across rows.

The reduction to Seed.Statement.Lock picks a challenge and guesses its row. What is ideal is as there: the dealing, the
capsules and the shared values behind each key, so no statement joins many messages to keys from a batch or to real
capsules. The run ends before any challenged row opens: a bit for each row with later openings, and openings of related
messages, are outside. Senders are honest and adversaries classical. The factor Q R also falls on the failure rates,
whose sum passes 2^-128 at Q R = 2^45.8, and R counts the keyed rows of all sessions. The reduction draws two random
oracles' tables whole for brevity, and Seed.Statement.Lazy shows it the same as one that draws them lazily. -/
noncomputable section
namespace Seed.Setup
open Classical Common Seed.Keys Seed.Timelock
variable {S U V P K Y Lb C : Type} (p : Setup Zp S U V P) (k : Timelock.Kem C) (keyed : V → Prop) {Q : ℕ}

variable (K Lb C) in
inductive ManyCall
  | game (x : p.Call K) | keys (s : S) (v : V) | name (s : S) (v : V)
  | challenge (s : S) (v : V) (l : Lb) (M₀ M₁ : Word) | verdict (s : S) (v : V) (l : Lb) (b : Sent C)
  | tag (x : Word × Lb × C × Word) | mask (x : Word × Timelock.Tag) | reject (s : S) (v : V) (u : Fin 205 → Zp)
/-- What a row shows of its key: the squares and, if they give a key, ω, t and the offset. -/
abbrev Shown := (Fin 8224 → Zp) × Option ((Fin 44 → Zp) × Keys.Vec × (Fin 205 → Zp))
variable {p} (Y) in
abbrev ManyCall.Reply : p.ManyCall K Lb C → Type
  | .game x => x.Reply Y | .keys .. => Option Shown | .name .. => Bool
  | .challenge .. => Option (Sent C) | .verdict .. => Option Word
  | .tag _ => Timelock.Tag | .mask _ => Word | .reject .. => Word

variable (K Lb C) in
/-- The seed's game state, and the row, label and bytes of each challenge in order. -/
structure ManyState where
  game : p.State K := {}
  sent : List ((S × V) × Lb × Sent C) := []

variable (K Y Lb C Q) in
/-- The draws: the seed's game, each row's shared values a and ω, the senders' coins, and the three hashes. -/
structure ManyDraws where
  game : p.Draws K Y
  rows : S → V → (Fin 8224 → Zp) × (Fin 44 → Zp)
  coins : Fin Q → Word
  tag : Word × Lb × C × Word → Timelock.Tag
  mask : Word × Timelock.Tag → Word
  reject : S → V → (Fin 205 → Zp) → Word

variable {p}
namespace ManyDraws
variable (d : p.ManyDraws K Y Lb C Q) (s : S) (v : V)
def key : Option (Ek × Keys.Vec) := (secret (d.rows s v).1).map (k.keyOf (rho (d.rows s v).2))
def tables : Tables Lb C := (d.tag, d.mask, d.reject s v)
end ManyDraws

/-- Naming a keyed row tests its tail in the seed's game, and holds only if the game takes the test. -/
def nameRow (s : S) (v : V) (σ : p.ManyState K Lb C) : Bool × p.ManyState K Lb C :=
  if keyed v then let g := step σ.game Safe (.testTail s v); (decide ((s, v) ∈ g.tailTests), { σ with game := g })
  else (false, σ)

/-- The answer and the next state. side says which message challenge i seals. -/
def manyHost (side : Fin Q → Bool) (d : p.ManyDraws K Y Lb C Q) :
    (x : p.ManyCall K Lb C) → p.ManyState K Lb C → x.Reply Y × p.ManyState K Lb C
  | .game (.testSeed ..), σ => (none, σ)
  | .game (.testTail ..), σ => (none, σ)
  | .game y, σ => (reply (step σ.game Safe y) true d.game y, { σ with game := step σ.game Safe y })
  | .keys s v, σ => (if keyed v then (σ.game.deal s).map fun D => (fun i => (d.rows s v).1 i * (d.rows s v).1 i,
      (d.key k s v).map fun y => ((d.rows s v).2, y.1.2, pack y.2 - tail205 p (point d.game s D v 0).2)) else none, σ)
  | .name s v, σ => nameRow keyed s v σ
  | .challenge s v l M₀ M₁, σ => if h : σ.sent.length < Q ∧ (s, v) ∈ σ.game.tailTests then
      match d.key k s v with
      | some y =>
        let b := sealMsg (d.tables s v) (k.encaps y.1 (d.coins ⟨_, h.1⟩)) l (if side ⟨_, h.1⟩ then M₁ else M₀)
        (some b, { σ with sent := σ.sent ++ [((s, v), l, b)] })
      | none => (none, σ)
    else (none, σ)
  | .verdict s v l b, σ => (if keyed v ∧ σ.game.deal s ≠ none ∧ ((s, v), l, b) ∉ σ.sent then
      (d.key k s v).bind fun y => verdict k (d.tables s v) y l b else none, σ)
  | .tag x, σ => (d.tag x, σ)
  | .mask x, σ => (d.mask x, σ)
  | .reject s v u, σ => (d.reject s v u, σ)

/-! ## The reduction -/
/-- The reduction's own draws: the senders' coins, H(seed; ·) and H(reject; ·) on the rows that it does not guess. -/
abbrev OwnDraws (p : Setup Zp S U V P) (Y : Type) (Q : ℕ) :=
  (Fin Q → Word) × (S → U → p.Head → Y) × (S → V → (Fin 205 → Zp) → Word)
abbrev LockProg (p : Setup Zp S U V P) (K Y Lb C : Type) := Prog (p.LockCall K Lb C) (LockCall.Reply Y)
/-- A call to the lock, which first names the row if it is the guess g. -/
def askOn (g : S × V) (s : S) (v : V) (x : p.LockCall K Lb C) : LockProg p K Y Lb C (x.Reply Y) :=
  if (s, v) = g then askLock (.name s v) >>= fun _ => askLock x else askLock x
/-- Passes a call on to the seed's game: a corruption, a vote or a tail only if this file's game takes it on its
state γ, where other named rows count too. -/
def passOn (γ : p.State K) : (y : p.Call K) → LockProg p K Y Lb C (y.Reply Y)
  | .corrupt a => if step γ Safe (.corrupt a) = move γ (.corrupt a) then askLock (.game (.corrupt a)) else pure ()
  | .vote s v j => if step γ Safe (.vote s v j) = move γ (.vote s v j) then askLock (.game (.vote s v j))
    else pure fun _ => none
  | .tail s v => if (s, v) ∈ (step γ Safe (.tail s v)).tails then askLock (.game (.tail s v)) else pure none
  | y => askLock (.game y)
/-- Seals M to the key that a row shows, on the coins m, through the lock's hashes. -/
def sealOn (g : S × V) (s : S) (v : V) (m : Word) (l : Lb) (M : Word) : LockProg p K Y Lb C (Option (Sent C)) := do
  let r : Option Shown ← askOn g s v (.keys s v)
  match r.bind (·.2) with
  | none => pure none
  | some y =>
    let x := k.encaps (rho y.1, y.2.1) m
    let τ : Timelock.Tag ← askLock (.seal (.tag (x.1, l, x.2, M)))
    let μ : Word ← askLock (.seal (.mask (x.1, τ)))
    pure (some (x.2, τ, M + μ))
/-- The verdict on a row that is not the guess, with the secret that offset and tail give and z for H(reject; ·). -/
def judge (z : (Fin 205 → Zp) → Word) (s : S) (v : V) (l : Lb) (b : Sent C) : LockProg p K Y Lb C (Option Word) := do
  let r : Option Shown ← askLock (.keys s v)
  let t : Option (p.Tail v) ← askLock (.game (.tail s v))
  match r.bind (·.2), t with
  | some y, some t =>
    let u := y.2.2 + tail205 p t
    let κ := k.decaps ((rho y.1, y.2.1), unpack u) (z u) b.1
    let μ : Word ← askLock (.seal (.mask (κ, b.2.1)))
    let τ : Timelock.Tag ← askLock (.seal (.tag (κ, l, b.1, b.2.2 - μ)))
    pure (if τ = b.2.1 then some (b.2.2 - μ) else none)
  | _, _ => pure none

/-- How the reduction with the pick i and the guess g answers a call, and this file's state after it. Challenge i on g
is the lock's own. Earlier challenges seal the second message, and later ones the first. -/
def oneHost (i : Fin Q) (g : S × V) (e : OwnDraws p Y Q) : (x : p.ManyCall K Lb C) → (σ : p.ManyState K Lb C) →
    LockProg p K Y Lb C (x.Reply Y × p.ManyState K Lb C)
  | .game (.testSeed ..), σ => pure (none, σ)
  | .game (.testTail ..), σ => pure (none, σ)
  | .game (.hashSeed s u y), σ => pure (e.2.1 s u y, σ)
  | .game y, σ => (·, { σ with game := step σ.game Safe y }) <$> passOn σ.game y
  | .keys s v, σ => (·, σ) <$> askOn g s v (.keys s v)
  | .name s v, σ => if (s, v) = g then (fun _ => nameRow keyed s v σ) <$> askLock (.name s v)
    else pure (nameRow keyed s v σ)
  | .challenge s v l M₀ M₁, σ => if h : σ.sent.length < Q ∧ (s, v) ∈ σ.game.tailTests then
      (fun r : Option (Sent C) => (r, { σ with sent := σ.sent ++ (r.map fun b => ((s, v), l, b)).toList })) <$>
        (if σ.sent.length = i ∧ (s, v) = g then askLock (.seal (.challenge l M₀ M₁))
        else sealOn k g s v (e.1 ⟨_, h.1⟩) l (if σ.sent.length < i then M₁ else M₀))
    else pure (none, σ)
  | .verdict s v l b, σ => (·, σ) <$> (if keyed v ∧ σ.game.deal s ≠ none ∧ ((s, v), l, b) ∉ σ.sent then
      (if (s, v) = g then askOn g s v (.seal (.verdict l b)) else judge k (e.2.2 s v) s v l b) else pure none)
  | .tag x, σ => (·, σ) <$> askLock (.seal (.tag x))
  | .mask x, σ => (·, σ) <$> askLock (.seal (.mask x))
  | .reject s v u, σ => (·, σ) <$> (if (s, v) = g then askLock (.seal (.reject u)) else pure (e.2.2 s v u))

variable [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
  [Fintype C] [Fintype Lb]
instance : Finite (p.ManyDraws K Y Lb C Q) :=
  have : Finite (S → V → (Fin 8224 → Zp) × (Fin 44 → Zp)) := Pi.finite
  have : Finite (S → V → (Fin 205 → Zp) → Word) := Pi.finite
  .of_injective (fun d => (d.game, d.rows, d.coins, d.tag, d.mask, d.reject)) fun d d' h => by
    cases d; cases d'; simp_all
instance : Fintype (p.ManyDraws K Y Lb C Q) := .ofFinite _
instance : Nonempty (p.ManyDraws K Y Lb C Q) := ⟨⟨choice inferInstance, 0, 0, 0, 0, 0⟩⟩
instance : Finite (OwnDraws p Y Q) :=
  have : Finite (S → U → p.Head → Y) := Pi.finite
  have : Finite (S → V → (Fin 205 → Zp) → Word) := Pi.finite
  inferInstance
instance : Fintype (OwnDraws p Y Q) := .ofFinite _

abbrev ManyAdversary (p : Setup Zp S U V P) (K Y Lb C : Type) := Prog (p.ManyCall K Lb C) (ManyCall.Reply Y) Bool
variable (Q) in
/-- The chance that the adversary guesses the bit. -/
def manyWin (𝒜 : p.ManyAdversary K Y Lb C) : ℝ :=
  chance (fun z : p.ManyDraws K Y Lb C Q × Bool => manyHost k keyed (fun _ => z.2) z.1) {} 𝒜 fun b z _ => b = z.2

variable [NeZero Q] [Nonempty (KeyedRow S keyed)]
variable (Q) in
/-- The adversary of the lock that picks a challenge, guesses a keyed row and runs 𝒜 once. It gives 𝒜's bit if that
challenge went to that row, and a coin if not. -/
def toOne (𝒜 : p.ManyAdversary K Y Lb C) : LockProg p K Y Lb C Bool := do
  let c ← sample (unif ((Fin Q × KeyedRow S keyed) × Bool))
  let e ← sample (unif (OwnDraws p Y Q))
  let r ← 𝒜.serve (oneHost k keyed c.1.1 c.1.2.1 e) {}
  pure (if r.2.sent[c.1.1.val]?.map (·.1) = some c.1.2.1 then r.1 else c.2)

variable (p K Y Lb Q) in
/-- Many messages and rows multiply the advantage by Q times the number of keyed rows, exactly. -/
def ManyClaim : Prop := ∀ 𝒜 : p.ManyAdversary K Y Lb C,
  manyWin k keyed Q 𝒜 - 1 / 2 = Q * Fintype.card (KeyedRow S keyed) * (lockWin k keyed (toOne k keyed Q 𝒜) - 1 / 2)

variable (p K Y Lb Q) in
/-- The timelock end to end, for Q messages and at most R keyed rows, in the adversary's own counts: n bounds its calls
of H(key; ·) and H(pad; ·), r its verdicts, and h its calls of the three hashes with challenges and verdicts. Calls of
H(seed; ·) cost nothing, since no seed is tested. The terms for one key are those of a written-out adversary. The factor
falls on the guesses of the seed's keys too, a term of the same kind as the last one. -/
def ManyEndToEnd (N R : ℕ) (ε : ℝ) : Prop := p.Ok N ε → (∀ v, keyed v → 205 ≤ p.t v) →
  Fintype.card (KeyedRow S keyed) ≤ R → ∀ (𝒜 : p.ManyAdversary K Y Lb C) (n h r : ℕ),
    𝒜.Calls (· matches .game (.hashKey ..) | .game (.hashPad ..)) n →
    𝒜.Calls (· matches .tag _ | .mask _ | .reject .. | .challenge .. | .verdict ..) h →
    𝒜.Calls (· matches .verdict ..) r →
      let ℬ := toTimelock k keyed (toOne k keyed Q 𝒜)
      |manyWin k keyed Q 𝒜 - 1 / 2| ≤ Q * R * ((n + Fintype.card S * N ^ 2) / Fintype.card K + 1 / 2 ^ 261 +
        |cca k (Timelock.toCca k ℬ) true - cca k (Timelock.toCca k ℬ) false| +
        |cca k (toFind k ℬ) true - cca k (toFind k ℬ) false| + advG k ℬ + advPrf k ℬ + fails k + failsStock k +
        2 * (r + 2 * h) / 2 ^ 256)
end Seed.Setup
