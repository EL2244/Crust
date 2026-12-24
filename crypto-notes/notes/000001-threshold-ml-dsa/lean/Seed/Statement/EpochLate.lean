import Seed.Statement.EpochReal
/-! # The epoch over the real layers, with the key read under a final root and the view named late

Two steps from the game of Seed.Statement.EpochReal towards the protocol. First, the sender reads its key as a leaf
under the first root of keys that became final beside at most f corrupt or left-out parties. While no such root
stands, or no party has gone on, it uses the true key, as in that game. This changes the advantage by the chance of a
false root at most. Second, the phase starts with no view named. The adversary names one at any later time, by one
try, which tests its tail then, so the row must be closed when it is named and stays closed. Seeds are not tested in
this game, and a corruption shows the long-term secret at once. Past f read parties no view can be named. A reduction
guesses the view at the start. A row that is closed when it is named was closed all along, so the reduction plays the
runs that name its guess exactly, and on the others it answers with a coin.

Limits. The sender's flag counts corrupt parties that it cannot see: if f + 1 to T - 1 parties are corrupted before the
root is final, this sender gets the true key where the protocol's reads the leaf, so such runs are not covered. Root is
the whole list of leaves, and trees, paths and their collisions are outside. Only the sender reads the leaf: verdicts
use the true key and are refused before the name, the sender reads no offset, a leaf of none gives the true key, and the
claim on true roots is not carried to the late game. Phase keys and batch seeds are drawn, and no theorem joins this
game with Seed.Statement.EpochSeeded. One message. All else is as in the first file.

The factor multiplies all terms of that file's bounds for message and root, which grow with the views too. At its sizes
with no restarts, take 16, 2^10 and 2^14 keyed views. The advantages then count 2^54, 2^60 and 2^64 IND-CCA terms of the
session, and 2^46, 2^52 and 2^56 EUF-CMA terms for session keys. The terms beside the advantages are near 2^-120.6,
2^-113.9 and 2^-107.3 if few calls are starts, and near 2^-117.2, 2^-109.0 and 2^-101.4 if each call may be one. With
2^10 restarts these six figures and the counts of IND-CCA terms grow by 9 bits. -/
noncomputable section
namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim
variable {w : World} (leaf : w.Root → w.R → Option Timelock.Ek)

/-- Under the root of the list that values and tails t give, the leaf of a view u with a key holds the seed that the
digits give and the vector of u's entry. Leaves under other roots are free. -/
def Leaves : Prop := ∀ y ω t u, let b := w.keys.keys.base
  leaf (b.root y ω (b.lin y ω t + b.const y ω)) u = if Phase.Keyed w.keys.slots y u then
    some (rho fun l => ω (u, l), (Phase.keyEntries w.keys.slots w.keys.kem y ω t u).1) else none
/-- The sender's and the readers' answers, with the sender's key ek if it has read one. -/
def sealTo (s : Sealed w.Lb w.C) (a : Option Setup.Vals) (ek : Option Timelock.Ek) (h : Timelock.Held w.Lb)
    (x : Timelock.Call w.Lb w.C) : x.Reply × Timelock.Held w.Lb := match ek, x with
  | some ek, .challenge l M₀ M₁ => (if h = none then
      some (Timelock.sealMsg s.2.2 (w.keys.kem.encaps ek s.1) l (if s.2.1 then M₁ else M₀)) else none,
      (Timelock.Call.challenge (C := w.C) l M₀ M₁).step h)
  | some ek, .verdict l b => let a := a.getD 0
      (Timelock.answer w.keys.kem a.1 a.2 ek.2 (w.keys.kem.encaps ek s.1) s.2.1 s.2.2 h (.verdict l b), h)
  | _, x => sealAt w.keys.kem s a h x
/-- The host of Seed.Statement.EpochReal with this sender. The draws y hold the session's y.1, the phase's y.2.1 and the
sender's y.2.2, with the bit y.2.2.2.1. -/
def leafHost (y : w.Seeds × w.KeysDraws) : (x : w.Inner) → w.State → x.Reply × w.State
  | .seal x, σ =>
    let a := σ.2.named.bind fun n => σ.2.keys.secret.join.map (Phase.valsOf · n.2)
    let ek := a.bind fun _ => σ.2.named.bind fun n => (σ.2.keys.fixed.reverse.find? (·.2)).bind (leaf ·.1 n.2)
    let o := sealTo y.2.2 a ek σ.2.held x
    (o.1, σ.1, { σ.2 with held := o.2 })
  | x, σ => host true (phaseKeys y.1.1) y.1.1 y.1.2 y.2 x σ
/-- The chance that the adversary guesses the bit. -/
def leafWin (𝒜 : w.Adversary) : ℝ := chance (leafHost leaf) ([], {}) (inner 𝒜) fun a y _ => a.1 = y.2.2.2.1
variable (w) in
/-- Reading the key as a leaf changes the chance to guess the bit by the chance of a false root at most. -/
def LeafClaim : Prop := ∀ leaf, Leaves leaf → Phase.Keyish w.keys.slots w.keys.kem w.keys.keys → ∀ 𝒜 : w.Adversary,
  |leafWin leaf 𝒜 - play true 𝒜 fun b e _ => b = e.2.2.1| ≤
    play true 𝒜 fun _ e σ => KeysOpen.FalseKeys w.kem e.1 σ.2

/-! ## The view named late -/
variable (w) in
/-- The adversary's calls: those of that game, a corruption that shows the long-term secret, and the name of a view. -/
inductive Late | play (x : w.Call) | corrupt (a : w.P) | name (u : w.R)
abbrev Late.Reply : w.Late → Type | .play x => x.Reply | .corrupt _ => Option (Option w.Lg) | .name _ => Bool
/-- The session's calls that this game does not take as they are. -/
def Apart : w.SeedCall → Prop
  | .signed (.kem (.game (.testSeed ..))) | .signed (.kem (.game (.corrupt _))) => True | _ => False
/-- One call. The state holds that of the outer layer, s.1, and the name, s.2: none before the try, and then the view if
its row was closed. The view in the call start names nothing. It is passed on to begin, but only challenge and verdicts
read it, and they are refused until a second begin has put the named view in its place. -/
def lateFront : (x : w.Late) → (Option w.Run × Bool) × Option (Option w.R) →
    w.Back (x.Reply × (Option w.Run × Bool) × Option (Option w.R))
  | .play (.seed x), s => if Apart x then pure (none, s) else (fun a => (a.1, a.2, s.2)) <$> front (.seed x) s.1
  | .play (.start r u), s =>
    if s.1.1 ≠ none ∨ parties r ≠ w.keys.keys.base.committee ∨ w.p.f r.1 ≠ w.f ∨ ¬ w.mine r.1 then pure (false, s)
    else do
      let a ← standing r
      if #{j ∈ parties r | (a j).2.2.2} ≤ w.f then pure (false, s) else do
        ask (.begin r u {j ∈ parties r | (a j).2.2.2})
        follow r
        pure (true, (some r, s.1.2), s.2)
  | .play (.seal (.challenge l M₀ M₁)), s =>
    if s.2.join = none then pure (none, s) else (·, s) <$> ask (.seal (.challenge l M₀ M₁))
  | .play (.seal (.verdict l b)), s =>
    if s.2.join = none then pure (none, s) else (·, s) <$> ask (.seal (.verdict l b))
  | .play x, s => (fun a => (a.1, a.2, s.2)) <$> front x s.1
  | .corrupt a, s => do
      let o ← front (.seed (onGame (.corrupt a))) s.1
      (fun b => (b.1, b.2, s.2)) <$> front (.seed (.longTerm a)) o.2
  | .name u, ((some r, n), none) => do
      let o : Option (Option (w.p.Tail (w.row u))) ← ask (.seed (onGame (.testTail r (w.row u))))
      if o.join = none then pure (false, (some r, n), some none) else do
        ask (.begin r u ∅)
        pure (true, (some r, n), some (some u))
  | .name _, s => pure (false, s)
/-- A second call begin names the view anew. -/
def lateHost (y : w.Seeds × w.KeysDraws) : (x : w.Inner) → w.State → x.Reply × w.State
  | .begin r u a, σ => match σ.2.named with
    | some n => ((), σ.1, { σ.2 with named := some (n.1, u) })
    | none => leafHost leaf y (.begin r u a) σ
  | x, σ => leafHost leaf y x σ
variable (w) in
abbrev LateAdversary := Prog w.Late Late.Reply Bool
/-- The chance that the adversary guesses the bit in the late game. -/
def lateWin (𝒜 : w.LateAdversary) : ℝ :=
  chance (lateHost leaf) ([], {}) (𝒜.serve lateFront ((none, false), none)) fun a y _ => a.1 = y.2.2.2.1

/-- A call to the game with the view named at the start. -/
def early (x : w.Call) : Prog w.Call Call.Reply x.Reply := call x
/-- The reply shows that the test on the row v of the run r refused the call. -/
def Refused (r : w.Run) (v : w.V) : (x : w.SeedCall) → Option (x.Reply w.Y w.Ss) → Prop
  | .signed (.kem (.game (.tail r' v'))), _ => (r', v') = (r, v)
  | .signed (.kem (.game (.vote ..))), a => a.join.join = none
  | _, _ => False
/-- How the reduction with the guess g answers. Its state holds the run s.1, whether a view was named, s.2.1, and
whether it has stopped, s.2.2. A start that fails where more than f parties keep tails was refused for g's row. -/
def guessHost (g : w.R) : (x : w.Late) → Option w.Run × Bool × Bool →
    Prog w.Call Call.Reply (x.Reply × Option w.Run × Bool × Bool)
  | .play (.seed x), s => if Apart x then pure (none, s) else
      (fun a => (a, s.1, s.2.1, s.2.2 || (!s.2.1 && ∃ r ∈ s.1, Refused r (w.row g) x a))) <$> early (.seed x)
  | .play (.start r _), s =>
    if s.1 ≠ none ∨ parties r ≠ w.keys.keys.base.committee ∨ w.p.f r.1 ≠ w.f ∨ ¬ w.mine r.1 then pure (false, s)
    else do
      let a ← gather (parties r) false fun j => (fun a : Option (Option (Bool × Bool × Bool × Bool)) =>
        (a.join.map (·.2.2.2)).getD false) <$> early (.seed (onGame (.standing r j)))
      if #{j ∈ parties r | a j} ≤ w.f then pure (false, s) else
        (fun b : Bool => (true, some r, s.2.1, s.2.2 || !b)) <$> early (.start r g)
  | .play (.seal (.challenge l M₀ M₁)), s =>
    if s.2.1 then (·, s) <$> early (.seal (.challenge l M₀ M₁)) else pure (none, s)
  | .play (.seal (.verdict l b)), s => if s.2.1 then (·, s) <$> early (.seal (.verdict l b)) else pure (none, s)
  | .play x, s => (·, s) <$> early x
  | .corrupt a, s => do
      let _ ← early (.seed (onGame (.corrupt a)))
      (fun b : Option (Option w.Lg) => (b, s.1, s.2.1, s.2.2 || (!s.2.1 && b.join = none))) <$>
        early (.seed (.longTerm a))
  | .name u, s => pure (if s.1 = none ∨ s.2.1 then (false, s) else (true, s.1, true, s.2.2 || u ≠ g))
variable [Nonempty w.R]
/-- The adversary of the game with the view named at the start. It draws its guess and a coin, and gives the coin unless
a view was named and it has not stopped. -/
def toEarly (𝒜 : w.LateAdversary) : w.Adversary := do
  let e ← sample (unif (w.R × Bool))
  let o ← 𝒜.serve (guessHost e.1) (none, false, false)
  pure (if o.2.2.1 ∧ ¬ o.2.2.2 then o.1 else e.2)
variable (w) in
/-- Naming the view late multiplies the advantage by the number of keyed views, exactly. -/
def LateClaim : Prop := w.row.Injective → ∀ leaf (𝒜 : w.LateAdversary),
  lateWin leaf 𝒜 - 1 / 2 = Fintype.card w.R * (leafWin leaf (toEarly 𝒜) - 1 / 2)
variable (w) in
/-- Both steps, in terms that Seed.EpochReal.World.Claim bounds for toEarly 𝒜, with this adversary's counts of calls. -/
def LateJoined : Prop := ∀ leaf, w.row.Injective → Leaves leaf → Phase.Keyish w.keys.slots w.keys.kem w.keys.keys →
  ∀ 𝒜 : w.LateAdversary, let ℬ := toEarly 𝒜
    |lateWin leaf 𝒜 - 1 / 2| ≤ Fintype.card w.R * (|play true ℬ (fun b e _ => b = e.2.2.1) - 1 / 2| +
      play true ℬ fun _ e σ => KeysOpen.FalseKeys w.kem e.1 σ.2) ∧
    (∀ q s, 𝒜.Calls (fun _ => true) q → 𝒜.Calls (· matches .play (.start ..)) s →
      ℬ.Calls (fun _ => true) (2 * q + #w.keys.keys.base.committee * s)) ∧
    ∀ (o : w.Call → Bool) n, (∀ r u, o (.start r u) = false) → (∀ r j, o (.seed (onGame (.standing r j))) = false) →
      (∀ a, o (.seed (onGame (.corrupt a))) = false ∧ o (.seed (.longTerm a)) = false) →
      𝒜.Calls (fun | .play x => o x | _ => false) n → ℬ.Calls o n
variable (w) in
/-- One bound for the late game, where s of the q calls are starts. -/
def LateBound : Prop := ∀ N B B' L ε η η' γ c, w.Ok N B B' L ε η η' γ → ∀ leaf, Leaves leaf →
  ∀ (𝒜 : w.LateAdversary) k s, Tallied (fun | .play x => some x | _ => none) 𝒜 k →
    𝒜.Calls (· matches .play (.start ..)) s →
      let k' := { k with q := 2 * k.q + N * s }; let t := bounds c N γ (toEarly 𝒜) B B' L η η' k'
      Tallied some (toEarly 𝒜) k' ∧ |lateWin leaf 𝒜 - 1 / 2| ≤ Fintype.card w.R * (t.message + t.root)
end Seed.EpochReal.World
