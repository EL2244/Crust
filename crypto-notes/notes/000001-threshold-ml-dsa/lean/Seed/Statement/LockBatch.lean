import Seed.Statement.Batch
import Seed.Statement.Lock
/-! # The timelock with its keys made in a batch, under adaptive corruption

The game of Seed.Statement.Lock draws the values a and ω of a keyed row ideally. Here they come from a batch
(Seed.Statement.Batch): the committee deals values at degree f and zeros at degree 2f, and Vandermonde sums give a, ω and
the masks. A party that is exposed for tails shows its polynomials and points of the batch, at any time. The adversary
shifts the extracted sharings, which covers the dealings of corrupt parties. It then sees the squares, ω, t and the offset
pack(s) - tail at every point, over the sharing of the tail that the seed's game made. All four open at once, which only
helps the adversary. The reduction fromBatch plays this game exactly inside the game of Seed.Statement.Lock.

What is ideal: as in the two files named, so the dealings, the capsules, one message, and a row named before its keys
open (Seed.Statement.EpochLate joins the keys phase's batches to a view named later). Each keyed row has a batch of its own in which the
whole committee deals and counts, where the protocol has one batch for all keys among the active parties. A voided batch
is outside, and a reduction that guesses the batch that goes on would pay a factor f + 1. Seed.Statement.Phase treats
the protocol's batches, and Seed.Statement.Lazy counts what the reduction reads. -/
noncomputable section
namespace Seed.Setup
open Classical Finset Polynomial Common Seed.Keys
variable {S U V P K Y Lb C R : Type} (p : Setup Zp S U V P) (k : Timelock.Kem C)

/-- The parties of a session, as a type. -/
def Party (s : S) := {j // j ∈ p.committee s}
instance (s : S) : Fintype (p.Party s) := inferInstanceAs (Fintype {j // j ∈ p.committee s})
/-- The values a and ω of a row. -/
abbrev Vals := (Fin 8224 → Zp) × (Fin 44 → Zp)
/-- ω, t and the offset. -/
abbrev Forms := (Fin 44 → Zp) × Keys.Vec × (Fin 205 → Zp)

variable (R) in
/-- No party sits at 0. The values of a row take distinct places among the extracted values, and the masks of its squares
among the extracted masks. -/
structure Layout where
  ne_zero : ∀ s, 0 ∉ p.committee s
  place : (s : S) → Fin 8224 ⊕ Fin 44 ↪ R × Fin (Fintype.card (p.Party s) - p.f s)
  mask : (s : S) → Fin 8224 ↪ R × Fin (Fintype.card (p.Party s) - p.f s)

variable {p}
abbrev Layout.plan (L : p.Layout R) (s : S) : Batch.Plan Zp (p.Party s) R Empty :=
  ⟨Subtype.val, Subtype.val_injective, fun j e => L.ne_zero s (e ▸ j.2), p.f s, fun _ => False, .refl _⟩
abbrev Shifts (L : p.Layout R) (s : S) := Batch.Place (L.plan s) → Batch.Coef (L.plan s)
abbrev BWorld (p : Setup Zp S U V P) (R : Type) (s : S) := Batch.World Zp (p.Party s) R Empty

def HasKey (y : Fin 8224 → Zp) : Prop := 8192 ≤ #{u | y u ≠ 0}
/-- Given the squares y, the map of Seed.Keys.secret is linear in the values. -/
def signs (y a : Fin 8224 → Zp) : Fin 2 → Keys.Vec := if h : 8192 ≤ #{u | y u ≠ 0} then fun t i c => 2⁻¹ * ∑ e,
  a (orderEmbOfCardLe _ h (slot t i c e)) / root (y (orderEmbOfCardLe _ h (slot t i c e))) else 0
/-- ω, A s + e and pack(s), read on values or on a party's points. -/
def forms (y : Fin 8224 → Zp) (r : Rho) (a : Vals) : Forms :=
  (a.2, app (k.Ex r) (signs y a.1 0) + signs y a.1 1, pack (signs y a.1 0))

variable {L : p.Layout R} {s : S}
/-- The points at x of the sharings of a and ω. -/
def points (E : Shifts L s) (w : BWorld p R s) (x : Zp) : Vals :=
  (fun u => (Batch.alpha E w (.inl (L.place s (.inl u)))).eval x,
    fun u => (Batch.alpha E w (.inl (L.place s (.inr u)))).eval x)
/-- The polynomial a² + ζ. -/
def squared (E : Shifts L s) (w : BWorld p R s) (u : Fin 8224) : Zp[X] :=
  Batch.alpha E w (.inl (L.place s (.inl u))) ^ 2 + Batch.zeta E w (L.mask s u)
/-- What the openings show at the point x, for squares y, matrix seed r and points τ of the tail. -/
def shown (E : Shifts L s) (w : BWorld p R s) (y : Fin 8224 → Zp) (r : Rho) (τ : Zp → Fin 205 → Zp) (x : Zp) :
    (Fin 8224 → Zp) × Option Forms :=
  (fun u => (squared E w u).eval x,
    if HasKey y then some (forms k y r (points E w x) - (0, 0, τ x)) else none)
abbrev Holding (p : Setup Zp S U V P) (R : Type) (s : S) := (R → Zp[X] × Zp[X]) × (p.Party s → R → Zp × Zp)
/-- A party's own polynomials and its points. -/
def holding (w : BWorld p R s) (h : p.Party s) : Holding p R s :=
  (w.1 h, fun j r => ((w.1 j r).1.eval h.1, (w.1 j r).2.eval h.1))

variable (L K Lb C) in
inductive BatchCall
  | game (x : p.Call K) | name (s : S) (v : V) | seal (u : Timelock.Call Lb C)
  | look (s : S) (v : V) (h : p.Party s) | keys (s : S) (v : V) (E : Shifts L s)
variable (Y) in
abbrev BatchCall.Reply : BatchCall K Lb C L → Type
  | .game x => x.Reply Y | .name .. => Bool | .seal u => u.Reply
  | .look s .. => Option (Holding p R s) | .keys .. => Option (Zp → (Fin 8224 → Zp) × Option Forms)

variable (L K Lb) in
/-- The lock's state, and the shifts of each row whose keys have opened. -/
structure BatchState where
  lock : p.LockState K Lb := {}
  shift : (s : S) → V → Option (Shifts L s) := fun _ _ => none

variable (keyed : V → Prop) (σ : BatchState K Lb L)
variable (C) in
/-- Keys open once, on a keyed row with its dealing, if the lock would show them. -/
def Opens (s : S) (v : V) : Prop :=
  let t := lockStep keyed (.keys s v : p.LockCall K Lb C) σ.lock
  σ.shift s v = none ∧ keyed v ∧ t.game.deal s ≠ none ∧ ((s, v) ∈ t.game.tails ∨ t.named = some (s, v))
/-- The named row has its keys. -/
def Ready : Prop := ∃ s v, σ.lock.named = some (s, v) ∧ σ.shift s v ≠ none

def batchStep : BatchCall K Lb C L → BatchState K Lb L
  | .game y => { σ with lock := lockStep keyed (.game y : p.LockCall K Lb C) σ.lock }
  | .name s v => { σ with lock := lockStep keyed (.name s v : p.LockCall K Lb C) σ.lock }
  | .seal u => if Ready σ then { σ with lock := lockStep keyed (.seal u) σ.lock } else σ
  | .look .. => σ
  | .keys s v E => if Opens C keyed σ s v then ⟨lockStep keyed (.keys s v : p.LockCall K Lb C) σ.lock,
      Function.update σ.shift s (Function.update (σ.shift s) v (some E))⟩ else σ

variable (L) in
abbrev Batches := (s : S) → V → Batch.Coins (L.plan s)
variable (L K Y Lb C) in
/-- The draws: the seed's game, the batches, and the seal's message, bit and tables. -/
abbrev BatchDraws := p.Draws K Y × Batches L × Timelock.Word × Bool × Timelock.Tables Lb C

/-- The lock's answer to a call from the state t. -/
def lockAnswer (d : p.LockDraws K Y Lb C) (t : p.LockState K Lb) (x : p.LockCall K Lb C) : x.Reply Y :=
  lockReply k keyed d { lockStep keyed x t with held := t.held } x

/-- The answer to a call from the state σ. Until the named row has its keys, the seal answers its hashes alone. -/
def batchReply (d : BatchDraws K Y Lb C L) : (x : BatchCall K Lb C L) → x.Reply Y :=
  let e : p.LockDraws K Y Lb C := (d.1, fun s v => points ((σ.shift s v).getD 0) (Batch.world (d.2.1 s v)) 0, d.2.2)
  fun | .game y => lockAnswer k keyed e σ.lock (.game y)
      | .name s v => lockAnswer k keyed e σ.lock (.name s v)
      | .seal u => lockAnswer k keyed e (if Ready σ then σ.lock else {}) (.seal u)
      | .look s v h => if h.1 ∈ σ.lock.game.exposedTail s then some (holding (Batch.world (d.2.1 s v)) h) else none
      | .keys s v E => if Opens C keyed σ s v then (σ.lock.game.deal s).map fun D =>
          let a := points E (Batch.world (d.2.1 s v)) 0
          shown k E (Batch.world (d.2.1 s v)) (a.1 * a.1) (rho a.2) fun x => tail205 p (column d.1 s D v 0 x).1.2
        else none

/-! ## The reduction -/

/-- Coefficients that hold o at the first digit of each value of pack, and zeros elsewhere. -/
def unpackLow (o : Fin 205 → Zp) : Keys.Vec := fun i c =>
  if (256 * i.val + c.val) % 5 = 0 then o ⟨(256 * i + c) / 5, by omega⟩ else 0
/-- Values that the map signs y sends to z: twice the root times the coefficient at its first sign, and zeros else. -/
def unsign (y : Fin 8224 → Zp) (z : Fin 2 → Keys.Vec) : Fin 8224 → Zp := if h : 8192 ≤ #{u | y u ≠ 0} then
  let m (q : Fin 2 × Fin 4 × Fin 256) : Fin 8224 := orderEmbOfCardLe _ h (slot q.1 q.2.1 q.2.2 0)
  Function.extend m (fun q => 2 * root (y (m q)) * z q.1 q.2.1 q.2.2) 0 else 0
/-- Values on which the linear parts of the forms take the value z. -/
def back (y : Fin 8224 → Zp) (r : Rho) (z : Forms) : Vals :=
  (unsign y ![unpackLow z.2.2, z.2.1 - app (k.Ex r) (unpackLow z.2.2)], z.1)
variable (L s) in
/-- Values at their places, and zeros elsewhere. -/
def placed (a : Vals) : Batch.Place (L.plan s) → Zp := Function.extend (L.place s) (Sum.elim a.1 a.2) 0
/-- Add d to the sharings and e to the constants of the squares, through the dealers outside D. -/
def bump (D : Finset (p.Party s)) (E : Shifts L s) (d : Batch.Place (L.plan s) → Zp[X]) (e : Fin 8224 → Zp)
    (w : BWorld p R s) : BWorld p R s :=
  (fun j r => ((w.1 j r).1 + Batch.spread D d j r, (w.1 j r).2 + Batch.spread (p := L.plan s) D (Function.extend (L.mask s) (fun u =>
    Batch.alpha E w (.inl (L.place s (.inl u))) ^ 2 -
      (Batch.alpha E w (.inl (L.place s (.inl u))) + d (L.place s (.inl u))) ^ 2 +
      Polynomial.C (e u) * Batch.vanish (L.plan s) D) 0) j r), w.2)
variable (L s) in
/-- Changes of the sharings that add m to pack(s) and keep ω and t. -/
def carry (y : Fin 8224 → Zp) (r : Rho) (m : Fin 205 → Zp[X]) (t : Batch.Place (L.plan s)) : Zp[X] :=
  ∑ g, Polynomial.C (placed L s (back k y r (0, 0, Pi.single g 1)) t) * m g
/-- The polynomials through the points pt of D and the value z at 0. They stand in for the sharing of the tail. -/
def standIn (D : Finset (p.Party s)) (pt : p.Party s → Fin 205 → Zp) (z : Fin 205 → Zp) (g : Fin 205) : Zp[X] :=
  Lagrange.interpolate (insertNone D) (fun o => o.elim 0 Subtype.val) fun o => o.elim (z g) fun h => pt h g

/-- The reduction's state for a row: its world, the parties seen with their points in the seed's game, and, once the keys
are open, the squares, the matrix seed and the stand-in's value at 0. -/
structure RowState (p : Setup Zp S U V P) (R : Type) (s : S) where
  w : BWorld p R s
  seen : Finset (p.Party s) := ∅
  got : p.Party s → Zp → p.Row := 0
  y : Fin 8224 → Zp := 0
  r : Rho := 0
  z : Fin 205 → Zp := 0

/-- A seen party's point of the tail, from what it showed and the record of the dealing. -/
def tailPoint (D : p.Deal) (v : V) (got : p.Party s → Zp → p.Row) (h : p.Party s) : Fin 205 → Zp :=
  tail205 p (through D.base (fun i =>
    ((if i ∈ D.forged then ∑ c ∈ range (p.f s + 1), h.1 ^ c • D.poly i c else got h i).1 v).1.2) 0)

/-- A party is seen: fit the stand-in to its point of the tail, then give it true masks. -/
def RowState.look (q : RowState p R s) (o : Option (Shifts L s × p.Deal)) (v : V) (h : p.Party s) (g : Zp → p.Row) :
    RowState p R s :=
  if h ∈ q.seen then q else
    let got := Function.update q.got h g
    let w := match o with
      | some (E, D) => if HasKey q.y then bump q.seen E (carry k L s q.y q.r
          (standIn (insert h q.seen) (tailPoint D v got) q.z - standIn q.seen (tailPoint D v got) q.z)) 0 q.w else q.w
      | none => q.w
    { q with w := Batch.clean (L.plan s) q.seen h w, seen := insert h q.seen, got := got }

/-- The keys open on told squares and forms: move the values so that squares, ω and t come out as told. -/
def RowState.plant (q : RowState p R s) (E : Shifts L s) (told : (Fin 8224 → Zp) × Option Forms) : RowState p R s :=
  let f := told.2.getD 0
  let r := rho f.1
  let c := forms k told.1 r (points E q.w 0)
  let a := if HasKey told.1 then back k told.1 r (f.1 - c.1, f.2.1 - c.2.1, 0) else 0
  let w := bump q.seen E (fun t => Polynomial.C (placed L s a t) * Batch.vanish (L.plan s) q.seen)
    (fun u => told.1 u - (squared E q.w u).eval 0) q.w
  { q with w := w, y := told.1, r := r, z := (forms k told.1 r (points E w 0)).2.2 - f.2.2 }

/-- What the lock would tell for the values a and the tail τ. -/
def tell (a : Vals) (τ : Fin 205 → Zp) : (Fin 8224 → Zp) × Option Forms :=
  (fun i => a.1 i * a.1 i, ((secret a.1).map (k.keyOf (rho a.2))).map fun y => (a.2, y.1.2, pack y.2 - τ))

abbrev Rows (p : Setup Zp S U V P) (R : Type) := (s : S) → V → RowState p R s
def Rows.set (W : Rows p R) (s : S) (v : V) (q : RowState p R s) : Rows p R :=
  Function.update W s (Function.update (W s) v q)

/-- One call of the adversary, served in the lock's game. For the named row the lock tells squares and forms. For any
other row the reduction asks for the tail and tells itself on its own values. -/
def serveBatch (W : Rows p R) : (x : BatchCall K Lb C L) →
    Prog (p.LockCall K Lb C) (LockCall.Reply Y) (x.Reply Y × Rows p R)
  | .game y => (·, W) <$> call (Q := p.LockCall K Lb C) (R := LockCall.Reply Y) (.game y)
  | .name s v => (·, W) <$> call (Q := p.LockCall K Lb C) (R := LockCall.Reply Y) (.name s v)
  | .seal u => (·, W) <$> if Ready σ then call (Q := p.LockCall K Lb C) (R := LockCall.Reply Y) (.seal u) else
      match u with
      | .start => pure (0, none) | .challenge .. => pure none | .verdict .. => pure none
      | .tag y => call (Q := p.LockCall K Lb C) (R := LockCall.Reply Y) (.seal (.tag y))
      | .mask y => call (Q := p.LockCall K Lb C) (R := LockCall.Reply Y) (.seal (.mask y))
      | .reject y => call (Q := p.LockCall K Lb C) (R := LockCall.Reply Y) (.seal (.reject y))
  | .look s v h => if h.1 ∈ σ.lock.game.exposedTail s then
      (fun g : Option ((Zp → p.Row) × (Fin (p.f s) → p.Row) × p.Coin) =>
        let q := (W s v).look k ((σ.shift s v).bind fun E => (σ.lock.game.deal s).map (E, ·)) v h ((g.map (·.1)).getD 0)
        (some (holding q.w h), W.set s v q)) <$>
        call (Q := p.LockCall K Lb C) (R := LockCall.Reply Y) (.game (.inspect s h.1))
      else pure (none, W)
  | .keys s v E => if Opens C keyed σ s v then
      (fun told : (Fin 8224 → Zp) × Option Forms =>
        let q := (W s v).plant k E told
        ((σ.lock.game.deal s).map fun D => shown k E q.w q.y q.r fun x g =>
          (standIn q.seen (tailPoint D v q.got) q.z g).eval x, W.set s v q)) <$>
        if σ.lock.named = some (s, v) then
          (·.getD (0, none)) <$> call (Q := p.LockCall K Lb C) (R := LockCall.Reply Y) (.keys s v)
        else (fun τ : Option (p.Tail v) => tell k (points E (W s v).w 0) (tail205 p (τ.getD 0))) <$>
          call (Q := p.LockCall K Lb C) (R := LockCall.Reply Y) (.game (.tail s v))
      else pure (none, W)

variable [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
  [Fintype C] [Fintype Lb] [Fintype R]
instance (s : S) : Finite (Batch.Coins (L.plan s)) := by
  have h1 : Finite (Batch.Coef (L.plan s)) := inferInstance
  have h2 : Finite (R → Batch.Coef (L.plan s)) := Pi.finite
  have h3 : Finite (p.Party s → R → Batch.Coef (L.plan s)) := Pi.finite
  exact inferInstance
instance : Finite (Batches L) := @Pi.finite _ _ _ fun _ => Pi.finite
instance : Fintype (Batches L) := .ofFinite _
instance : Finite (BatchDraws K Y Lb C L) := by
  have : Finite (Timelock.Tables Lb C) := inferInstance
  exact inferInstance
instance : Fintype (BatchDraws K Y Lb C L) := .ofFinite _
variable (L K Y Lb C) in
abbrev BatchAdversary := Prog (BatchCall K Lb C L) (BatchCall.Reply Y) Bool
/-- The chance that the adversary guesses the bit. -/
def batchWin (𝒜 : BatchAdversary K Y Lb C L) : ℝ :=
  chance (fun d x σ => (batchReply k keyed σ d x, batchStep keyed σ x)) {} 𝒜 fun b d _ => b = d.2.2.2.1

/-- The adversary of the lock that draws batches of its own and runs 𝒜 once. -/
def fromBatch (𝒜 : BatchAdversary K Y Lb C L) : Prog (p.LockCall K Lb C) (LockCall.Reply Y) Bool := do
  let e ← sample (unif (Batches L))
  let r ← 𝒜.serve (fun x (st : BatchState K Lb L × Rows p R) =>
    (fun a => (a.1, batchStep keyed st.1 x, a.2)) <$> serveBatch k keyed st.1 st.2 x)
    ({}, fun s v => { w := Batch.world (e s v) })
  pure r.1

variable (L K Y Lb) in
/-- The reduction is exact. -/
def BatchClaim : Prop := ∀ 𝒜 : BatchAdversary K Y Lb C L, batchWin k keyed 𝒜 = lockWin k keyed (fromBatch k keyed 𝒜)

def BatchCall.onGame (o : p.Call K → Bool) : BatchCall K Lb C L → Bool | .game y => o y | _ => false
def BatchCall.onTimelock (o : Timelock.Call Lb C → Bool) : BatchCall K Lb C L → Bool | .seal u => o u | _ => false

variable (L K Y Lb) in
/-- The bound of LockEndToEnd with keys made in a batch, in the adversary's own counts of calls. The term for H(seed; ·)
is idle, since no seed is tested. -/
def BatchEndToEnd (N : ℕ) (ε : ℝ) : Prop := p.Ok N ε → (∀ v, keyed v → 205 ≤ p.t v) →
  ∀ (𝒜 : BatchAdversary K Y Lb C L) (n m h r : ℕ),
    𝒜.Calls (BatchCall.onGame (· matches .hashKey .. | .hashPad ..)) n →
    𝒜.Calls (BatchCall.onGame (· matches .hashSeed ..)) m →
    𝒜.Calls (BatchCall.onTimelock (· matches .tag _ | .mask _ | .reject _ | .verdict ..)) h →
    𝒜.Calls (BatchCall.onTimelock (· matches .verdict ..)) r →
      let ℬ := toTimelock k keyed (fromBatch k keyed 𝒜)
      |batchWin k keyed 𝒜 - 1 / 2| ≤ (n + Fintype.card S * N ^ 2) / Fintype.card K + m / Fintype.card Zp ^ p.a +
        (1 / 2 ^ 261 + |Timelock.cca k (Timelock.toCca k ℬ) true - Timelock.cca k (Timelock.toCca k ℬ) false| +
          |Timelock.cca k (Timelock.toFind k ℬ) true - Timelock.cca k (Timelock.toFind k ℬ) false| +
          Timelock.advG k ℬ + Timelock.advPrf k ℬ + Timelock.fails k + Timelock.failsStock k + 2 * (r + h) / 2 ^ 256)
end Seed.Setup
