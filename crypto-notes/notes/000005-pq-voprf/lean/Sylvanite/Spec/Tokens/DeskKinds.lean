import Sylvanite.Spec.Tokens.DeskClaims
/-! What the ideal client of Spec/Tokens/DeskIdeal.lean can hold and do. `Reports` and `Posts` hold for the simulator
`simulation`, and the other properties for every simulator. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Engine Gate

/-- The program can return the value, for some answers and coins. -/
inductive Yields {Q : Type} {R : Q → Type} {α : Type} : Comp Q R α → α → Prop
  | pure (a) : Yields (.pure a) a
  | query {q k a} (r) : Yields (k r) a → Yields (.query q k) a
  | sample {β : Type} {p : PMF β} {k a} (r) : Yields (k r) a → Yields (.sample p k) a

variable {Q : Type} {R : Q → Type} {M : Model Q R} {G : Type} {RG : G → Type} {Λ : Keys.Lists} (F : Feed Λ) (l : Limits)
  (D P : ℕ) (k : Kind) (Y : Simulation M G RG)

variable (Λ) in
abbrev Scene := Ideal Λ × Y.σ
def Moves (s : Scene Λ Y) (q : Query Λ) (s' : Scene Λ Y) : Prop := ∃ a, Yields (ideal F l D P k Y q s) (a, s')
def Later : Scene Λ Y → Scene Λ Y → Prop := Relation.ReflTransGen fun s s' => ∃ q, Moves F l D P k Y s q s'
def Reached : Scene Λ Y → Prop := Later F l D P k Y ({ now := (0, Λ.init) }, Y.init)

/-- The query makes object `h`, in the state `j`, write in time. -/
def Writes (s : Ideal Λ) (q : Query Λ) (h : ℕ) (j : Job) : Prop := ∃ x c, q = .go h x ∧ s.jobs h = some j ∧
  s.clients j.owner = some c ∧ x.jitter ≤ 300 ∧ s.now.1 + x.jitter ≤ j.began + (if j.op = 1#u8 then 3600 else 300) ∧
  x.fault ≠ some false ∧ (j.phase.swaps → bit P c.2 j s.now.1 x.jitter)

/-- The tokens of client `n` in cell `i` for period `m`. -/
def Ideal.held (s : Ideal Λ) (n m : ℕ) (i : Fin 16) : ℕ := (s.clients n).elim 0 fun c =>
  if m = era P s.now.1 then c.2.purse false i else if m = era P s.now.1 + 1 then c.2.purse true i else 0

/-- The key for a period stays, lists select it and no other, and no key that started earlier follows or returns. -/
def OneKey (w o : ℕ) : Prop := Λ.Sound w o (typ k) → o ≤ P → ∀ s, Reached F l D P k Y s → ∀ m r, s.1.issued (m + 1) = some r →
  (∀ s', Later F l D P k Y s s' → s'.1.issued (m + 1) = some r) ∧ (∀ r', Selects P k s.1.now.2 m r' ↔ r' = r) ∧
  ∀ m' r', m ≤ m' → s.1.issued (m' + 1) = some r' → (∃ e e', Λ.S s.1.now.2 e ∧ Λ.S s.1.now.2 e' ∧ r = vV e.key ∧ r' = vV e'.key ∧
    e.not_before ≤ e'.not_before) ∧ ∀ m'', m' ≤ m'' → s.1.issued (m'' + 1) = some r → r' = r

/-- Client `n` has filled cell `i` for period `m`, and has not taken from or emptied that shelf since. -/
inductive Served (n : ℕ) (i : Fin 16) (m : ℕ) : Scene Λ Y → Prop
  | fill {s q h j s'} : Reached F l D P k Y s → Writes P s.1 q h j → j.phase = .add → j.owner = n → j.cell = i →
      m = era P s.1.now.1 + 1 → Moves F l D P k Y s q s' → Served n i m s'
  | next {s q s'} : Served n i m s → (∀ h j, Writes P s.1 q h j → j.owner = n → j.shelf = m % 3 → j.phase ≠ .take ∧ j.phase ≠ .clear) →
      Moves F l D P k Y s q s' → Served n i m s'

/-- **The anonymity set.** Clients with equal settings pass the test of `visits` if all their cells were served for this
period, and that of `rest` if all were served for the next and they agree on lease and stored key. -/
def Anonymous : Prop := ∀ s, Reached F l D P k Y s → ∀ n n' c a a', s.1.clients n = some (c, a) → s.1.clients n' = some (c, a') →
  let all (m : ℕ) := ∀ i : Fin 16, i.val < c.cells.length → Served F l D P k Y n i m s ∧ Served F l D P k Y n' i m s
  (all (era P s.1.now.1) → ∀ q, a.now q = a'.now q) ∧
  (all (era P s.1.now.1 + 1) → a.lease = a'.lease → a.kept = a'.kept → a.rest = a'.rest)

open _root_.Classical in
/-- Among clients with equal settings, some class for `q` visits has at least the share that `spread` allows. Away from a `Turn`,
and if none of them has a lease, so has some class for the rest. -/
def Crowds : Prop := ∀ s, Reached F l D P k Y s → ∀ (c : accept.Config) (T : Finset ℕ) (a : ℕ → Mem), T.Nonempty →
  (∀ n ∈ T, s.1.clients n = some (c, a n)) → let z := c.cells.length
  (∀ q : ℕ, ∃ n ∈ T, T.card ≤ (min (batch k c) q + 1) ^ z * (T.filter fun x => (a x).now q = (a n).now q).card) ∧
  (¬ Turn D P s.1.now.1 → (∀ n ∈ T, (a n).lease = 0) → ∃ n ∈ T, T.card ≤ 2 * 3 ^ z * (T.filter fun x => (a x).rest = (a n).rest).card)

/-- The states for settings with `z` cells and `b` tokens a refill: in all, and without lead and lease, away from a `Turn`. -/
def Counted : Prop := ∀ c : accept.Config, let z := c.cells.length; let b := batch k c
  ∃ T U : Finset Mem, T.card ≤ (D + 1) * 4202 * 2 * ((b + 1) * (b + 2)) ^ z ∧ U.card ≤ 2 * (3 * (b + 1)) ^ z ∧
    ∀ s, Reached F l D P k Y s → ∀ n a, s.1.clients n = some (c, a) →
      a ∈ T ∧ (¬ Turn D P s.1.now.1 → { a with lead := 0, lease := 0 } ∈ U)

/-- The game goes on while no object of client `n` writes. -/
def Idle (n : ℕ) : Scene Λ Y → Scene Λ Y → Prop :=
  Relation.ReflTransGen fun s s' => ∃ q, Moves F l D P k Y s q s' ∧ ∀ h j, Writes P s.1 q h j → j.owner ≠ n

/-- **What lasts**: after two idle periods a client has its lead and the bit for the stored key, which a new key may have cleared. -/
def Lasts : Prop := ∀ n s s', Idle F l D P k Y n s s' → era P s.1.now.1 + 2 ≤ era P s'.1.now.1 → ∀ c ∈ s.1.clients n,
  ∃ κ : Bool, (κ → c.2.kept) ∧ s'.1.clients n = some (c.1, { lead := c.2.lead, kept := κ })

/-- A cell is marked only if it was not, and stays so in the period. A refill starts once, goes forward, and is past its
mark, in time, only with the cell marked. -/
def OneTry : Prop := ∀ s, Reached F l D P k Y s → ∀ q s', Moves F l D P k Y s q s' →
  (∀ h j c, Writes P s.1 q h j → s.1.clients j.owner = some c → (j.phase = .mark → c.2.tried j.cell = false ∧
      ∃ c' ∈ s'.1.clients j.owner, c'.2.tried j.cell) ∧
    (Phase.mark.ctorIdx < j.phase.ctorIdx → j.phase ≠ .release → c.2.tried j.cell)) ∧
  (∀ n, ∀ c ∈ s.1.clients n, ∀ i, c.2.tried i → era P s'.1.now.1 = era P s.1.now.1 → ∃ c' ∈ s'.1.clients n, c'.2.tried i) ∧
  ∀ h, ∀ j ∈ s.1.jobs h, j.op = 1#u8 → j.used → ∃ j' ∈ s'.1.jobs h, j'.op = 1#u8 ∧ j'.used ∧ j'.owner = j.owner ∧ j'.cell = j.cell ∧
    (j'.phase = j.phase ∨ j'.phase = .idle ∨ j.phase ≠ .idle ∧ j.phase.ctorIdx < j'.phase.ctorIdx) ∧
    (j.phase.ctorIdx ≤ Phase.mark.ctorIdx → Phase.mark.ctorIdx < j'.phase.ctorIdx → j'.phase ≠ .release →
      j.phase = .mark ∧ Writes P s.1 q h j)

/-- Only a refill adds tokens. Emptying leaves none on the shelf, and a step of forgetting changes nothing but the counts of tokens.
**No token requested before the bar was set is stored after the shelf was emptied**: a refill posts after `unbar`, and one
that was past it never adds there. -/
def Forgets : Prop := ∀ s, Reached F l D P k Y s → ∀ q s', Moves F l D P k Y s q s' →
  (∀ n m i, s.1.held P n m i < s'.1.held P n m i → ∃ h j, Writes P s.1 q h j ∧ j.phase = .add ∧ j.owner = n ∧ j.cell = i) ∧
  (∀ h j, Writes P s.1 q h j → j.phase = .clear → ∀ m i, m % 3 = j.shelf → s'.1.held P j.owner m i = 0) ∧
  (∀ h x, ∀ j ∈ s.1.jobs h, q = .go h x → j.op = 3#u8 → ∀ c ∈ s.1.clients j.owner,
    ∃ p, s'.1.clients j.owner = some (c.1, { c.2 with purse := p })) ∧
  ∀ h j g, ∀ x ∈ s.1.jobs g, Writes P s.1 q h j → j.phase = .bar → x.owner = j.owner → Phase.unbar.ctorIdx < x.phase.ctorIdx →
    ∀ s₁ q₁ h₁ j₁ s₂ s₃, Later F l D P k Y s' s₁ → Writes P s₁.1 q₁ h₁ j₁ → j₁.phase = .clear → j₁.owner = j.owner →
      j₁.shelf = x.shelf → Moves F l D P k Y s₁ q₁ s₂ → Later F l D P k Y s₂ s₃ → ∀ q₃ y, Writes P s₃.1 q₃ g y → y.phase ≠ .add

/-- Object `h` has added tokens. -/
def Added (h : ℕ) (s : Scene Λ Y) : Prop := ∃ s₀ q j s₁, Reached F l D P k Y s₀ ∧ Writes P s₀.1 q h j ∧ j.phase = .add ∧
  Moves F l D P k Y s₀ q s₁ ∧ Later F l D P k Y s₁ s

/-- An object that reports tokens has added a batch. -/
def Reports : Prop := ∀ s, Reached F l D P k Y s → ∀ h x n s',
  Yields (ideal F l D P k Y (.go h x) s) (some (.count n), s') → n ≠ 0 → Added F l D P k Y h s

/-- **An object that started over an hour ago shows nothing**: its next step is refused or fails, and nothing else changes. -/
def Expires : Prop := ∀ (s : Scene Λ Y) h x a s', ∀ j ∈ s.1.jobs h, j.began + 3600 < s.1.now.1 →
  Yields (ideal F l D P k Y (.go h x) s) (a, s') → a = none ∧ s' = s ∨
    a = some (.fail .store) ∧ s' = ({ s.1 with jobs := Function.update s.1.jobs h (some { j with phase := .idle }) }, s.2)

/-- A request goes out only at the step from `raise` to `post`, so after `unbar` and the mark, and once for each object (`OneTry`). -/
def Posts : Prop := ∀ s, Reached F l D P k Y s → ∀ h u f b n t s',
  (∀ x, Yields (ideal F l D P k Y (.go h x) s) (some (.post u f b n t), s') →
    (∃ j ∈ s.1.jobs h, j.phase = .raise) ∧ ∃ j ∈ s'.1.jobs h, j.phase = .post) ∧
  ∀ x i, ¬ Yields (ideal F l D P k Y (.start h x i) s) (some (.post u f b n t), s')

end Sylvanite.Tok.Desk
