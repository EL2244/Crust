import Pingo.Game.Wire.Steps

/-! # Pingo: changes of the mirror's state, with the places that they touch

A `Change` says that the state, the record and the ghost have grown, and that they differ only at the places that `V` marks. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- The places that a change may touch: a call of the inner game with the entries of the book that mirror it, or another entry. -/
inductive Touch (Γ : Family)
  | call (x : Inner Γ) | start (pid : Dig) (Y : Layout Γ) (i : Party Γ) | pass (pid : Dig) (Y : Layout Γ) (i : Party Γ)
  | late (pid : Dig) | live (pid : Dig) | owner (pid : Dig) (j : Place Γ) | held (pid : Dig) (j : Place Γ)
  | ready (pid : Dig) (j : Place Γ) | desk (i : Party Γ) (n : ℕ)
/-- Each call in the ledger was allowed when it was made. -/
def Lawful (C : Finset (Party Γ)) (T : Tapes Γ) (l : Ledger Γ) : Prop := ∀ e l', e :: l' <:+ l → ∃ pick, Ledger.Allows C T l' pick e.1
/-- The pool, block and place that a call for an honest signer names. -/
def Ledger.spot (l : Ledger Γ) : Inner Γ → Option (Dig × Serial × Place Γ)
  | .leaf pid b _ j | .commit pid b j | .cells pid b _ j _ | .score pid b _ j _ => some (pid, b, j)
  | .bind ct j | .gate ct j _ | .reply ct j _ | .prove ct _ j | .weights ct j _ | .coin ct j _ => (l.place ct).map fun y => (y.1, y.2.1, j)
  | .part vw j _ | .respond vw j => ((l.scene vw).bind (l.place ·.ct)).map fun y => (y.1, y.2.1, j)
  | _ => none
/-- The call was made between the two states. -/
def New (s s' : Mir Γ) (x : Inner Γ) : Prop := s'.ledger.Has x ∧ ¬ s.ledger.Has x

/-- The state has grown, and it differs only where `V` holds. Calls of oracles, guesses, reads, new entries of the table and
of the record are free. -/
structure Change (C : Finset (Party Γ)) (V : Touch Γ → Prop) (s : Mir Γ) (L : Rec Γ) (h : Ghost Γ)
    (s' : Mir Γ) (L' : Rec Γ) (h' : Ghost Γ) : Prop where
  record : L <:+ L'
  ledger : ∃ l, s'.ledger = l ++ s.ledger ∧ ∀ e ∈ l, tries e.1 ∨ V (.call e.1)
  lawful : Lawful C s'.truth.tapes s'.ledger
  foul : s'.foul → s.foul
  tapes : s'.truth.tapes = s.truth.tapes
  fair : s'.truth.fair = s.truth.fair
  table : ∀ z a, s.book.table z = some a → s'.book.table z = some a
  started : ∀ pid Y i, (s.book.started pid Y i → s'.book.started pid Y i) ∧
    (s'.book.started pid Y i → s.book.started pid Y i ∨ V (.start pid Y i))
  passed : ∀ pid Y i, s'.book.passed pid Y i = s.book.passed pid Y i ∨ V (.pass pid Y i)
  late : ∀ pid, (s.book.late pid → s'.book.late pid) ∧ (s'.book.late pid → s.book.late pid ∨ V (.late pid))
  live : ∀ pid, s'.book.live pid = s.book.live pid ∨ s.book.live pid = none ∧ V (.live pid)
  listed : ∀ c, (s.book.listed c → s'.book.listed c) ∧ (s'.book.listed c → s.book.listed c ∨ ∃ pid, V (.call (.list c pid)))
  entered : ∀ c, (s.book.entered c → s'.book.entered c) ∧
    (s'.book.entered c → s.book.entered c ∨ ∃ pid b, V (.call (.content c pid b)))
  viewed : ∀ c, (s.book.viewed c → s'.book.viewed c) ∧ (s'.book.viewed c → s.book.viewed c ∨ ∃ x, V (.call (.view c x)))
  bound : ∀ c j, (s.book.bound c j → s'.book.bound c j) ∧ (s'.book.bound c j → s.book.bound c j ∨ V (.call (.bind c j)))
  replied : ∀ c j, (s.book.replied c j → s'.book.replied c j) ∧
    (s'.book.replied c j → s.book.replied c j ∨ ∃ x, V (.call (.reply c j x)))
  opened : ∀ c j, (s.book.opened c j → s'.book.opened c j) ∧
    (s'.book.opened c j → s.book.opened c j ∨ ∃ x, V (.call (.opens c j x)))
  gated : ∀ c j i, (s.book.gated c j i → s'.book.gated c j i) ∧
    (s'.book.gated c j i → s.book.gated c j i ∨ V (.call (.gate c j i)))
  leaf : ∀ pid b k j, s'.book.leaf pid b k j = s.book.leaf pid b k j ∨ V (.call (.leaf pid b k j))
  cm : ∀ pid b j, s'.book.cm pid b j = s.book.cm pid b j ∨ V (.call (.commit pid b j))
  padded : ∀ pid b j k, s'.book.padded pid b j k = s.book.padded pid b j k ∨ ∃ w, V (.call (.cells pid b k j w))
  pool : ∀ i n, (s'.book.desk i).pool n = (s.book.desk i).pool n ∨ V (.desk i n)
  approved : ∀ i n, (s'.book.desk i).approved n = (s.book.desk i).approved n ∨ (s.book.desk i).approved n = none ∧ V (.desk i n)
  begun : ∀ i n, (s.book.begun i n → s'.book.begun i n) ∧ (s'.book.begun i n → s.book.begun i n ∨ V (.desk i n))
  named : ∀ i n r x, (s'.book.desk i).pool n = some r → r.stage = .named x → ⟨.bytes, x⟩ ∈ L → (s.book.desk i).pool n = some r
  att : ∀ pid b k j, s'.truth.att pid b k j = s.truth.att pid b k j ∨ New s s' (.leaf pid b k j) ∨
    (∃ w, New s s' (.cells pid b k j w)) ∨ ∃ c, New s s' (.score pid b k j c)
  salt : ∀ pid b k j, ∀ a ∈ s.truth.att pid b k j, ∃ a' ∈ s'.truth.att pid b k j, a'.leaf = a.leaf ∧ a'.salt = a.salt ∧
    (a'.nonce = a.nonce ∨ ∃ w, New s s' (.cells pid b k j w))
  made : ∀ pid b k j, s.truth.att pid b k j = none → (s'.truth.att pid b k j ≠ none ↔ New s s' (.leaf pid b k j))
  sd : ∀ pid b j, s'.truth.sd pid b j = s.truth.sd pid b j ∨ New s s' (.commit pid b j)
  pad : ∀ pid b j k, s'.truth.pad pid b j k = s.truth.pad pid b j k ∨ ∃ w, New s s' (.cells pid b k j w)
  cover : ∀ ct j i, s'.truth.cover ct j i = s.truth.cover ct j i ∨
    s.truth.cover ct j i = none ∧ (V (.call (.gate ct j i)) ∨ ∃ x, V (.call (.reply ct i x)))
  lock : ∀ vw j, s'.truth.lock vw j = s.truth.lock vw j ∨ New s s' (.respond vw j)
  pick : ∀ pid b, s'.truth.pick pid b = s.truth.pick pid b ∨
    ∃ ct j z Y, New s s' (.opens ct j (some z)) ∧ s'.ledger.place ct = some (pid, b, Y)
  msgs : ∀ m ∈ s'.truth.msgs, m ∈ s.truth.msgs ∨ ∃ ct j x, New s s' (.opens ct j (some (m, x)))
  owner : ∀ pid j, h'.owner pid j = h.owner pid j ∨ h.owner pid j = none ∧ V (.owner pid j)
  held : ∀ pid j, h'.held pid j = h.held pid j ∨ h.held pid j = none ∧ V (.held pid j)
  ready : ∀ pid j, h'.ready pid j = h.ready pid j ∨ h.ready pid j = none ∧ V (.ready pid j)

/-- The signer at the place `j` of the name `pid` is run `n` of party `i`. -/
def Owned (s : Mir Γ) (h : Ghost Γ) (i : Party Γ) (n : ℕ) (pid : Dig) (j : Place Γ) : Prop :=
  h.owner pid j = some n ∧ ∃ Y ∈ s.ledger.layout pid, Y.S j = i
/-- The change is made for run `n` of party `i`. The state and ghost are those after the change. -/
structure For (V : Touch Γ → Prop) (s' : Mir Γ) (h' : Ghost Γ) (i : Party Γ) (n : ℕ) : Prop where
  desk : ∀ i' n', V (.desk i' n') → i' = i ∧ n' = n
  call : ∀ x, V (.call x) → ∀ y ∈ Ledger.about s'.ledger x, Owned s' h' i n y.1 y.2
  held : ∀ pid j, V (.held pid j) → Owned s' h' i n pid j
  ready : ∀ pid j, V (.ready pid j) → Owned s' h' i n pid j

/-- What the true game changes when it answers the call `x` on the ledger `l`. -/
structure Alters (l : Ledger Γ) (x : Inner Γ) (t t' : Truth Γ) : Prop where
  tapes : t'.tapes = t.tapes
  fair : t'.fair = t.fair
  att : ∀ pid b k j, t'.att pid b k j = t.att pid b k j ∨ x = .leaf pid b k j ∨
    ∃ a a', t.att pid b k j = some a ∧ t'.att pid b k j = some a' ∧ a'.leaf = a.leaf ∧ a'.salt = a.salt ∧
      ((∃ w, x = .cells pid b k j w) ∨ (∃ c, x = .score pid b k j c) ∧ a'.nonce = a.nonce)
  made : ∀ pid b k j, x = .leaf pid b k j → t.att pid b k j = none ∧ t'.att pid b k j ≠ none
  sd : ∀ pid b j, t'.sd pid b j = t.sd pid b j ∨ x = .commit pid b j
  pad : ∀ pid b j k, t'.pad pid b j k = t.pad pid b j k ∨ ∃ w, x = .cells pid b k j w
  cover : ∀ ct j i, t'.cover ct j i = t.cover ct j i ∨ t.cover ct j i = none ∧ (x = .gate ct j i ∨ ∃ y, x = .reply ct i y)
  lock : ∀ vw j, t'.lock vw j = t.lock vw j ∨ x = .respond vw j
  pick : ∀ pid b, t'.pick pid b = t.pick pid b ∨ ∃ ct j z Y, x = .opens ct j (some z) ∧ l.place ct = some (pid, b, Y)
  msgs : ∀ m ∈ t'.msgs, m ∈ t.msgs ∨ ∃ ct j y, x = .opens ct j (some (m, y))
end Pingo.Game
