import Refine.OutsideTables.Statement.Signer
/-! # The rules on items

The rules of section 5 of specs/outside-tables.md on the order of steps and on the use of items, along all calls of a signer from its start. They speak of the specification, which
Statement.Signer ties to the code call by call. -/
noncomputable section
namespace Refine.OutsideTables
open Aeneas Aeneas.Std Rust outside_tables Refine.SeedEngine Classical
open outside_tables.list (Lasting)
open outside_tables.signer (Approval)
open Common (Bytes)
open Refine.Frazil (Chosen)

/-- What an entry that passes has done. -/
inductive Event
  | listed (coin : Item) (S : ℕ) (μ : Bytes) (items : List Item)
  | seeded (coin : Item)
  | masked (coin : Item) (i : ℕ) (kit : Item)
  | opened (coin : Item) (i : ℕ)
  | answered (coin : Item) (i : ℕ) (attempt : Item)
  | responded (attempt : Item) (c : Option Chosen)
  | shown (coin : Item) (i b : ℕ)
/-- The event of the entry at the head of b, from the memory m to m'. -/
def event (m m' : Memory) (b : Bytes) : List Event := let kind := (b.getD 0 0).val; let i := (b.getD 11 0).val
  if kind = 0 then m'.lists.getLast?.toList.map fun o => .listed o.coin o.S o.mu o.items
  else (m.lists.find? (·.coin.short = piece b 1 10)).toList.flatMap fun o => o.places[i]?.toList.flatMap fun x => match kind with
    | 1 => [.seeded o.coin] | 2 => [.masked o.coin i x.kit] | 3 => [.opened o.coin i] | 4 => [.answered o.coin i x.attempt] | 5 => [.responded x.attempt x.pick]
    | 6 => [.shown o.coin i (b.getD 12 0).val] | _ => []
/-- The events of all entries of a message that pass, also if a later one is refused and nothing is sent. -/
def events (s : Lasting) : ℕ → Pass → Bytes → List Event
  | _, _, [] | 0, _, _ => []
  | n + 1, x, b => match x.memory.entry s x.approval b with
    | some (.ok y, m) => event x.memory m b ++ events s n (x.after b y.2 m) (b.drop y.1)
    | _ => []

/-- The memory after all calls so far, the names of all batches that were taken, and the events. A batch that is taken has a new name. -/
inductive Lived (s : Lasting) : Memory → List Bytes → List Event → Prop
  | new : Lived s {} [] []
  | salt {m seen log} x d : Lived s m seen log → Lived s { m with salt := x, newest := d } seen log
  | join {m seen log} b y : Lived s m seen log → m.joins s b = .ok y → Lived s { m with salt := none, live := some y } seen log
  | drop {m seen log} : Lived s m seen log → Lived s { m with live := none } seen log
  | take {m seen log} b rid o h : Lived s m seen log → m.live = some (rid, o) → takes s rid o b = .ok () → Stocks s.record.profile o b rid h →
      rid ∉ seen → Lived s { m with live := none, stock := m.stock ++ [h] } (rid :: seen) log
  | sign {m seen log} A b y : Lived s m seen log → m.sign s A b = some y → Lived s y.2 seen (log ++ events s 256 ⟨[], m, A, none⟩ b)
  | withdraw {m seen log} (keep : Opened → Bool) : Lived s m seen log → Lived s { m with lists := m.lists.filter keep } seen log
  | sweep {m seen log} : Lived s m seen log → Lived s m.sweep seen log
  | discard {m seen log} : Lived s m seen log → Lived s { m with lists := [], stock := [] } seen log

/-- **One use.** The memory stays in shape. A coin serves one list, a kit is masked once, an attempt is answered once and responds under one
pick, and only after its answer. The steps of a position come in their order. A position is answered first or after a showing of 0 at the
one before, and none follows a showing of 1. An item is listed again only after a showing of 1 on its earlier list. -/
def OneUse : Prop := ∀ s m seen log, FitLasting s → Lived s m seen log → FitMemory s.record.profile m ∧
  (log.filterMap fun | .listed n _ _ _ => some n | _ => none).Nodup ∧ (log.filterMap fun | .masked _ _ k => some k | _ => none).Nodup ∧
  (log.filterMap fun | .answered _ _ a => some a | _ => none).Nodup ∧
  (∀ a c c', .responded a c ∈ log → .responded a c' ∈ log → c = c' ∧ c ≠ none) ∧
  ∀ before e after, log = before ++ e :: after → match e with
    | .responded a _ => ∃ n i, .answered n i a ∈ before
    | .listed _ _ _ items => items.Nodup ∧ ∀ early n S μ l late, before = early ++ .listed n S μ l :: late → ∀ x ∈ items, x ∈ l → ∃ j, .shown n j 1 ∈ late
    | .seeded n => (∃ S μ l, .listed n S μ l ∈ before) ∧ .seeded n ∉ before
    | .masked n i _ => .seeded n ∈ before ∧ (i = 0 ∨ ∃ k, .masked n (i - 1) k ∈ before)
    | .opened n i => (∃ k, .masked n i k ∈ before) ∧ .opened n i ∉ before
    | .answered n i _ => .opened n i ∈ before ∧ (i = 0 ∨ .shown n (i - 1) 0 ∈ before) ∧ ∀ j, .shown n j 1 ∉ before
    | .shown n i _ => ∃ a, .answered n i a ∈ before

/-- The event is a step on the list with the coin n, or the response of an attempt that was answered on this list. -/
def Event.On (log : List Event) (n : Item) : Event → Prop
  | .listed c .. | .seeded c | .masked c .. | .opened c _ | .answered c .. | .shown c .. => c = n
  | .responded a _ => ∃ i, .answered n i a ∈ log
/-- A point inside the message b: the entries that may still come, the pass so far, the rest of the message and the events so far. -/
inductive Inside (s : Lasting) (m : Memory) (A : Option Approval) (b : Bytes) : ℕ → Pass → Bytes → List Event → Prop
  | start : Inside s m A b 256 ⟨[], m, A, none⟩ b []
  | next {k x r t} y m' : Inside s m A b (k + 1) x r t → x.memory.entry s x.approval r = some (.ok y, m') →
      Inside s m A b k (x.after r y.2 m') (r.drop y.1) (t ++ event x.memory m' r)
/-- **Steps bind to their list.** At each point of each message, and so between calls, each open list stands in the log with its signers,
message and items, takes no step before its seeds, and holds the picks on its message and seeds. An answered attempt and a masked kit are
never free again, while an attempt that is freed before its answer can be masked and opened again under another challenge. A list that has
ended in any way takes no further step and does not open again. Mask and Answer take the items at their position of the list. Mask and
Show come once at a position. A response comes under a pick on the message of the list that answered its attempt, and no clause binds it
to the commitment of the attempt or to the coin. No step follows a showing of 1. A restart keeps the names and the log. -/
def Binds : Prop := ∀ s m seen log, Lived s m seen log → let g := s.record.group
  (∀ A b k z r t, Inside s m A b k z r t → let now := log ++ t
    (∀ o ∈ z.memory.lists, .listed o.coin o.S o.mu o.items ∈ now ∧ ∀ i, ∀ x ∈ o.places[i]?, (o.seeds = none → x.step = .Listed) ∧
      ∀ c ∈ x.pick, ∃ seeds ∈ o.seeds, pickAt g o.mu seeds o.first i (fun k => (nats x.took.w.val)[k.val]!) = some (some c)) ∧
    (∀ n i x, .answered n i x ∈ now ∨ .masked n i x ∈ now → ∀ h ∈ z.memory.stock, ridOf h = x.rid → ¬ Free h x.kind x.index) ∧
    ∀ n S μ l, .listed n S μ l ∈ now → (∀ o ∈ z.memory.lists, o.coin ≠ n) →
      (∀ e ∈ events s k z r, ¬ e.On now n) ∧ ∀ y ∈ m.sign s A b, ∀ o ∈ y.2.lists, o.coin ≠ n) ∧
  (∀ before e after, log = before ++ e :: after → let Open (n : Item) := ∀ j, Event.shown n j 1 ∉ before
    match e with
    | .listed .. => True
    | .seeded n | .opened n _ => Open n
    | .masked n i k => Open n ∧ (∃ S μ l, .listed n S μ l ∈ before ∧ l[2 * i + 1]? = some k) ∧ ∀ k', .masked n i k' ∉ before
    | .answered n i a => ∃ S μ l, .listed n S μ l ∈ before ∧ l[2 * i]? = some a
    | .responded a c => ∃ n i S μ l, Open n ∧ .listed n S μ l ∈ before ∧ .answered n i a ∈ before ∧
        ∀ x ∈ c, ∃ seeds first w, pickAt g μ seeds first i w = some (some x)
    | .shown n i _ => Open n ∧ ∀ b, .shown n i b ∉ before) ∧
  Lived s {} seen log

/-- **A new salt gives a new name.** Two joins that give one name read one request and one salt, or their two requests collide under the
hash of names. -/
def Names : Prop := ∀ s (m m' : Memory) b b' rid o o', m.joins s b = .ok (rid, o) → m'.joins s b' = .ok (rid, o') →
  let input (b : Bytes) := le 4 b.length ++ b
  (b = b' ∧ m.salt = m'.salt) ∨ (input b ≠ input b' ∧ digest "seed-engine/name" (input b) = digest "seed-engine/name" (input b'))

/-- **An approval serves one List of the call that takes it,** on its record, its signers and its message. That it serves one call rests
on the move of a value with no Clone, which the translation drops, and on the caller. -/
def Approves : Prop := ∀ s (m : Memory) A b, let l := (events s 256 ⟨[], m, A, none⟩ b).filterMap fun | .listed _ S μ _ => some (S, μ) | _ => none
  l = [] ∨ ∃ a ∈ A, a.record = s.record.«name» ∧ l = [(a.signers.val, bytes a.mu.val)]

end Refine.OutsideTables
