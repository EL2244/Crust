import Refine.NunatakCores.Statement.Coordinator
/-! # The rules on items at the coordinator

Section 5 of specs/nunatak-cores.md, on boards alone. They show that the premise Armed of Statement.Coordinator holds in each run. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Rust nunatak_cores Classical
open nunatak_cores.coordinator (Coordinator)
open Common (Bytes)

def Board.ids (b : Board) : List Ident := b.items.map (·.id)
def Board.flights (b : Board) : List Live := b.current.toList ++ b.ahead.toList
/-- The attempts that are ready or in flight, each with the last step that was asked for. -/
def Board.pending (b : Board) : List (Due × ℕ) := b.ready.map (·, 0) ++ b.flights.map fun f => (f.of, f.sent)
/-- 1,280 values of three bits. -/
def Rounding (g : Bytes) : Prop := g.length = 1280 ∧ ∀ x ∈ g, x.val < 8
/-- An item with this name, part and state is known. -/
def Has (l : List Known) (x : Ident) (part : ℕ) (s : Stand) : Prop := ∃ h ∈ l, h.id = x ∧ h.part = part ∧ h.state = s
/-- With n stages, step i asks for block i and step n + 1 for the nonce. Each item that was not asked for is bound to the attempt. -/
def Finds (n : ℕ) (l : List Known) (a : Due × ℕ) : Prop :=
  ∀ i ≤ n, a.2 < (if i = 0 then n + 1 else i) → Has l a.1.names[i]! i (.bound a.1.key)

/-- What the steps of a board keep. -/
structure Tracked (c : Coordinator) (b : Board) : Prop where
  apart : b.ids.Nodup ∧ (b.pending.map (·.1.key)).Nodup
  finds : ∀ a ∈ b.pending, Finds c.group.profile.stages.val b.items a
  nonces : (∀ h ∈ b.items, h.part = 0 → Rounding h.g) ∧ ∀ f ∈ b.flights, c.group.profile.stages.val < f.sent → Rounding f.g
  work : ∀ w ∈ b.work, (∀ a ∈ named w.order, a.length = 1 + c.group.profile.stages.val) ∧ (carried w.order).Nodup ∧
    ∀ x ∈ carriedAt w.order, Has b.items x.1 x.2 .locked
  ended : ∀ e ∈ b.ended, ∀ h ∈ b.items, h.id ∈ e.2 → ∀ y, h.state = .bound y → y.1 = e.1
/-- b' is tracked, and knows no item that b does not know. -/
def Follows (c : Coordinator) (b b' : Board) : Prop := Tracked c b' ∧ b'.ids ⊆ b.ids
/-- The last digest of the batch is new to the board, and each new nonce comes with its g. -/
structure Fresh (b : Board) (o : items.Order) (s : items.Seen) : Prop where
  items : ∀ x ∈ b.ids, x.1 ≠ bytes s.digest.val
  attempts : ∀ a ∈ b.pending, a.1.key.1 ≠ bytes s.digest.val
  roundings : ∀ y ∈ s.g.val, Rounding (bytes y.2.val)
  nonces : ∀ a ∈ (named o).zipIdx, a.1[0]? = some none → ∃ y ∈ s.g.val, y.1.val = a.2 * a.1.length

/-- **The first board is tracked, each step keeps a board tracked, and a tracked board is armed.** Only a pass brings new items, and
these carry the last digest of its batch. -/
def StaysArmed : Prop := ∀ c : Coordinator,
  Tracked c ⟨[], [], [], (0, 0), none, [], none, none, none, none, false, [], none, [], ⟨0, 0, 0, 0, 0, 0⟩⟩ ∧
  ∀ b, Tracked c b → Armed c b ∧ (∀ ctx M, Follows c b (b.begin c ctx M).2) ∧ Follows c b (b.resume c).2 ∧
    (∀ answers, Follows c b (b.approve c answers).2 ∧ Follows c b (b.round c answers).2) ∧
    Follows c b (b.ask c).2 ∧ Follows c b b.fail ∧ Follows c b b.discard ∧
    (b.work = none → ∀ n, let r := carry (1 + c.group.profile.stages.val) b.cleared.items n
      Follows c b (b.cleared.shed c n) ∧ Follows c b { b.cleared with items := r.1 } ∧
      ∀ w : coordinator.Work, named w.order = r.2.2 → Follows c b { b.cleared with items := r.1, work := some w }) ∧
    ∀ w ∈ b.work, (∀ watch, Follows c b { b with work := some { w with watch } }) ∧
      ∀ s, FitSeen w.order s → Fresh b w.order s →
        Tracked c (b.pass w s) ∧ ∀ x ∈ (b.pass w s).ids, x ∈ b.ids ∨ x.1 = bytes s.digest.val

/-- **An item serves once.** When a block or the nonce is asked for, its item was known, and it is then unknown and listed as spent. A
request names free items alone, each once and in its own part. It locks them, and changes no item that is not free. -/
def SpendsOnce : Prop :=
  (∀ (c : Coordinator) (b : Board) mu f, Tracked c { b with current := some f } → f.sent ≤ c.group.profile.stages.val →
    let x := f.of.names[(f.sent + 1) % (c.group.profile.stages.val + 1)]!
    x ∈ b.ids ∧ x ∉ (b.advance c mu f).2.ids ∧ (b.advance c mu f).2.spent = b.spent ++ [x]) ∧
  ∀ parts (l : List Known) n, (l.map (·.id)).Nodup → let r := carry parts l n
    r.2.2.flatten.reduceOption.Nodup ∧ List.Forall₂ (fun h h' => h' = h ∨ h.state = .free ∧ h' = { h with state := .locked }) l r.1 ∧
    ∀ a ∈ r.2.2, a.length = parts ∧ ∀ i x, a[i]? = some (some x) → Has l x i .free ∧ Has r.1 x i .locked

end Refine.NunatakCores
