import Refine.Serac.Statement.Coordinator
/-! # The rules on items at the coordinator

Section 7 of specs/serac.md, on boards alone. They show that the premise Armed of Statement.Coordinator holds in each run. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Classical
open serac.coordinator (Coordinator)
open Refine.NunatakCores (Ident Stand Due)
open Common (Bytes)

/-- The names of the known blocks and nonces, and of the free kits. -/
def Board.ids (b : Board) : List Ident := b.items.map (·.id)
def Board.kits (b : Board) : List Ident := b.pools.flatMap fun s => s.free.map (s.id, ·.1)
def Board.flights (b : Board) : List Live := b.current.toList ++ b.ahead.toList
/-- The attempts that are ready or in flight, each with the last step that was asked for. -/
def Board.pending (b : Board) : List (Due × ℕ) := b.ready.map (·, 0) ++ b.flights.map fun x => (x.of, x.sent)
abbrev Board.keys (b : Board) : List Ident := b.pending.map (·.1.key)
/-- An item with this name, part and state is known. -/
def Has (l : List Known) (x : Ident) (part : ℕ) (s : Stand) : Prop := ∃ h ∈ l, h.id = x ∧ h.part = part ∧ h.state = s
/-- With n stages, step i asks for block i and step n + 1 for the nonce. Each item that was not asked for is bound to the attempt. -/
def Finds (n : ℕ) (l : List Known) (a : Due × ℕ) : Prop :=
  ∀ i ≤ n, a.2 < (if i = 0 then n + 1 else i) → Has l a.1.names[i]! i (.bound a.1.key)
/-- All sums of deposits have their sizes, for t signers and n stages. An attempt has those of its kit and its nonce once it has asked for them. -/
structure Stocked (t n : ℕ) (b : Board) : Prop where
  nonces : ∀ h ∈ b.items, h.part = 0 → h.sums.Holds (256, 0)
  pools : ∀ s ∈ b.pools, s.sums.Holds (129, 1) ∧ ∀ κ ∈ s.free, κ.2.Holds (1 + t, 63 + t)
  flights : ∀ x ∈ b.flights, (n ≤ x.sent → x.kit.Holds (1 + t, 63 + t)) ∧ (n < x.sent → x.nonce.Holds (256, 0))

/-- What the steps of a board keep. -/
structure Tracked (c : Coordinator) (b : Board) : Prop where
  apart : b.ids.Nodup ∧ b.kits.Nodup ∧ b.keys.Nodup
  finds : ∀ a ∈ b.pending, Finds (stages c.group.profile) b.items a
  sums : c.group.profile.kind = .First → Stocked (T c.group.profile) (stages c.group.profile) b
  work : ∀ w ∈ b.work, (carried w.order).Nodup ∧ (∀ a ∈ named w.order, a.length = 1 + stages c.group.profile ∧ a[0]! ≠ none ∧
    ∀ i x, a[i]? = some (some x) → Has b.items x i .locked) ∧ ∀ n, c.group.profile.kind = .First → w.order.task ≠ .Nonces n none
/-- b' is tracked, and knows no item, kit or attempt that b does not know. -/
def Follows (c : Coordinator) (b b' : Board) : Prop := Tracked c b' ∧ b'.ids ⊆ b.ids ∧ b'.kits ⊆ b.kits ∧ b'.keys ⊆ b.keys
/-- No known item, free kit or pending attempt bears this last digest. The name of a pool with no free kit is not read. -/
def Fresh (b : Board) (g : Bytes) : Prop := ∀ x ∈ b.ids ++ b.kits ++ b.keys, x.1 ≠ g

/-- **The first board is tracked, each step keeps a board tracked, and a tracked board is armed.** Only a pass brings new items and kits,
and these carry the last digest of its batch. A digest that passes the test of batch is Fresh, and stays so until the pass. -/
def StaysArmed : Prop := ∀ c : Coordinator, Row c.group.profile → Tracked c empty ∧
  (∀ b g, (¬ b.Knows g → Fresh b g) ∧ ∀ b', Follows c b b' → Fresh b g → Fresh b' g) ∧
  ∀ b, Tracked c b → Armed c b ∧ (∀ ctx M, Follows c b (b.begin c ctx M).2) ∧ Follows c b (b.resume c).2 ∧
    (∀ answers, ∀ s ∈ b.round c answers, Follows c b s.2) ∧ (∀ attempts nonces, Follows c b (b.lacks c attempts nonces).2) ∧
    Follows c b (b.ask c).2 ∧ (∀ ended, Follows c b (b.fail c ended)) ∧ Follows c b b.discard ∧
    (b.work = none → ∀ want n, let b' := b.cleared.locked c want n
      Follows c b b' ∧ Follows c b { b' with items := restate b'.items .locked .free } ∧ ∀ turn (w : coordinator.Work),
        ¬ b.cleared.Short c want n → b.cleared.Sets c n want w.order.task → Follows c b { b' with turn, work := some w }) ∧
    ∀ w ∈ b.work, (∀ relay, Follows c b { b with work := some { w with relay } }) ∧
      ∀ ended answers sums seen, b.deposits c ended answers = .ok sums → seen.length = (named w.order).length → Fresh b (bytes w.relay.g.val) →
        let b' := b.pass w sums seen
        Tracked c b' ∧ ∀ x ∈ b'.ids ++ b'.kits, x ∈ b.ids ++ b.kits ∨ x.1 = bytes w.relay.g.val

/-- **An item serves once at the coordinator.** When a block or the nonce is asked for, it was known and is then unknown, and a block is
listed as spent. The kit that the last stage names was free, lies in the pool of the nonce if this has one, and is then unknown. A request
names free items alone, each once and in its own part. It locks them, and changes no item that is not free. -/
def ServesOnce : Prop :=
  (∀ (c : Coordinator) (b : Board) M x, Tracked c { b with current := some x } →
    let n := stages c.group.profile
    let b' := (b.advance c M x).2
    (x.sent ≤ n → let y := x.of.names[(x.sent + 1) % (n + 1)]!
      y ∈ b.ids ∧ y ∉ b'.ids ∧ b'.spent = b.spent ++ if x.sent < n then [y] else []) ∧
    (x.sent + 1 = n → b.source x ≠ none → ∃ κ ∈ b.kits, κ ∉ b'.kits ∧ (∀ h ∈ itemOf b.items x.of.names[0]!, ∀ g ∈ h.pool, κ.1 = g) ∧
      ∃ x' ∈ b'.current, x'.d = withKit x.d κ ∧ x'.pool = κ.1)) ∧
  ∀ n (l : List Known) parts, (l.map (·.id)).Nodup → let r := carry n l parts
    r.2.2.flatten.Nodup ∧ List.Forall₂ (fun h h' => h' = h ∨ h.state = .free ∧ h' = { h with state := .locked }) l r.1 ∧
    r.2.2.length = parts ∧ ∀ i, ∀ a ∈ r.2.2[i]?, a.length ≤ n ∧ ∀ x ∈ a, Has l x i .free ∧ Has r.1 x i .locked

end Refine.Serac
