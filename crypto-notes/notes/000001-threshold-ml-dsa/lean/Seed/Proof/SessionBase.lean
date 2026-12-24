import Seed.Statement.Session
import Seed.Proof.Tree
import Seed.Proof.UniqueAlg
/-! # The session: paths, honest values in closed form, the invariant, and the shift -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session
open Classical Finset Common Seed.Uq
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}

def Step.rank : Step → ℕ
  | .join => 1 | .deal => 2 | .state => 3 | .answer => 4 | .file => 5 | .echo => 6 | .coin => 7 | .spread => 8
  | .gather => 9 | .show => 10
/-- How far a member has come. -/
def Member.rank {τ : Types} (m : Member p τ) : ℕ := (m.last.map Step.rank).getD 0
/-- m' is a later state of the member m: each field that m has fixed stays. -/
structure Member.Ext {τ : Types} (m m' : Member p τ) : Prop where
  rank : m.rank ≤ m'.rank
  joins : 2 ≤ m.rank → m'.joins = m.joins
  held : 3 ≤ m.rank → m'.held = m.held
  counted : 5 ≤ m.rank → m'.counted = m.counted
  files : 6 ≤ m.rank → m'.files = m.files
  coin : 8 ≤ m.rank → m'.coin = m.coin
  shown : 9 ≤ m.rank → m'.shown = m.shown
  table : 10 ≤ m.rank → m'.table = m.table

namespace Frame
variable {w : Frame p Pr A K G Col k} [Fintype Pr]
abbrev Rule (w : Frame p Pr A K G Col k) := w.Book → w.τ.Run → V → Bool → Prop

/-! ## Paths. The newest call comes first. -/
def after (rule : w.Rule) (z : w.Draws Y) (xs : List w.Call) : w.State := xs.foldr (fun x σ => step z σ rule x) {}
def rep (rule : w.Rule) (real : Bool) : Tree.Rep (w.Draws Y) w.Call (Call.Reply Y) :=
  fun z xs x => reply z (after rule z xs) real (after rule z (x :: xs)) x
/-- The book that the calls alone fix. -/
def bookAfter (rule : w.Rule) (xs : List w.Call) : w.Book := xs.foldr (fun x b => b.step rule x) {}
/-- The parties exposed in a run. -/
abbrev State.C (σ : w.State) (r : w.τ.Run) : Finset F := w.exposedIn σ.book.exposed r
def State.corruptIn (σ : w.State) (s : S) : Finset F := {j ∈ p.committee s | p.party s j ∈ σ.book.corrupt}
/-- The run of a process. -/
def State.run (σ : w.State) (π : Pr) : w.τ.Run := (w.attempt π, (σ.mem π).joins)
/-- σ' is a later state. -/
structure State.Le (σ σ' : w.State) : Prop where
  corrupt : σ.book.corrupt ⊆ σ'.book.corrupt
  exposed : σ.book.exposed ⊆ σ'.book.exposed
  exposedTail : σ.book.exposedTail ⊆ σ'.book.exposedTail
  votes : σ.book.votes ⊆ σ'.book.votes
  tails : σ.book.tails ⊆ σ'.book.tails
  seedTests : σ.book.seedTests ⊆ σ'.book.seedTests
  tailTests : σ.book.tailTests ⊆ σ'.book.tailTests
  asked : σ.book.asked ⊆ σ'.book.asked
  mem : ∀ π, (σ.mem π).Ext (σ'.mem π)
  log : σ.log ⊆ σ'.log
  record : ∀ r D, σ.record r = some D → σ'.record r = some D
  fixed : σ.fixed ⊆ σ'.fixed

/-! ## Honest values in closed form -/
variable (z : w.Draws Y) (r : w.τ.Run)
variable (w) in
def membersOf : Finset F := dom (p := p) r.1 r.2
variable (w) in
def nodesOf (i : F) : Finset F := insert 0 (w.base.streamed r.1 (w.membersOf r) i)
variable (w) in
/-- An honest process can deal at (r, i). -/
def Live (i : F) : Prop := i ∈ w.membersOf r ∧ p.T r.1 ≤ #(w.membersOf r)
def trueKey (v : V) (j h : F) : K := z.key r v j h (w.secret r j h)
def truePairs (j h : F) : Pairs p := fun v => z.pad r v j h (trueKey z r v j h)
def hstream (i j : F) : Point p w.τ := ((w.dealt r i j).map fun c => z.stream r i j c.2).getD 0
def hshare (i x : F) : Point p w.τ := through (w.nodesOf r i)
  (fun j => if j = 0 then ((truePairs z r i 0, z.part r i), z.blind r i) else hstream z r i j) x
def hparts (i j : F) : w.τ.PartD := if j ∈ (w.membersOf r).erase i then (w.dealt r i j).map fun c =>
  (c.1, if j ∈ w.nodesOf r i then none else some (hshare z r i j - hstream z r i j)) else none
def hdealing (i : F) : Dealing (F := F) w.τ := (hparts z r i, fun x => if x ∈ w.nodesOf r i then
  (hshare z r i x).2 + w.base.check (z.weigh r i (hparts z r i)) (hshare z r i x).1 else 0)
def hchecked (i j : F) (d : Dealing (F := F) w.τ) (κ : w.τ.Key) (rest : Option (Point p w.τ)) : Option p.Row :=
  let y := z.stream r i j κ + rest.getD 0
  if (rest = none ↔ j ∈ w.nodesOf r i) ∧
    through (w.nodesOf r i) d.2 j = y.2 + w.base.check (z.weigh r i d.1) y.1 then some y.1 else none
variable (w) in
/-- The key that the member at j takes from a ciphertext. -/
def keyAt (j : F) (c : w.τ.Ct) : K := match r.2 j with
  | some (_, .inl ρ) => w.decaps (.inl ρ) c | _ => w.lasting (p.party r.1 j)
/-- The point that a member at j accepts under dealer i's post d, if its part passes. -/
def accepted (i j : F) (d : Dealing (F := F) w.τ) : Option p.Row :=
  (d.1 j).bind fun y => hchecked z r i j d (w.keyAt r j y.1) y.2
theorem keyAt_keys {π : Pr} {j : F} (h : r.2 j = some (w.keys π)) (c : w.τ.Ct) :
    w.keyAt r j c = w.decaps (.inl π) c := by simp [keyAt, h, keys]

/-! ## The invariant -/
variable (σ : w.State)
/-- Process ρ has dealt in the run r at the point j. -/
def At (ρ : Pr) (r : w.τ.Run) (j : F) : Prop := σ.run ρ = r ∧ w.point ρ = j ∧ 2 ≤ (σ.mem ρ).rank
/-- Process ρ at h has echoed the record of π. -/
def Peer (π ρ : Pr) (h : F) : Prop := At σ ρ (σ.run π) h ∧ 6 ≤ (σ.mem ρ).rank ∧
  (σ.mem ρ).counted = (σ.mem π).counted ∧ (σ.mem ρ).files = (σ.mem π).files
/-- n members said good on dealer i's post d. -/
def Goods (i : F) (d : Dealing (F := F) w.τ) (n : ℕ) : Prop := ∃ J ⊆ w.membersOf r, n ≤ #J ∧
  ∀ j ∈ J, j ∈ σ.C r ∨ ∃ ρ y, At σ ρ r j ∧ (σ.mem ρ).held i = some (d, some y)
/-- A decoded polynomial W: 2f + 1 senders lie on it, each exposed or a peer of π that posted W h as Q says. -/
def Decoded (π : Pr) (W : F → F) (Q : Pr → F → Prop) : Prop := Poly (p.f (w.attempt π) + 1) W ∧
  ∃ J : Finset F, #J = 2 * p.f (w.attempt π) + 1 ∧ ∀ h ∈ J, h ∈ σ.C (σ.run π) ∨ ∃ ρ, Peer σ π ρ h ∧ Q ρ (W h)
/-- The member's point of the coin. -/
def coinPoint (ρ : Pr) : p.Coin := ∑ i ∈ dealers (w.env z ρ) (σ.mem ρ), ((share (σ.mem ρ) i).getD 0).2

/-- What a signed post says, in terms of its maker's state. -/
def Said (π : Pr) (c : Ctx (S := S) w.τ) (b : Body p w.τ) : Prop :=
  let e := w.env z π; let m := σ.mem π; let r := σ.run π; let me := w.point π
  match b with
  | .join ek vk => c = .sid (w.attempt π) ∧ (ek, vk) = w.keys π
  | .deal d => 2 ≤ m.rank ∧ c = .run r ∧ d = hdealing z r me
  | .state x => 3 ≤ m.rank ∧ c = .run r ∧ ∀ i b id, x i = some (b, id) → ∃ d o, m.held i = some (d, o) ∧
      id = (r, i, d) ∧ (b = true → o.isSome) ∧ (b = false → i ≠ me ∧ (d.1 me).isSome ∧ accepted z r i me d = none)
  | .answer y => 4 ≤ m.rank ∧ c = .run r ∧ ∀ j c' o, y j = some (c', o) → c' = w.coins r me j false ∧ j ∈ σ.C r
  | .file y => 5 ≤ m.rank ∧ c = .counted (countedCtx w.plan e m) ∧ y = fileOf w.plan e m
  | .echo => 6 ≤ m.rank ∧ c = .echoed (echoCtx w.plan e m)
  | .coin y => 7 ≤ m.rank ∧ c = .echoed (echoCtx w.plan e m) ∧ y = if Whole e m then some (coinPoint z σ π) else none
  | .spread y => 8 ≤ m.rank ∧ c = .echoed (echoCtx w.plan e m) ∧ ∃ g, m.coin = some g ∧
      y = if Whole e m then some (slices w.plan e m g, shownOf w.plan e m g) else none
  | .gather y => 9 ≤ m.rank ∧ c = .echoed (echoCtx w.plan e m) ∧ ∀ y' ∈ y, ∀ col, ∃ W, y' col = W 0 ∧
      Decoded σ π W fun ρ a => Whole (w.env z ρ) (σ.mem ρ) ∧ ∃ g sl, (σ.mem ρ).coin = some g ∧
        slices w.plan (w.env z ρ) (σ.mem ρ) g me = some sl ∧ sl col = a
  | .show t => 10 ≤ m.rank ∧ c = .sid (w.attempt π) ∧ m.table = some t

/-- What a member's state says. -/
structure Good (π : Pr) : Prop where
  joins0 : (σ.mem π).rank < 2 → (σ.mem π).joins = fun _ => none
  held0 : (σ.mem π).rank < 3 → (σ.mem π).held = fun _ => none
  counted0 : (σ.mem π).rank < 5 → (σ.mem π).counted = fun _ => none
  files0 : (σ.mem π).rank < 6 → (σ.mem π).files = fun _ => none
  passed : (σ.mem π).passed = true ↔ 7 ≤ (σ.mem π).rank
  coin0 : (σ.mem π).coin.isSome ↔ 8 ≤ (σ.mem π).rank
  table0 : (σ.mem π).table.isSome ↔ 10 ≤ (σ.mem π).rank
  joins : 2 ≤ (σ.mem π).rank → (σ.mem π).joins (w.point π) = some (w.keys π) ∧ w.Live (σ.run π) (w.point π) ∧
    ∀ j x, (σ.mem π).joins j = some x → j ∈ p.committee (w.attempt π) ∧ (p.party (w.attempt π) j ∈ σ.book.corrupt ∨
      ∃ ρ, w.attempt ρ = w.attempt π ∧ w.point ρ = j ∧ x = w.keys ρ)
  held : ∀ i d o, (σ.mem π).held i = some (d, o) → i ∈ w.membersOf (σ.run π) ∧
    (i ∈ σ.C (σ.run π) ∨ d = hdealing z (σ.run π) i) ∧
    (i = w.point π → d = hdealing z (σ.run π) i ∧ o = some (hshare z (σ.run π) i i).1) ∧
    (i ≠ w.point π → ∀ y ∈ o, accepted z (σ.run π) i (w.point π) d = some y)
  tally : (σ.mem π).rank = 4 → ∀ i d o, (σ.mem π).held i = some (d, o) → Goods (σ.run π) σ i d ((σ.mem π).tally i).1
  counted : ∀ i d, (σ.mem π).counted i = some d →
    (∃ o, (σ.mem π).held i = some (d, o)) ∧ Goods (σ.run π) σ i d (p.T (w.attempt π))
  dealers : 5 ≤ (σ.mem π).rank → p.T (w.attempt π) ≤ #(dealers (w.env z π) (σ.mem π))
  files : ∀ h y, (σ.mem π).files h = some y → h ∈ w.membersOf (σ.run π) ∧ missing (w.env z π) (σ.mem π) ≠ ∅ ∧
    dom (p := p) (w.attempt π) y = missing (w.env z π) (σ.mem π) ∧ (h ∈ σ.C (σ.run π) ∨ ∃ ρ, At σ ρ (σ.run π) h ∧
      5 ≤ (σ.mem ρ).rank ∧ (σ.mem ρ).counted = (σ.mem π).counted ∧ y = fileOf w.plan (w.env z ρ) (σ.mem ρ))
  listed : 6 ≤ (σ.mem π).rank → missing (w.env z π) (σ.mem π) ≠ ∅ →
    #(dom (p := p) (w.attempt π) (σ.mem π).files) = 2 * p.f (w.attempt π) + 1
  echoes : 7 ≤ (σ.mem π).rank → ∃ J ⊆ w.membersOf (σ.run π), p.T (w.attempt π) ≤ #J ∧
    ∀ j ∈ J, j ∈ σ.C (σ.run π) ∨ ∃ ρ, Peer σ π ρ j
  coin : ∀ g ∈ (σ.mem π).coin, ∀ l, ∃ W, g l = W 0 ∧
    Decoded σ π W fun ρ a => Whole (w.env z ρ) (σ.mem ρ) ∧ coinPoint z σ ρ l = a ∧ 7 ≤ (σ.mem ρ).rank
  shown : 9 ≤ (σ.mem π).rank → if missing (w.env z π) (σ.mem π) = ∅ then (σ.mem π).shown = 0 else ∀ y,
    Decoded σ π (fun x => (σ.mem π).shown x y) fun ρ a => Whole (w.env z ρ) (σ.mem ρ) ∧
      ∃ g, (σ.mem ρ).coin = some g ∧ shownOf w.plan (w.env z ρ) (σ.mem ρ) g y = a
  table : ∀ t ∈ (σ.mem π).table, ∃ g, ∃ W : F → Col → F, (σ.mem π).coin = some g ∧
    t = tableOf w.plan (w.env z π) (σ.mem π) g (w.base.unflat (w.attempt π) (Session.dealers (w.env z π) (σ.mem π))
      fun l => W (-((l.val : F) + 1))) ∧
    ∀ col, Decoded σ π (W · col) fun ρ a => ∃ c y, (ρ, c, .gather (some y)) ∈ σ.log ∧ y col = a

/-- What the book says. -/
structure BookOk (b : w.Book) : Prop where
  tail : b.exposed ⊆ b.exposedTail
  owner : ∀ π ∈ b.exposedTail, p.party (w.attempt π) (w.point π) ∈ b.corrupt
  apart : ∀ y ∈ b.tails, y ∉ b.tailTests

structure Inv : Prop where
  book : BookOk σ.book
  log : ∀ π c b, (π, c, b) ∈ σ.log → Said z σ π c b
  good : ∀ π, Good z σ π
  record : ∀ r D, σ.record r = some D →
    ∃ π, σ.run π = r ∧ 7 ≤ (σ.mem π).rank ∧ D = ((σ.mem π).counted, (σ.mem π).files)
  recorded : ∀ π, 7 ≤ (σ.mem π).rank → σ.record (σ.run π) ≠ none

/-- The event Split has not happened: the points on which processes said good under one post lie on a polynomial. -/
def Fit : Prop := ∀ (r : w.τ.Run) i d, ∃ c, ∀ π y, (w.attempt π, (σ.mem π).joins) = r →
  (σ.mem π).held i = some (d, some y) → y = at' (p.f r.1) c (w.point π)
/-- The record D of the run r is settled: T dealers of the committee, each with f + 1 honest holders. -/
def Settled (D : w.Record) : Prop := p.T r.1 ≤ #(dom (p := p) r.1 D.1) ∧ ∀ i d, D.1 i = some d →
  i ∈ w.membersOf r ∧ ∃ J : Finset F, p.f r.1 + 1 ≤ #J ∧
    ∀ j ∈ J, ∃ ρ y, At σ ρ r j ∧ (σ.mem ρ).held i = some (d, some y)

/-! ## The shift. Dealer i's polynomial in the run r gains δ r i. -/
variable (w) in
abbrev Shift := w.τ.Run → F → F → p.Row
variable (δ : w.Shift)
/-- Each δ r i has degree at most f, and the pads' part has degree below T in i. -/
structure Shape : Prop where
  deg : ∀ r i, Poly (p.f r.1 + 1) (δ r i)
  lin : ∀ r x, Poly (p.T r.1) fun i => (δ r i x).1
def shiftZ : w.Draws Y :=
  let blindOf r i x := w.base.check (z.weigh r i (hparts z r i)) (δ r i x)
  { z with
    part := fun r i => z.part r i + if w.Live r i then (δ r i 0).2 else 0
    blind := fun r i => z.blind r i - if w.Live r i then blindOf r i 0 else 0
    stream := fun r i j κ => z.stream r i j κ +
      if w.Live r i ∧ ∃ c, w.dealt r i j = some (c, κ) then (δ r i j, - blindOf r i j) else 0
    pad := fun r v j h κ => z.pad r v j h κ +
      if j ∈ p.committee r.1 ∧ κ = trueKey z r v j h then (δ r j h).1 v else 0 }
def shiftM {τ : Types} (d : F → p.Row) (m : Member p τ) : Member p τ :=
  { m with held := fun i => (m.held i).map fun x => (x.1, x.2.map (· + d i)) }
def shiftS : w.State := { σ with mem := fun π => shiftM (δ (σ.run π) · (w.point π)) (σ.mem π) }
/-- The shift leaves alone what the parties exposed under the book b hold. -/
structure Spares (b : w.Book) : Prop where
  dealer : ∀ r, ∀ i ∈ w.exposedIn b.exposed r, ∀ x, δ r i x = 0
  holder : ∀ r, ∀ h ∈ w.exposedIn b.exposed r, ∀ i, δ r i h = 0
  tail : ∀ r, ∀ h ∈ w.exposedIn b.exposedTail r, ∀ v, ((δ r 0 h).1 v).1.2 = 0
/-- The round x shows no shifted point of the coin, and its tags do not move. -/
def Quiet : w.Call → Prop
  | .round π x => ∀ m y, out z σ π x = some (m, y) →
      (m.last = some .coin → ∑ i ∈ dealers (w.env z π) m, (δ (σ.run π) i (w.point π)).2 = 0) ∧
      (m.last = some .spread → ∀ g ∈ m.coin, ∀ j v, tag g ((δ (σ.run π) j (w.point π)).1 v) = 0)
  | _ => True
end Frame
end Seed.Session
