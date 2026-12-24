import RobustTables.Proof.Sound.Plan

/-! # Progress: runs under fixed functions

A run under fixed functions is read as a relation between states. This file defines the relations for moves and for orders, the values that
oracles give, what each state meets, what stays from one state to a later one, and what it means that an order meets no luck. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal bits Valid)

/-- The program can end with the value `b` in the state `t`, if its calls go by the relation `step`. -/
def Path {Q α σ : Type} {R : Q → Type} (step : (x : Q) → σ → R x → σ → Prop) : Prog Q R α → σ → α → σ → Prop
  | .ret a, s, b, t => b = a ∧ t = s
  | .draw l k, s, b, t => ∃ x ∈ l.support, Path step (k x) s b t
  | .ask x k, s, b, t => ∃ r u, step x s r u ∧ Path step (k r) u b t

namespace Firm
variable {p : Profile} {X : Firm p}

/-! ## The values of the oracles -/
namespace Fixed
variable (g : X.Fixed)
def hash (x : Bytes) : Out := g (.inl (.inl (.inl x)))
def table (z : Table X.R) : z.Val := g (.inl (.inl (.inr z)))
def stream (z : Wire.Hash X.R) : z.Val := g.table (.hash z)
def late (z : X.Late) : z.Val := g (.inl (.inr (.inl z)))
def masks (d : X.Dispute) : Sym2 p.Party → X.Both := g (.inl (.inr (.inr d)))
def early (z : X.Early) : z.Val := g (.inr (.inl z))
def keys (a : Name) : X.Keys := g (.inr (.inr a))
def tag (v : View p) (i : Fin 16) (j : p.Party) (k : X.Keyed) : Tag := g.late (.tag v i j k)
/-- The hidden keys of a list. -/
def secrets (l : Listing p) : Secrets X.R := (g.table (.coinKeys l.coin), fun i => g.table (.kitKeys (position { list := l } i).kit))
def pads (C : Finset p.Party) (l : Label p) : Sym2 p.Party → l.Msg X.R := fun e =>
  if Meets C e then (g.late (.known l) : Sym2 p.Party → l.Msg X.R) e else (g.table (.pads l) : Sym2 p.Party → l.Msg X.R) e
/-- The pads of `j` toward `i` at all places up to a view. -/
def pairPads (C : Finset p.Party) (j : p.Party) (v : View p) (i : p.Party) : X.Opens :=
  ((trail v).map fun l => spread l (l.gather j fun _ => g.pads C l s(j, i))).sum
/-- The Commit that these keys, shares and points give. -/
def remade (A : Mat) (a : Name) (j : p.Party) (c : X.Claimed) : Sent := X.cut (X.commitTerms A a j c.μ (g.early (.noise a j c.η c.shares))
  fun l => if l ∈ (members a).erase j then g.early (.pad a s(j, l) (c.keys l)) else 0)
/-- The true values of (A1). -/
def truth (C' : Finset p.Party) (F : X.Front) (V : Vault p) (a : Name) (j : p.Party) : X.Claimed :=
  claimed C' (F.at' (some (.attempt a))) a (V.nonces a).x (V.nonces a).mask (g.keys a) j
/-- The Commit of honest code. -/
def honest (C' : Finset p.Party) (key : Key) (F : X.Front) (V : Vault p) (a : Name) (j : p.Party) : Sent := g.remade key.1.2 a j (g.truth C' F V a j)
/-- The record of calls holds the values of the oracles. -/
def Holds (T : X.Asked) : Prop := ∀ z y, T z = some y → y = g.early z
end Fixed

/-! ## What each state meets, and what stays -/
variable (C C' : Finset p.Party) (Q : ℕ) (key : Key)
/-- The desk has the points of the key and of all items of the list. -/
def Laid (W : Desk X.R) (l : Listing p) : Prop := W.named none ≠ none ∧ ∀ y ∈ .coin l.coin :: l.items, W.named (some y) ≠ none
/-- The view masks positions of its list alone. -/
def Within (v : View p) : Prop := (v.steps.map (·.2)).sum ≤ v.list.positions.length ∧ v.list.positions.length ≤ 16
/-- Facts on each state of a run. -/
structure Sane (s : X.State) : Prop where
  key : ∀ k ∈ s.2.1.desk.book.key, k = key.pub
  named : ∀ y, s.1.names (some y) ≠ none → y ∈ s.2.1.desk.book.made
  desk : ∀ y m, s.2.1.desk.named y = some m → s.1.names y = some m
  stage : ∀ j b, s.1.stage j b ∈ [Stage.locked, .ready, .passed] → s.1.names none ≠ none ∧ ∀ y ∈ X.items b, s.1.names (some y) ≠ none
  marked : ∀ j y, s.2.1.desk.book.mark j y ≠ none → j ∉ C ∧ s.2.1.desk.named none ≠ none ∧ s.2.1.desk.named (some y) ≠ none
  called : ∀ j, ∀ v ∈ s.2.1.desk.book.called j, Laid s.2.1.desk v.list ∧ Within v
  lists : ∀ j n o, s.2.1.desk.book.lists j n = some o → s.2.1.seen j n = some o
  seen : ∀ j n o, s.2.1.seen j n = some o → o.view.list.coin = n ∧ o.view ∈ s.2.1.desk.book.called j ∧ o.sent = done o.view ∧
    o.chals.length = (o.view.steps.map (·.2)).sum ∧ s.2.1.desk.book.mark j (.coin n) = some .spent
/-- What stays from the state `s` to a later one. -/
structure Later (s t : X.State) : Prop where
  key : ∀ k, s.2.1.desk.book.key = some k → t.2.1.desk.book.key = some k
  made : s.2.1.desk.book.made ⊆ t.2.1.desk.book.made
  names : ∀ y m, s.1.names y = some m → t.1.names y = some m
  points : ∀ a, s.1.names (some (.attempt a)) ≠ none → t.1.points a = s.1.points a
  desk : ∀ y m, s.2.1.desk.named y = some m → t.2.1.desk.named y = some m
  nonces : ∀ a, .attempt a ∈ s.2.1.desk.book.made → t.2.2.nonces a = s.2.2.nonces a
  kits : ∀ κ, .kit κ ∈ s.2.1.desk.book.made → t.2.2.kits κ = s.2.2.kits κ
  coins : ∀ n, .coin n ∈ s.2.1.desk.book.made → t.2.2.coins n = s.2.2.coins n
  shifts : ∀ x y, s.2.2.shifts x = some y → t.2.2.shifts x = some y
  called : ∀ j, s.2.1.desk.book.called j ⊆ t.2.1.desk.book.called j
  seen : ∀ j n o, s.2.1.seen j n = some o → ∃ o', t.2.1.seen j n = some o' ∧ o'.view.list = o.view.list ∧ o.chals <+: o'.chals

/-! ## Moves and orders -/
variable (g : X.Fixed)
/-- The host of `played`. -/
def host : (x : Bytes ⊕ X.Move) → X.State → X.Whole (Two (fun _ => Out) Move.Reply x × X.State)
  | .inl z, s => (·, s) <$> lift (lift (call (R := Two (fun _ => Out) Table.Val) (.inl z))) | .inr x, s => move C C' Q key x s
/-- One move under fixed functions. -/
def Moves (x : Bytes ⊕ X.Move) (s : X.State) (r : Two (fun _ => Out) Move.Reply x) (t : X.State) : Prop := (r, t) ∈ (fixed g (host C C' Q key x s)).support
/-- A run of a player under fixed functions. -/
abbrev Plays {α : Type} (A : X.Player α) (s : X.State) (a : α) (t : X.State) : Prop := Path (Moves C C' Q key g) A s a t
variable (Z : X.Cheats)
/-- The record of the network and the state of the holders. -/
abbrev Both' := X.Net Z.σ × X.State
/-- The errors of a dispute, from the points on the desk. -/
def errorsAt (W : Desk X.R) (V : Vault p) (d : X.Dispute) : X.Opens :=
  below d.height (∑ j ∈ d.view.list.signers, (terms C' W (values key V) (g.secrets d.view.list) d.view d.chals j - d.dl j))
/-- The true points in a run of (Z1), from the points on the desk. -/
def Check.truthAt (x : Check p) (W : Desk X.R) (V : Vault p) (j : p.Party) : Vec 5 Fq := let a := (position x.v x.i).attempt
  if x.second then placesAt C' key W V x.v x.i x.c j
  else response C' (W.at' none) (W.at' (some (.attempt a))) (modq key.2.1) (V.nonces a).mask x.c j
/-- The order meets no luck in this state. -/
def Good : (x : X.Deed) → Both' Z → x.Reply → Prop
  | .inl (.inr (.late (.tag v i j k))), (_, _, W, V), _ => Laid W.desk v.list → Within v → Released v i →
      let k' := k.right C' (W.desk.setting []) (g.secrets v.list) v i j
      (g.tag v i j k = g.tag v i j k' → k = k') ∧ (k = k' → j ∉ C' → v ∈ W.desk.book.called j → v.steps ≠ [] →
        ∀ o, W.seen j v.list.coin = some o → done v ≤ o.chals.length → ∃ B, Shows C key V v o.chals B i j k)
  | .inl (.inr (.account S c)), (_, _, W, V), _ => ∀ j ∈ S \ C, ∀ d mine ψ, c j = .inr (.row d mine ψ) → Laid W.desk d.view.list → Within d.view →
      dot (g.late (.weights d)) (errorsAt C' key g W.desk V d) = 0 → errorsAt C' key g W.desk V d = 0
  | .inl (.inr (.early z)), (N, _), y => ∀ z' y', N.asked z' = some y' → ¬ Clash C z y z' y'
  | .inr x, (N, _, W, V), (_, χ) => (∀ y ∈ .coin x.v.list.coin :: x.v.list.items, y ∈ N.fixed) → Laid W.desk x.v.list → x.i.val < x.v.list.positions.length →
      ∀ j ∈ x.S ∩ C, let y := x.truthAt C' key W.desk V j
        (if x.second then laneSums χ (x.Z j) = laneSums χ y else ∑ t, χ t * X.emb (x.Z j t) = ∑ t, χ t * X.emb (y t)) → x.Z j = y
  | _, _, _ => True
/-- One order under fixed functions. -/
def Carries : (x : X.Deed) → Both' Z → x.Reply → Both' Z → Prop
  | .inl z, u, r, u' => Plays C C' Q key g (network C Z z u.1) u.2 (r, u'.1) u'.2
  | .inr x, u, r, u' => r.2 = g.late (.lanes x.v x.i r.1) ∧ u' = u
/-- One order that meets no luck. -/
def Does (x : X.Deed) (u : Both' Z) (r : x.Reply) (u' : Both' Z) : Prop := Carries C C' Q key g Z x u r u' ∧ Good C C' key g Z x u r
/-- A run of the coordinator that meets no luck. -/
abbrev Runs' {α : Type} (A : X.Office' α) (u : Both' Z) (a : α) (u' : Both' Z) : Prop := Path (Does C C' Q key g Z) A u a u'
/-- The same for code with no run of (Z1). -/
abbrev Runs {α : Type} (A : X.Office α) (u : Both' Z) (a : α) (u' : Both' Z) : Prop := Path (fun z => Does C C' Q key g Z (.inl z)) A u a u'
/-- What the cheaters change when they act: their memory, the record of their calls and the table of shifts. -/
structure Quiet (u u' : Both' Z) : Prop where
  front : u'.2.1 = u.2.1
  held : u'.2.2.1 = u.2.2.1
  vault : ∃ T, u'.2.2.2 = { u.2.2.2 with shifts := T } ∧ ∀ x y, u.2.2.2.shifts x = some y → T x = some y
  fixed : u'.1.fixed = u.1.fixed
  roots : u'.1.roots = u.1.roots
  asked : ∀ z, u.1.asked z ≠ none → u'.1.asked z ≠ none
  holds : g.Holds u.1.asked → g.Holds u'.1.asked
/-- Facts on the record of the network. -/
structure Netted (u : Both' Z) : Prop where
  fixed : ∀ y ∈ u.1.fixed, u.2.1.names none ≠ none ∧ u.2.1.names (some y) ≠ none
  holds : g.Holds u.1.asked
end Firm
open Firm
namespace Sound

/-- Each move keeps the facts on states, and what stays. -/
def Keeps : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (key : Key) (g : X.Fixed), X.Fine C C' ε →
  Sane C key (({}, {}, {}) : X.State) ∧ ∀ x s r t, Moves C C' Q key g x s r t → Sane C key s → Sane C key t ∧ Later s t
/-- Once the key is named, each order keeps the facts on the network, and the items that are made and the calls of the cheaters stay. -/
def KeepsNet : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (key : Key) (g : X.Fixed) (Z : X.Cheats), X.Fine C C' ε →
  ∀ x u r u', Carries C C' Q key g Z x u r u' → Sane C key u.2 → u.2.2.1.desk.book.key ≠ none → u.2.1.names none ≠ none → Netted g Z u →
    Netted g Z u' ∧ u.1.fixed ⊆ u'.1.fixed ∧ ∀ z, u.1.asked z ≠ none → u'.1.asked z ≠ none
/-- An end with no lucky event is the end of a run that meets no luck. -/
def Unlucky : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ) (g : X.Fixed) (key : Key)
  (next : Books p → Turn p) (n : ℕ), X.Fine C C' ε → ∀ r ∈ (fixed g (played C C' Q key (noted C Z Q next n))).support,
    (∀ i, False ∈ (fixed g (lucky C C' key r i)).support) →
    Runs' C C' Q key g Z (coordinator' X Q next n) ({ own := Z.start }, {}, {}, {}) r.1.1 (r.1.2.1, r.2)

end Sound
end RobustTables
