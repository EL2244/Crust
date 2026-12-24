import Moulin.Proof.Majority.Roster.FlatPlanBase
import Moulin.Proof.Majority.Roster.FlatUpBase
import MoulinUnaided.Whole.Lines
open MoulinUnaided.Box MoulinUnaided.Whole.CheckKeys
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
export MoulinUnaided.Whole.Lines (flat line Ask lines aim Admits Both send up view after route ask apart Idle Costs Early)
export MoulinUnaided.Whole.Committees.OneWorld (spot)
variable {G : Setup} {α : Type} (gs : Gates G)

def lineOf (z : State G) (of : ℕ) : Fin 128 :=
  (z.runs.filterMap fun | .keygen _ ρ _ => some ρ | _ => none)[of]?.elim 0 (spot G)
variable (x : Fin 128)
structure Marked (z : State G) : Prop where
  runs : List.Forall₂ (Ran gs) gs z.runs
  keys : ∀ g ∈ gs, ∀ g' ∈ gs, g.key = g'.key ↔ g.side = g'.side ∧ g.own = g'.own
  below : ∀ g ∈ gs, g.key < gs.countP (·.makes) ∧ g.own < gs.countP fun g' => g'.side = g.side && g'.makes
  line : ∀ g ∈ gs, g.side = decide (lineOf z g.key = x)
  shaped : ∀ r, ∀ g ∈ gs[r]?, ∀ j, Shaped gs r g.makes (z.place r j)
  member : ∀ r, gs.length ≤ r → z.place r = fun _ => ⟨[], .idle⟩
  held : ∀ r, gs.length ≤ r → z.held r = 0
  waves : ∀ a ∈ z.requests, ∃ g ∈ gs[a.run]?, ¬ g.makes
  tags : ∀ y ∈ z.tags, y.2.1 < gs.length
  recs : ∀ y ∈ z.stored, gs.Wrote y.2
  reports : ∀ y ∈ z.reports, gs.Wrote y.2
  fair : ∀ r ∈ z.fair, r < gs.length
  made : z.made = gs.countP (·.makes)
  batches : z.batches = gs.countP (·.task.kind matches .batch ..)
  hands : z.reshares = gs.countP (·.task.kind matches .hand ..)
structure Holding (s : Bool) (z z' : State G) : Prop where
  runs : z'.runs = z.runs.zipIdx.filterMap fun y => (gs.pick s y.2).map fun _ => gs.run y.2 y.1
  member : ∀ r r', gs.pick s r = some r' → z'.place r' = fun j => gs.member (z.place r j)
  member' : ∀ r', gs.count s ≤ r' → z'.place r' = fun _ => ⟨[], .idle⟩
  held : ∀ r r', gs.pick s r = some r' → z'.held r' = z.held r
  held' : ∀ r', gs.count s ≤ r' → z'.held r' = 0
  waves : z'.requests = z.requests.filterMap fun a => (gs.pick s a.run).map fun r => { a with run := r }
  tags : z'.tags = z.tags.filterMap fun y => (gs.pick s y.2.1).map fun r => (y.1, r, y.2.2)
  recs : z'.stored = z.stored.filterMap fun y => (gs.pick s y.2.run).map fun _ => (y.1, gs.record y.2)
  reports : z'.reports = z.reports.filterMap fun y => (gs.pick s y.2.run).map fun _ => (y.1, gs.record y.2)
  fair : z'.fair = z.fair.filterMap (gs.pick s)
  made : z'.made = gs.countP fun g => g.side = s && g.makes
  caps : z'.batches ≤ z.batches ∧ z'.reshares ≤ z.reshares ∧ z'.met ≤ z.met
def Seven (z : State G) (t : Bool → State G) : Prop := Marked gs x z ∧ ∀ s, Holding gs s z (t s)
abbrev Seven.Each (p : ∀ {G : Setup}, ((z : Ora) → z.Ans) → Gates G → Fin 128 → State G → (Bool → State G) → Prop) : Prop :=
  ∀ (G : Setup) O gs x (z : State G) t, Seven gs x z t → p O gs x z t
def UpNet : Prop := Seven.Each fun {G} O gs x z t => ∀ r j y, let s := gs.side r
  ((∃ n ∈ gs.tries r j y, G.N < z.met + n) → fixed O (Box.answer (.net r j y) z) = .pure (none, z)) ∧
  ((¬ ∃ n ∈ gs.tries r j y, G.N < z.met + n) → ∃ o z₁ z₂, fixed O (Box.answer (.net r j y) z) = .pure (o, z₁) ∧
    fixed O (Box.answer (.net (gs.rank r) j y) (t s)) = .pure (o, z₂) ∧ Seven gs x z₁ (update t s z₂) ∧
    Grew gs r false (∃ σ, o = some (.opening σ)) z z₁ ∧ Waved r (if o.isSome then gs.tries r j y else none) z z₁)
def UpRelay : Prop := Seven.Each fun O gs x z t => ∀ r j L, let s := gs.side r
  ∃ o z₁ z₂, fixed O (Box.answer (.relay r j L) z) = .pure (o, z₁) ∧ fixed O (Box.answer (.relay (gs.rank r) j L) (t s)) = .pure (o, z₂) ∧
    Seven gs x z₁ (update t s z₂) ∧ Grew gs r true False z z₁ ∧ Waved r none z z₁
def UpTurn : Prop := Seven.Each fun O gs x z t => ∀ c y, let l := z.requests.map fun a => (gs.side a.run, a.run); let w := l.getD c (false, 0)
  ∃ o z₁ z₂, fixed O (Box.answer (.turn c y) z) = .pure (o, z₁) ∧
    fixed O (Box.answer (.turn (rank (l.map (·.1)) c) y) (t w.1)) = .pure (o, z₂) ∧
    Seven gs x z₁ (update t w.1 z₂) ∧ Grew gs w.2 false False z z₁ ∧ Waved w.2 none z z₁
def UpEnter : Prop := ∀ (G : Setup) O (m : Marks G) x (z : State G) t rid (e : Entered G), Seven m.gates x z t →
  (m.Full e.t → fixed O (Join.enter rid e z) = .pure (none, z)) ∧
  (m.Holds e.t → ¬ m.Full e.t → (e.t.old \ G.C).Nonempty → let a := aim m x e.t
    Couples (fixed O (Join.enter rid e z)) (fixed O (Join.enter rid { e with t := a.2 } (t a.1))) fun o o' => o.1 = o'.1 ∧
      (o.1 = none → o.2 = z ∧ o'.2 = t a.1) ∧ (o.1 ≠ none → Seven (m.pass a.1 e.t).gates x o.2 (update t a.1 o'.2) ∧
        o.2.runs.length = z.runs.length + 1 ∧ o.2.requests = z.requests ∧ o.2.tags = z.tags ∧ o.2.stored = z.stored ∧ o.2.met = z.met))
def Ends (last : α → State G → X Bool) (name : (ℕ → ℕ) → α → α) : Prop := ∀ O a (z : State G), ∃ of, ∀ gs x t, Seven gs x z t →
  (of < gs.countP (·.makes) → lineOf z of = x) → fixed O (last a z) true ≤ fixed O (last (name (rank (z.stored.map fun y => gs.side y.2.run)) a) (t true)) true
def Sum : Prop := ∀ G : Setup, Ends (verdict (G := G) Unmet) onClaim ∧ Ends (verdict (G := G) Unsigned) onClaim ∧
  Ends (leaked (G := G)) onLeak

structure Padded (z : Post G) (t : Bool → Post G) : Prop where
  rings : z.1.length = gs.length
  log : ∀ y ∈ z.2.1, y.2.1 < gs.length
  notes : ∀ r, gs.length ≤ r → z.2.2.1.2 r = 0
  pads : ∀ P r L, gs.length ≤ r → z.2.2.2.pads (P, r, L) = none
  rings₁ : ∀ s, (t s).1 = z.1.zipIdx.filterMap fun y => (gs.pick s y.2).map fun _ => y.1
  log₁ : ∀ s, (t s).2.1 = z.2.1.filterMap fun y => (gs.pick s y.2.1).map fun r => (y.1, r, y.2.2)
  notes₁ : ∀ s r r', gs.pick s r = some r' → (t s).2.2.1.2 r' = z.2.2.1.2 r
  notes₂ : ∀ s r', gs.count s ≤ r' → (t s).2.2.1.2 r' = 0
  pads₁ : ∀ s P r r' L, gs.pick s r = some r' → (t s).2.2.2.pads (P, r', L) = z.2.2.2.pads (P, r, L)
  pads₂ : ∀ s P r' L, gs.count s ≤ r' → (t s).2.2.2.pads (P, r', L) = none
def Later (m : Marks G) (z : Post G) (t : Bool → Post G) : Prop :=
  Seven m.gates x (seven z) (fun s => seven (t s)) ∧ m.Sees (seven z) ∧ Padded m.gates z t
abbrev Later.Each (p : ∀ {G : Setup}, ((z : Ora) → z.Ans) → Fin 128 → Marks G → Post G → (Bool → Post G) → Prop) : Prop :=
  ∀ (G : Setup) O x m (z : Post G) t, Later x m z t → p O x m z t
def Nets : Prop := Later.Each fun {G} O x m z t => ∀ r j y, let s := m.gs.side r; let n := m.gs.tries r j y
  ((∃ k ∈ n, G.N < m.met + k) → later O (.net r j y) trivial z = .pure (((none, none), []), z)) ∧
  ((¬ ∃ k ∈ n, G.N < m.met + k) → Couples (later O (.net r j y) trivial z) (later O (.net (m.gs.rank r) j y) trivial (t s)) fun o o' =>
    let m₁ := m.logged s r false (seven o'.2).tags
    o.1 = o'.1 ∧ Later x (if o.1.1.1.isSome then n.elim m₁ fun k => { m₁ with waves := m₁.waves ++ [(s, r)], met := m₁.met + k } else m₁)
      o.2 (update t s o'.2))
def Relays : Prop := Later.Each fun O x m z t => ∀ r j L, let s := m.gs.side r
  Couples (later O (.relay r j L) trivial z) (later O (.relay (m.gs.rank r) j L) trivial (t s)) fun o o' =>
    o.1 = o'.1 ∧ Later x (m.logged s r true (seven o'.2).tags) o.2 (update t s o'.2)
def Turns : Prop := Later.Each fun O x m z t => ∀ c y, let w := m.waves.getD c (false, 0)
  Couples (later O (.turn c y) trivial z) (later O (.turn (rank (m.waves.map (·.1)) c) y) trivial (t w.1)) fun o o' =>
    o.1 = o'.1 ∧ Later x (m.logged w.1 w.2 false (seven o'.2).tags) o.2 (update t w.1 o'.2)
def Looks : Prop := (∀ (G : Setup) O (z : Post G), later O .look trivial z = .pure ((((seven z).look, none), []), z)) ∧
  Later.Each fun _ _ m z t => (seven z).look = (fun r => (seven (t (m.gs.side r))).look.1 (m.gs.rank r),
    m.waves.zipIdx.filterMap fun y => (seven (t y.1.1)).look.2.1[rank (m.waves.map (·.1)) y.2]?.map fun a => (a.1, y.1.2, a.2.2), m.tags)
def Enters : Prop := Later.Each fun {G} O x m z t => ∀ v (e : Entered G),
  (m.Full e.t → fixed O ((post G).enter v e z) = .pure (none, z)) ∧
  (m.Holds e.t → ¬ m.Full e.t → (e.t.old \ G.C).Nonempty → let a := aim m x e.t
    Couples (fixed O ((post G).enter v e z)) (fixed O ((post G).enter v { e with t := a.2 } (t a.1))) fun o o' => o.1 = o'.1 ∧
      Later x (if o.1.isSome then m.pass a.1 e.t else m) o.2 (update t a.1 o'.2))

end MoulinUnaided.Whole.Marking.Spot
