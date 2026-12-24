import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Majority.Roster.FlatBookBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Whole.Flat.KeySplit
import MoulinUnaided.Proof.Whole.Flat.PlanAfter
open Moulin.Engine MoulinUnaided.Box MoulinUnaided.Whole.CheckKeys
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Kinds
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open MoulinUnaided.Whole.LatticeCommit (Reply)
export MoulinUnaided.Whole.Lines.Key (Lane lane)
variable {G : Box.Setup} {α : Type}

abbrev Lanes := Lane × (Lane → Prop)
def aim (m : Marks G) (x : Lanes) (t : Moulin.Engine.Task (eng G)) : Bool × Moulin.Engine.Task (eng G) := match t.kind with
  | .make ρ => (lane G ρ = x.1, t)
  | .batch P home no K => (m.sides.getD (recOf no).run false, ⟨.batch P home (m.number no) K⟩)
  | .hand P home no ρ => (m.sides.getD (recOf no).run false, ⟨.hand P home (m.number no) ρ⟩)
def route (l : Places) (idle : Box.Party G × Moulin.Engine.Task (eng G)) (x : Lanes) : (y : Ask G) → Marks G → Both G (Reply y × Marks G)
  | .move (.start j t), m => let a := aim m x t
    if Admits l m t ∧ (isFirstHonest j t → m.runs.countP (fun y => isFirstHonest y.2.1 y.2.2) < G.coins) then do
      let o ← send a.1 (.move (.start j a.2))
      if o.1.isSome then (fun _ => (o, { m with runs := m.runs ++ [(a.1, j, t)] })) <$> send (!a.1) (.move (.start idle.1 idle.2))
      else pure (o, m)
    else pure ((none, []), m)
  | .move (.reply c r held off), m => (·, m) <$> send (m.runs[c]?.elim false (·.1)) (.move (.reply c r held off))
  | .move (.audit c), m => (·, m) <$> send (m.runs[c]?.elim false (·.1)) (.move (.audit c))
  | .move (.pass c v), m => m.runs[c]?.elim (pure ((none, []), m)) fun y => if m.Full y.2.2 then pure ((none, []), m) else
      (fun o => (o, if o.1.isSome then m.pass y.1 y.2.2 else m)) <$> send y.1 (.move (.pass c v))
  | .move .look, m => do
    let a ← send true (.move .look); let b ← send false (.move .look)
    pure ((m.runs.zipIdx.filterMap fun y => (if y.1.1 then a.1 else b.1)[y.2]?.map fun z => (z.1, (y.1.2.2, z.2.1.2), z.2.2), []), m)
  | .move (.base (.inl (.up ⟨.look, _⟩))), m => do
    let a ← view true; let b ← view false; let v (s : Bool) := if s then a else b
    pure ((some (((fun r => (v (m.sides.getD r false)).1 (rank m.sides r), m.waves.zipIdx.filterMap fun y =>
      (v y.1.1).2.1[rank (m.waves.map (·.1)) y.2]?.map fun z => (z.1, y.1.2, z.2.2), m.tags), none), []), []), m)
  | .move (.base (.inl (.up ⟨.net r j y, h⟩))), m => let s := m.sides.getD r false
    let tries := match y with | .request ts _ => some (if ∃ g ∈ m.gates[r]?, lead g.task.old = some j then #ts else 0) | _ => none
    if ∃ n ∈ tries, G.N < m.met + n then pure ((some ((none, none), []), []), m) else
      (fun o => (o.1, if o.1.1.any (·.1.1.isSome) then tries.elim o.2 fun n =>
        { o.2 with waves := o.2.waves ++ [(s, r)], met := o.2.met + n } else o.2)) <$> after m s r false (up (.net (rank m.sides r) j y) h)
  | .move (.base (.inl (.up ⟨.relay r j L, h⟩))), m => after m (m.sides.getD r false) r true (up (.relay (rank m.sides r) j L) h)
  | .move (.base (.inl (.up ⟨.turn c y, h⟩))), m => let w := m.waves.getD c (false, 0)
    after m w.1 w.2 false (up (.turn (rank (m.waves.map (·.1)) c) y) h)
  | y, m => (·, m) <$> send true y
def Admitted (l : Places) (x : Lanes) (m : Marks G) (t : Moulin.Engine.Task (eng G)) : Prop := m.Holds t ∧ ∀ ρ, t.kind = .make ρ → Early l G ρ ∧ x.2 (lane G ρ)
def Idle (_ : Lanes) (i : Box.Party G × Moulin.Engine.Task (eng G)) : Prop :=
  i.2.Ok ∧ ∃ ρ, i.2.kind = .make ρ ∧ True ∧ i.1 ∈ G.on ρ \ G.C ∧ lead (G.on ρ) ≠ some i.1
variable (gs : Gates G)

def lineOf (z : State G) (of : ℕ) : Lane :=
  (z.runs.filterMap fun | .keygen _ ρ _ => some ρ | _ => none)[of]?.elim none (lane G)
variable (x : Lanes)
structure Marked (z : State G) : Prop where
  runs : List.Forall₂ (Ran gs) gs z.runs
  keys : ∀ g ∈ gs, ∀ g' ∈ gs, g.key = g'.key ↔ g.side = g'.side ∧ g.own = g'.own
  below : ∀ g ∈ gs, g.key < gs.countP (·.makes) ∧ g.own < gs.countP fun g' => g'.side = g.side && g'.makes
  line : ∀ g ∈ gs, g.side = decide (lineOf z g.key = x.1)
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
abbrev Seven.Each (p : ∀ {G : Box.Setup}, ((z : Ora) → z.Ans) → Gates G → Lanes → State G → (Bool → State G) → Prop) : Prop :=
  ∀ (G : Box.Setup) O gs x (z : State G) t, Seven gs x z t → p O gs x z t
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
def UpEnter : Prop := ∀ (G : Box.Setup) O (m : Marks G) x (z : State G) t rid (e : Entered G), Seven m.gates x z t →
  (m.Full e.t → fixed O (Join.enter rid e z) = .pure (none, z)) ∧
  (m.Holds e.t → ¬ m.Full e.t → (e.t.old \ G.C).Nonempty → let a := aim m x e.t
    Couples (fixed O (Join.enter rid e z)) (fixed O (Join.enter rid { e with t := a.2 } (t a.1))) fun o o' => o.1 = o'.1 ∧
      (o.1 = none → o.2 = z ∧ o'.2 = t a.1) ∧ (o.1 ≠ none → Seven (m.pass a.1 e.t).gates x o.2 (update t a.1 o'.2) ∧
        o.2.runs.length = z.runs.length + 1 ∧ o.2.requests = z.requests ∧ o.2.tags = z.tags ∧ o.2.stored = z.stored ∧ o.2.met = z.met))
def Ends (last : α → State G → X Bool) : Prop := ∀ O a (z : State G), ∃ of, ∀ gs x t, Seven gs x z t →
  (fixed O (last a z) true = 0 ∨ ∃ g ∈ gs, g.key = of) ∧ (lineOf z of = x.1 → fixed O (last a z) true ≤ fixed O (last a (t true)) true)
def Sum : Prop := ∀ G : Box.Setup, Ends (brokenAt (G := G)) ∧ Ends (unfitAt (G := G))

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
abbrev Later.Each (p : ∀ {G : Box.Setup}, ((z : Ora) → z.Ans) → Lanes → Marks G → Post G → (Bool → Post G) → Prop) : Prop :=
  ∀ (G : Box.Setup) O x m (z : Post G) t, Later x m z t → p O x m z t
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
def Looks : Prop := (∀ (G : Box.Setup) O (z : Post G), later O .look trivial z = .pure ((((seven z).look, none), []), z)) ∧
  Later.Each fun _ _ m z t => (seven z).look = (fun r => (seven (t (m.gs.side r))).look.1 (m.gs.rank r),
    m.waves.zipIdx.filterMap fun y => (seven (t y.1.1)).look.2.1[rank (m.waves.map (·.1)) y.2]?.map fun a => (a.1, y.1.2, a.2.2), m.tags)
def Enters : Prop := Later.Each fun {G} O x m z t => ∀ v (e : Entered G),
  (m.Full e.t → fixed O ((post G).enter v e z) = .pure (none, z)) ∧
  (m.Holds e.t → ¬ m.Full e.t → (e.t.old \ G.C).Nonempty → let a := aim m x e.t
    Couples (fixed O ((post G).enter v e z)) (fixed O ((post G).enter v { e with t := a.2 } (t a.1))) fun o o' => o.1 = o'.1 ∧
      Later x (if o.1.isSome then m.pass a.1 e.t else m) o.2 (update t a.1 o'.2))

end MoulinUnaided.Whole.Marking.Spot.Kinds
