import MoulinUnaided.Proof.Whole.Flat.PlanAfter
import MoulinUnaided.Proof.Whole.Flat.PlanWorld
open _root_.Common Common.Hop Moulin.Engine MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (honest)
open Moulin.Engine (Task Act Move Digest Echo Point)
open MoulinUnaided.Whole.LatticeCommit (Reply ComKeys)
open MoulinUnaided.Engine.Shared (noStr)
open MoulinUnaided.Whole.CrsLayer (Book Tell Cell2 pledges)
open MoulinUnaided.Engine.Shared.Sides (heads act)
open Moulin.Engine.Maj.Sides (Aim Renames renum mid)
open Moulin.Proof.Box (X Ora)
open MoulinUnaided.Whole.Parts (rules)
open scoped ENNReal
variable {G : Box.Setup} {α : Type}

abbrev Table (G : Box.Setup) := (z : Ora ⊕ Point (eng G) ⊕ Option Piece) → Common.Two Ora.Ans (Cell2 (eng G)) z
abbrev Under (G : Box.Setup) := World (eng G) × CheckKeys.Post G
abbrev St (G : Box.Setup) := Book (eng G) (ComKeys (eng G)) × Under G
def St.init : St G := (.empty, ⟨[], [], [], []⟩, [], CheckLayer.start ⟨(.init, []), fun _ => none, 0⟩)
abbrev bare (G : Box.Setup) := ProtocolLayer.bound (G := G) true fun (_ : Unit) _ => pure false
variable (l : Places) (x : Fin 128) (g : Table G) (nb : ℕ)
def Table.ora (z : Ora) : z.Ans := g (.inl z)
def Table.block (s : Option Piece) : CrsLayer.Block := g (.inr (.inr s))
def Table.str (s : KeyStore.Source) : Crs (eng G) :=
  (g.block none).str (match s with | .fixed _ => g.block none | .string s _ => g.block (some s))
def cell : (y : Tell (ProtocolLayer.face G) (ComKeys (eng G)) Unit) → Under G → PMF (y.Reply × Under G)
  | .move y, w => (mid (bare G) g.ora (act (rules G nb) noStr y w.1) w.2).map fun r => (r.1.1, r.1.2, r.2)
  | .start j t s, w => (mid (bare G) g.ora (act (rules G nb) (g.str s) (.start j t) w.1) w.2).map fun r => (r.1.1, r.1.2, r.2)
  | .ask p, w => .pure (g (.inr (.inl p)), w)
  | .fix e d v, w => .pure ((), w.1.fix e d v, w.2)
  | .last .., w => .pure ((), w)
  | .block s, w => .pure (g.block s, w)
  | .ring (.fixed b), w => .pure (((g.block none).keys b, (g.block none).keys b), w)
  | .ring (.string s _), w => .pure (((g.block (some s)).keys false, (g.block (some s)).keys false), w)
  | .lead m, w => .pure (m.y, w)
def step (strict : Bool) (y : Ask G) (z : St G) : PMF (Reply y × St G) :=
  (lawWith (cell g nb) (CrsLayer.Any.layer (X := Unit) strict DigestLayer.sidOf (fun no => (recOf no).run) Whole (Early l G) nb
    pledges y z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
def sides (q : Bool × Ask G) (t : Bool → St G) : PMF (Reply q.2 × (Bool → St G)) :=
  (step l g nb false q.2 (t q.1)).map fun r => (r.1, update t q.1 r.2)
variable (idle : Box.Party G × Moulin.Engine.Task (eng G))
def both (y : Ask G) (w : Marks G × (Bool → St G)) : PMF (Reply y × Marks G × (Bool → St G)) :=
  (lawWith (sides l g nb) (route l idle x y w.1) w.2).map fun r => (r.1.1, r.1.2, r.2)
def win (last : α → State G → X Bool) (a : α) (z : St G) : ℝ≥0∞ := fixed g.ora (last a (seven z.2.2)) true
abbrev Made := List (Option (ℕ × Piece × ℕ))
def timed (u : Made) (t : Moulin.Engine.Task (eng G)) : Moulin.Engine.Task (eng G) := t.at (match t.kind with
  | .make _ => 0 | .batch _ _ no _ | .hand _ _ no _ => u[(recOf no).run]?.join.elim 0 (·.2.2))
def aims (m : Marks G) (u : Made) (v : Bool → Made) : Aim (eng G) := fun y =>
  if Admits l m y.back ∧ y = timed u y.back then some ((aim m x y.back).1, timed (v (aim m x y.back).1) (aim m x y.back).2) else none
structure Booked (gs : Gates G) (f : Moulin.Engine.Task (eng G) → Option (Moulin.Engine.Task (eng G))) (s : Bool) (z : St G) (u' : Book (eng G) (ComKeys (eng G))) : Prop where
  count : u'.notes.made.length = z.1.notes.made.length
  leads : u'.leads ≤ z.1.leads
  sent : u'.notes.sent = z.1.notes.sent.filterMap fun y => (f y.1.2.2.1).map fun t => ((y.1.1, y.1.2.1, (t, y.1.2.2.2)), y.2)
  gates : u'.gates.map (·.map fun y => (y.1, y.2.1)) =
    z.1.gates.zipIdx.filterMap fun y => (gs.pick s y.2).map fun _ => y.1.map fun y => (y.1, y.2.1)
  runs : ∀ c, (∀ a ∈ z.2.1.runs[c]?, (f a.dg.1).isSome) → u'.notes.made.lookup c = z.1.notes.made.lookup c ∧
    (∀ e, u'.notes.kept.lookup (c, e) = z.1.notes.kept.lookup (c, e)) ∧ u'.totals.lookup c = z.1.totals.lookup c ∧
    (u'.rings.lookup c).map (fun k => (k.two, k.name, k.four)) = (z.1.rings.lookup c).map fun k => (k.two, k.name, k.four)
abbrev aimsAt (z : St G) (w : Marks G × (Bool → St G)) : Aim (eng G) := aims l x w.1 z.1.gates fun s => (w.2 s).1.gates
structure Rel (z : St G) (w : Marks G × (Bool → St G)) : Prop where
  later : Later x w.1 z.2.2 fun s => (w.2 s).2.2
  world : Engine.Shared.Sides.Rel (aimsAt l x z w) z.2.1 fun s => (w.2 s).2.1
  runs : w.1.runs = (heads z.2.1).map fun y => ((aim w.1 x y.2.back).1, y.1, y.2.back)
  leads : z.1.leads = w.1.runs.countP fun y => isFirstHonest y.2.1 y.2.2
  sent : ∀ y ∈ z.1.notes.sent, (aimsAt l x z w y.1.2.2.1).isSome
  gates : z.1.gates.length = w.1.gates.length
  early : ∀ y ∈ w.1.gates, ∀ ρ, y.task.kind = .make ρ → Early l G ρ
  book : ∀ s, Booked w.1.gates ((aimsAt l x z w).on s) s z (w.2 s).1
def Stays (y : Ask G) : Prop := ∀ z w, Rel l x z w →
  Couples (step l g nb true y z) (both l x g nb idle y w) fun o o' => o.1 = o'.1 ∧ Rel l x o.2 o'.2
abbrev Stays.Each (p : ∀ {G : Box.Setup}, (Ask G → Prop) → Prop) : Prop :=
  ∀ (G : Box.Setup) l x g nb (idle : Box.Party G × Moulin.Engine.Task (eng G)), Idle x idle → p (Stays l x g nb idle)
def SimStart : Prop := Stays.Each fun K => ∀ j t, K (.move (.start j t))
def SimReply : Prop := Stays.Each fun K => ∀ c r held off, K (.move (.reply c r held off))
def SimGate : Prop := Stays.Each fun K => ∀ c v, K (.move (.pass c v))
def SimAudit : Prop := Stays.Each fun K => (∀ c, K (.move (.audit c))) ∧ K (.move .look)
def SimBase : Prop := Stays.Each fun K => (∀ y, K (.move (.base y))) ∧ (∀ e d, K (.move (.coin e d))) ∧ ∀ p, K (.oracle p)
def Aims : Prop := ∀ (G : Box.Setup) l x (m : Marks G) u v, Maj.Sides.Renames (aims l x m u v) ∧
  (u.length = m.gates.length → (∀ s, (v s).length = m.gs.count s) → ∀ s t a b y, (aims l x m u v y).isSome →
    aims l x (m.pass s t) (u ++ [a]) (update v s (v s ++ [b])) y = aims l x m u v y ∧ aim (m.pass s t) x y.back = aim m x y.back) ∧
  ∀ nb y n, (rules G nb).lay (renum y n) = (rules G nb).lay y
def Two : Prop := ∀ (G : Box.Setup) (α : Type) l g nb (last : α → State G → X Bool) name B,
  fixed g ((flat l nb last true).play B) true = Hop.val (step l g nb true) (win g last) (B ()) .init ∧
  (G.Ok → ∀ x idle, Idle x idle → Hop.val (both l x g nb idle) (fun a w => win g last (name (rank w.1.recs) a) (w.2 true)) (B ())
    (⟨[], [], [], [], [], 0⟩, fun _ => .init) ≤ fixed g ((line nb last x).play ((apart l nb last idle x name).run B)) true)
end MoulinUnaided.Whole.Marking.Spot
