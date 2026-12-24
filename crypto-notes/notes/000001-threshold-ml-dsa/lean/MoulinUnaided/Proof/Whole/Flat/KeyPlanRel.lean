import MoulinUnaided.Proof.Whole.Flat.KeyPlanAfter
import MoulinUnaided.Proof.Whole.Flat.Plan
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Kinds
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
variable {G : Box.Setup}

variable (l : Places) (x : Lanes) (g : Table G) (nb : ℕ)
variable (idle : Box.Party G × Moulin.Engine.Task (eng G))
def both (y : Ask G) (w : Marks G × (Bool → St G)) : PMF (Reply y × Marks G × (Bool → St G)) :=
  (lawWith (sides l g nb) (route l idle x y w.1) w.2).map fun r => (r.1.1, r.1.2, r.2)
def aims (m : Marks G) (u : Made) (v : Bool → Made) : Aim (eng G) := fun y =>
  if Admitted l x m y.back ∧ y = timed u y.back then some ((aim m x y.back).1, timed (v (aim m x y.back).1) (aim m x y.back).2) else none
structure Booked (gs : Gates G) (f : Moulin.Engine.Task (eng G) → Option (Moulin.Engine.Task (eng G))) (s : Bool) (z : St G) (u' : CrsLayer.Book (eng G) (ComKeys (eng G))) : Prop where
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
  early : ∀ y ∈ w.1.gates, ∀ ρ, y.task.kind = .make ρ → Early l G ρ ∧ x.2 (lane G ρ)
  book : ∀ s, Booked w.1.gates ((aimsAt l x z w).on s) s z (w.2 s).1
def Stays (y : Ask G) : Prop := ∀ z w, Rel l x z w →
  Couples (step l g nb true y z) (both l x g nb idle y w) fun o o' => o.1 = o'.1 ∧ Rel l x o.2 o'.2
abbrev Stays.Each (p : ∀ {G : Box.Setup}, (Ask G → Prop) → Prop) : Prop :=
  ∀ (G : Box.Setup) l x g nb (idle : Box.Party G × Moulin.Engine.Task (eng G)), Idle x idle → p (Stays l x g nb idle)
def SimStart : Prop := ∀ (G : Box.Setup) l x g nb (idle : Box.Party G × Moulin.Engine.Task (eng G)), Idle x idle → ∀ j t, (∀ ρ, t.kind = .make ρ → x.2 (lane G ρ)) →
  ∀ z w, Rel l x z w → Couples (step l g nb true (.move (.start j t)) z) (both l x g nb idle (.move (.start j t)) w) fun o o' =>
    o.1 = o'.1 ∧ (o.2 = z ∧ o'.2 = w ∨ Rel l x o.2 o'.2 ∧ o'.2.1.runs.map (·.2.2) = w.1.runs.map (·.2.2) ++ [t])
def SimReply : Prop := Stays.Each fun K => ∀ c r held off, K (.move (.reply c r held off))
def SimGate : Prop := Stays.Each fun K => ∀ c v, K (.move (.pass c v))
def SimAudit : Prop := Stays.Each fun K => (∀ c, K (.move (.audit c))) ∧ K (.move .look)
def SimBase : Prop := Stays.Each fun K => (∀ y, K (.move (.base y))) ∧ (∀ e d, K (.move (.coin e d))) ∧ ∀ p, K (.oracle p)
def Aims : Prop := ∀ (G : Box.Setup) l x (m : Marks G) u v, Renames (aims l x m u v) ∧
  (u.length = m.gates.length → (∀ s, (v s).length = m.gs.count s) → ∀ s t a b y, (aims l x m u v y).isSome →
    aims l x (m.pass s t) (u ++ [a]) (update v s (v s ++ [b])) y = aims l x m u v y ∧ aim (m.pass s t) x y.back = aim m x y.back) ∧
  ∀ nb y n, (rules G nb).lay (renum y n) = (rules G nb).lay y
end MoulinUnaided.Whole.Marking.Spot.Kinds
