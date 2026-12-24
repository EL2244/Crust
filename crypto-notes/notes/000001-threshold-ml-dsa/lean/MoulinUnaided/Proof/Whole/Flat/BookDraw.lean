import Moulin.Proof.Majority.Roster.FlatBookDraw
import MoulinUnaided.Proof.Whole.Flat.BookReply
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (honest)
open Moulin.Engine (Task Act Move Digest Echo Common)
open MoulinUnaided.Whole.LatticeCommit (Reply ComKeys Bits Pledge number opening piece)
open MoulinUnaided.Engine.Shared (noStr)
open MoulinUnaided.Whole.CrsLayer (Book Tell Telling pledges opens look)
open MoulinUnaided.Engine.Shared.Sides (heads act retask Wider Starts Replies Audits)
open Moulin.Engine.Maj.Sides (Aim Renames renum mid)
open MoulinUnaided.Whole.KeyStore (Source)
open MoulinUnaided.Whole.Parts (rules)
open MoulinUnaided.Whole.CrsLayer.Any (source)
variable {G : Box.Setup} {l : Places} {g : Table G} {nb : ℕ} {x : Fin 128} {m : Marks G} {z : St G} {t : Bool → St G}
variable (g) in
def keysOf : Source → ComKeys (eng G) | .fixed b => (g.block none).keys b | .string s _ => (g.block (some s)).keys false
theorem cell_ring (s : Source) (w : Under G) : cell g nb (.ring s) w = .pure ((keysOf g s, keysOf g s), w) := by cases s <;> rfl
variable (l) in
abbrev origin (strict : Bool) (u : Notebook G) (y : Moulin.Engine.Task (eng G)) := source strict (fun no => (recOf no).run) Whole (Early l G) u y
variable (j : Box.Party G) (y : Moulin.Engine.Task (eng G))
def Refused (nb : ℕ) (u : Notebook G) : Prop := j ∈ G.C ∨ nb ≤ u.notes.made.length ∨ isFirstHonest j y ∧ G.coins ≤ u.leads
def listed (o : Fin 4 → Pledge) : List ℕ := LatticeCommit.own y j ((List.ofFn o).flatMap (·.2.1.list))
def started (u : Notebook G) (c : ℕ) (s : Source) (two four : ComKeys (eng G)) (o : Fin 4 → Pledge) : Notebook G := { u with
  notes := { u.notes with made := (c, listed j y o) :: u.notes.made
                          kept := .ofFn (fun e => ((c, e), (o e).1, (o e).2.2)) ++ u.notes.kept }
  rings := (c, ⟨s, two, two, four⟩) :: u.rings, drawn := (c, fun e => ((o e).1, (o e).2.1)) :: u.drawn
  leads := if (honest y.old).head? = some j ∧ y.to.isSome then u.leads + 1 else u.leads }
variable (g) in
def drawing (u : Notebook G) (c : ℕ) (s : Source) (r : Moulin.Engine.Seen (eng G) × Under G) : PMF ((Said G × Notebook G) × Under G) :=
  let two := keysOf g s; let four := keysOf g (.fixed (hands y))
  r.1.elim (.pure (((none, []), u), r.2)) fun o => (pledges True True (.fixed false) 0 (two j) (four j)).map fun p =>
    (((some o, listed j y p), started j y u c s two four p), r.2)
variable {j y} {strict : Bool} {u : Notebook G} {w : Under G}
theorem start_refused (h : Refused j y nb u) : lawWith (cell g nb) (lay l nb strict (.move (.start j y)) u) w = .pure (((none, []), u), w) :=
  congrArg (lawWith (cell g nb) · w) (if_pos h)
theorem start_none (h : origin l strict u y = none) :
    lawWith (cell g nb) (lay l nb strict (.move (.start j y)) u) w = .pure (((none, []), u), w) := by
  by_cases h' : Refused j y nb u
  · exact start_refused h'
  refine (congrArg (lawWith (cell g nb) · w) (if_neg h')).trans ?_
  simp only [h]; rfl
def heldAt (strict : Bool) (u : Notebook G) (home no : ℕ) : Option Source :=
  ((u.gates[(recOf no).run]?.join.filter (·.1 = home)).filter fun _ => strict → Whole no).map fun y => Source.string y.2.1 y.2.2
theorem origin_make (ρ) : origin l strict u ⟨.make ρ⟩ = if strict → Early l G ρ then some (.fixed false) else none := rfl
theorem held_some {home no s} (e : heldAt strict u home no = some s) :
    ∃ k, u.gates[(recOf no).run]?.join = some k ∧ (strict → Whole no) ∧ s = .string k.2.1 k.2.2 := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hk
  exact ⟨k, (Option.filter_eq_some_iff.1 h1).1, of_decide_eq_true h2, rfl⟩
theorem origin_timed {s} (e : origin l strict u y = some s) : y.at (match s with | .string _ n => n | _ => 0) = timed u.gates y := by
  rcases y with ⟨_ | _ | _⟩
  · rfl
  all_goals
    obtain ⟨k, hk, -, rfl⟩ := held_some e
    simp only [timed, hk, Option.elim]
theorem start_taken (h' : ¬ Refused j y nb u) {s} (e : origin l strict u y = some s) :
    lawWith (cell g nb) (lay l nb strict (.move (.start j y)) u) w =
      (cell g nb (.start j (timed u.gates y) s) w).bind (drawing g j y u w.1.runs.length s) := by
  refine (congrArg (lawWith (cell g nb) · w) (if_neg h')).trans ?_
  rw [← origin_timed e]
  simp only [e, law_bind, law_look, PMF.pure_bind, law_call]
  refine congrArg₂ PMF.bind (by cases s <;> rfl) (funext fun ⟨o, w₁⟩ => ?_)
  rcases o with _ | o
  · rfl
  simp only [law_bind, PMF.pure_bind, law_call, cell_ring, law_sample, law_pure, shown, List.length_map, drawing, Option.elim]
  refine (PMF.bind_map _ _ _).trans ?_
  rcases y with ⟨_ | _ | _⟩ <;>
    exact congrArg₂ PMF.bind (by simp only [pledges, hands]) (funext fun _ => by simp only [listed, started, hands, Function.comp])
theorem origin_holds (h : Rel l x z (m, t)) {s} (e : origin l true z.1 y = some s) : Admits l m y := by
  have len : z.1.gates.length = m.gates.length := h.gates
  have held {home no : ℕ} {s} (e : heldAt true z.1 home no = some s) : Whole no ∧ (recOf no).run < m.gates.length := by
    obtain ⟨k, h1, h2, -⟩ := held_some e
    refine ⟨h2 rfl, len ▸ not_le.1 fun q => ?_⟩
    simp [List.getElem?_eq_none q] at h1
  rcases y with ⟨_ | _ | _⟩
  · rw [origin_make] at e
    split_ifs at e with h1
    exact ⟨trivial, fun ρ q => by cases q; exact h1 rfl⟩
  · exact ⟨held e, nofun⟩
  · exact ⟨held e, nofun⟩
theorem origin_side (h : Rel l x z (m, t)) (hy : Admits l m y) :
    (origin l false (t (aim m x y).1).1 (aim m x y).2).map (fun s => (keysOf g s, g.str s)) =
      (origin l true z.1 y).map fun s => (keysOf g s, g.str s) := by
  have len : z.1.gates.length = m.gates.length := h.gates
  have held {home no : ℕ} (hn : Whole no ∧ (recOf no).run < m.gates.length) :
      (heldAt false (t (m.gs.side (recOf no).run)).1 home (m.number no)).map (fun s => (keysOf g s, g.str s)) =
        (heldAt true z.1 home no).map fun s => (keysOf g s, g.str s) := by
    have e := congrArg (·[m.gs.rank (recOf no).run]?) (h.book (m.gs.side (recOf no).run)).gates
    have p := Gates.getElem?_pick (gs := m.gs) len (fun y => y.1.map fun y => (y.1, y.2.1)) (Gates.pick_side hn.2)
    dsimp only at e
    rw [p, List.getElem?_map] at e
    rw [heldAt, heldAt, recOf_number, show (m.gs.record (recOf no)).run = m.gs.rank (recOf no).run from rfl]
    generalize (t (m.gs.side (recOf no).run)).1.gates[m.gs.rank (recOf no).run]? = a at e
    generalize z.1.gates[(recOf no).run]? = b at e
    rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp at e
    · rfl
    · rfl
    · by_cases q : b.1 = home <;> simp [Option.filter_some, hn.1, e.1, e.2, q, keysOf, Table.str]
  rcases y with ⟨ρ | _ | _⟩
  · simp only [aim, origin_make]
    rw [if_pos (c := false = true → _) nofun, if_pos fun _ => hy.2 ρ rfl]
  · exact held hy.1
  · exact held hy.1
end MoulinUnaided.Whole.Marking.Spot
