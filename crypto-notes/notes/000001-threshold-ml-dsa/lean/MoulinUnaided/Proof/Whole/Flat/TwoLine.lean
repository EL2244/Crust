import Moulin.Proof.Majority.Roster.FlatTwoLine
import MoulinUnaided.Proof.Whole.Committees.StayWorldShare
import MoulinUnaided.Proof.Whole.Flat.BookBase
import MoulinUnaided.Proof.Whole.Flat.TwoHost
open MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.CrsLayer.Any MoulinUnaided.Whole.KeyStore
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (honest)
open Moulin.Engine (Task Act Move Digest Echo Point)
open MoulinUnaided.Whole.LatticeCommit (Reply ComKeys)
open MoulinUnaided.Whole.CrsLayer (Book Tell Cell2 pledges)
open MoulinUnaided.Whole.Parts (rules)
open MoulinUnaided.Whole.KeyStore (Covered)
open MoulinUnaided.Whole.Lines (but)
variable {G : Setup} {x : Fin 128}

theorem covered_new (ok : G.Ok) (ρ : ℕ) : KeyStore.Covered (G := eng G) (but x) true ρ := (Committees.OneWorld.covers G ok).2 x ρ
theorem covered_old (ok : G.Ok) {ρ : ℕ} {j : Party G} (hj : j ∈ G.on ρ \ G.C) (e : spot G ρ = x) : KeyStore.Covered (G := eng G) (but x) false ρ := by
  obtain ⟨y, hy, c⟩ := (Committees.OneWorld.covers G ok).1 0 ρ ⟨j, hj⟩
  cases hy
  exact e ▸ c
def Fine (x : Fin 128) (y : Ask G) : Prop := ∀ j ρ, y = .move (.start j ⟨.make ρ⟩) → spot G ρ = x
variable (l : Places) (g : Table G) (nb : ℕ)
abbrev layAt (x : Fin 128) (y : Ask G) (u : CrsLayer.Book (eng G) (ComKeys (eng G))) :=
  CrsLayer.layer (F := ProtocolLayer.face G) (X := Unit) (but x) DigestLayer.sidOf (fun no => (recOf no).run) nb CrsLayer.pledges y u
theorem lay_start {j t} {u : CrsLayer.Book (eng G) (ComKeys (eng G))} (e : u.source (but x) (fun no => (recOf no).run) t =
    source false (fun no => (recOf no).run) Whole (Early l G) u t) :
    layAt nb x (.move (.start j t)) u = lay l nb false (.move (.start j t)) u := by
  simp only [layAt, lay, CrsLayer.layer, Any.layer, e]
  rfl
theorem law_refused {j ρ} (hj : j ∉ G.on ρ \ G.C) (u) (w : Under G) :
    lawWith (cell g nb) (lay l nb false (.move (.start j ⟨.make ρ⟩)) u) w = .pure (((none, []), u), w) := by
  have e (s) : cell g nb (.start j ⟨.make ρ⟩ s) w = .pure (none, w) := by
    have : Engine.Shared.Sides.act (F := Lower G) (rules G nb) (g.str s) (.start j ⟨.make ρ⟩) w.1 = pure (none, w.1) :=
      if_neg fun c => hj (by have := c.2.1; rwa [show (⟨.make ρ⟩ : Moulin.Engine.Task (eng G)).old ∪ (⟨.make ρ⟩ : Moulin.Engine.Task (eng G)).new = G.on ρ from union_self _] at this)
    rw [cell_start, this]; exact PMF.pure_map ..
  simp only [lay, Any.layer, source, Bool.false_eq_true, false_implies, if_true]
  split
  · rfl
  refine (law_bind ..).trans ?_
  rw [law_look, PMF.pure_bind]
  refine (law_bind ..).trans ?_
  rw [law_call]
  erw [e, PMF.pure_bind]
  rfl
theorem stepAt_eq (ok : G.Ok) {y : Ask G} (h : Fine x y) (z : St G) : stepAt g nb x y z = step l g nb false y z := by
  refine congrArg (PMF.map _) (show lawWith _ (layAt nb x y z.1) _ = lawWith _ (lay l nb false y z.1) _ from ?_)
  rcases y with ((_ | _) | ⟨j, ⟨ρ | _ | _⟩⟩ | _ | _ | _ | _ | _) | _
  case move.start.make =>
    by_cases c : KeyStore.Covered (G := eng G) (but x) false ρ
    · rw [lay_start]; simp [CrsLayer.Book.source, source, c]
    · rw [law_refused l g nb fun hj => c (covered_old ok hj (h j ρ rfl))]
      simp only [layAt, CrsLayer.layer, CrsLayer.Book.source, if_neg c, ite_self]
      rfl
  case move.start.batch =>
    rw [lay_start]; simp [CrsLayer.Book.source, source]
  case move.start.hand =>
    rw [lay_start]; simp [CrsLayer.Book.source, source, covered_new ok]
  all_goals rfl

theorem only_send {s : Bool} {y : Ask G} (h : Fine x y ∨ s = false) : Only (fun q => q.1 = true → Fine x q.2) (send s y) :=
  ⟨fun e => h.resolve_right (by simp [show s = true from e]), fun _ => trivial⟩
theorem only_view (s : Bool) : Only (fun q => q.1 = true → Fine x q.2) (view (G := G) s) := (only_send (.inl (by rintro _ _ ⟨⟩))).map _
theorem only_after (m : Marks G) (s r relay y h) : Only (fun q => q.1 = true → Fine x q.2) (after m s r relay (up y h)) :=
  (only_send (.inl (by rintro _ _ ⟨⟩))).bind fun _ => (only_view s).bind fun _ => trivial
theorem route_net (idle : Party G × Moulin.Engine.Task (eng G)) (r j y h) (m : Marks G) : route l idle x (up (.net r j y) h) m =
    if ∃ n ∈ m.gs.tries r j y, G.N < m.met + n then pure ((some ((none, none), []), []), m) else
      (fun o => (o.1, if o.1.1.any (·.1.1.isSome) then (m.gs.tries r j y).elim o.2 fun n =>
        { o.2 with waves := o.2.waves ++ [(m.gs.side r, r)], met := o.2.met + n } else o.2)) <$>
        after m (m.gs.side r) r false (up (.net (m.gs.rank r) j y) h) := by cases y <;> rfl
theorem only_route {idle : Party G × Moulin.Engine.Task (eng G)} (hi : Idle x idle) (y : Ask G) (m : Marks G) :
    Only (fun q => q.1 = true → Fine x q.2) (route l idle x y m) := by
  rcases y with ((((⟨y, h⟩ | _ | _) | _) | ⟨j, t⟩ | _ | _ | ⟨c, _⟩ | _ | _) | _)
  case move.base.inl.up =>
    cases y <;> first | exact h.elim | exact (only_send (.inl (by rintro _ _ ⟨⟩))).map _ | exact only_after .. | skip
    · rw [route_net]; split_ifs; exacts [trivial, (only_after ..).map _]
    · exact (only_view _).bind fun _ => (only_view _).bind fun _ => trivial
  case move.start =>
    simp only [route]
    split_ifs
    · refine (only_send ?_).bind fun o => ?_
      · obtain ⟨ρ | _ | _⟩ := t
        · by_cases e : spot G ρ = x
          exacts [.inl fun _ _ q => by cases q; exact e, .inr (by simp [aim, e])]
        all_goals exact .inl (by rintro _ _ ⟨⟩)
      · split_ifs
        · refine (only_send (.inl fun _ _ q => ?_)).map _
          obtain ⟨-, ρ, e, e', -⟩ := hi
          injection q with q; injection q with _ q
          rw [q] at e; cases e; exact e'
        · trivial
    · trivial
  case move.pass =>
    simp only [route]
    cases m.runs[c]? with
    | none => trivial
    | some y => simp only [Option.elim]; split_ifs; exacts [trivial, (only_send (.inl (by rintro _ _ ⟨⟩))).map _]
  case move.look => exact (only_send (.inl (by rintro _ _ ⟨⟩))).bind fun _ => (only_send (.inl (by rintro _ _ ⟨⟩))).bind fun _ => trivial
  all_goals exact (only_send (.inl (by rintro _ _ ⟨⟩))).map _
end MoulinUnaided.Whole.Marking.Spot
