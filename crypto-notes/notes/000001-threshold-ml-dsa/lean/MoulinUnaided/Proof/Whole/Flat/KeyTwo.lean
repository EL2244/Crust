import MoulinUnaided.Proof.Whole.Flat.KeyPlanAfter
import MoulinUnaided.Proof.Whole.Flat.Two
open Common.Hop MoulinUnaided.Whole.Lines
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Kinds
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (Task)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Engine.Shared.Sides (heads Wider)
open MoulinUnaided.Whole.Parts (rules)
open MoulinUnaided.Whole.Lines.Key (pattern patterns chosen crowd)
open Common.Hop (raise)
open Common (Nothing)
open Shared.Gauss.Tool
open Moulin.Engine.Maj.Dig.Lines (val_sim)
variable {G : Setup} {α : Type} (l : Places) (g : Table G) (nb : ℕ) (last : α → State G → X Bool)

def tasks (z : St G) : List (Moulin.Engine.Task (eng G)) := z.2.1.runs.map (·.dg.1)
theorem two_crowd (n : ℕ) (B) : fixed g ((crowd l nb last n).play B) true =
    Hop.val (step l g nb true) (fun _ z => if ∃ x, n < (patterns x (tasks z)).length then 1 else 0) (B ()) .init := by
  refine (fixed_run g (fun y s => raise ((flat l nb last true).host y s)) (fun a s => raise ((crowd l nb last n).last a s)) (B ())
    (full l nb last true .init)).trans ?_
  refine (congrArg (avg · _) (lawWith_embed (h := fun y s => fixed g (raise ((flat l nb last true).host y s))) (full l nb last true)
    (host_flat g l nb last true) ..)).trans ((avg_map' ..).trans ?_)
  refine congrArg _ (funext fun r => ?_)
  show PMF.pure (decide (∃ x, n < (patterns x (tasks r.2)).length)) true = _
  by_cases e : ∃ x, n < (patterns x (tasks r.2)).length
  · simp only [if_pos e, decide_eq_true e]; simp
  · simp only [if_neg e, decide_eq_false e]; simp
variable (idle : Party G × Moulin.Engine.Task (eng G)) (p : Fin 128) (i : ℕ)
def paired (y : Ask G) (w : Marks G × (Bool → St G)) : PMF (Reply y × Marks G × (Bool → St G)) :=
  (lawWith (sides l g nb) (Key.route l idle p i y w.1) w.2).map fun r => (r.1.1, r.1.2, r.2)
theorem route_rest {y : Ask G} (h : ∀ j t, y ≠ .move (.start j t)) (m : Marks G) :
    Key.route l idle p i y m = Lines.route l idle p y m := by
  rcases y with (_ | ⟨j, t⟩ | _ | _ | _ | _ | _) | _
  case move.start => exact absurd rfl (h j t)
  all_goals rfl
variable {idle p}
theorem only_paired (hi : Lines.Idle p idle) (y : Ask G) (m : Marks G) :
    Only (fun q => q.1 = true → Fine p q.2) (Key.route l idle p i y m) := by
  rcases y with (_ | ⟨j, t⟩ | _ | _ | _ | _ | _) | _
  case move.start =>
    simp only [Key.route]
    split_ifs
    · refine (only_send ?_).bind fun o => ?_
      · obtain ⟨ρ | _ | _⟩ := t
        · by_cases e : spot G ρ = p
          · exact .inl fun _ _ q => by cases q; exact e
          · refine .inr (decide_eq_false fun c => e ?_)
            obtain ⟨s, -, q⟩ := Option.map_eq_some_iff.1 c.symm
            exact (congrArg Prod.fst q).symm
        all_goals exact .inl (by rintro _ _ ⟨⟩)
      · split_ifs
        · refine (only_send (.inl fun _ _ q => ?_)).map _
          obtain ⟨-, ρ, e, e', -⟩ := hi
          injection q with q; injection q with _ q
          rw [q] at e; cases e; exact e'
        · trivial
    · trivial
  all_goals (rw [route_rest l idle p i]; exacts [only_route l hi _ m, nofun])
theorem two_line (ok : G.Ok) (hi : Lines.Idle p idle) (B) :
    Hop.val (paired l g nb idle p i) (fun a w => win g last a (w.2 true)) (B ()) (⟨[], [], [], [], [], 0⟩, fun _ => .init) ≤
      fixed g ((line nb last p).play ((Key.apart l nb last idle p i).run B)) true := by
  refine le_trans ?_ (fixed_run g (fun y s => raise ((line nb last p).host y s)) (fun a s => raise ((line nb last p).last a s))
    ((Key.apart l nb last idle p i).run B ()) (fullAt nb last p .init)).ge
  refine le_trans ?_ (Hyb.val_aside ..).ge
  refine le_trans ?_ (Hyb.val_bind ..).ge
  refine le_trans ?_ (Eq.ge (val_ret ..))
  refine le_trans ?_ (Hyb.val_bind ..).ge
  refine val_sim (fun s (t : (line nb last p).σ × Tab Nothing) (u : Marks G × (Bool → St G)) =>
      s = (u.1, full l nb last false (u.2 false)) ∧ t.1 = fullAt nb last p (u.2 true))
    (fun y s t u F F' ⟨e, e'⟩ le => ?_) (B ()) (fun a s t u ⟨e, e'⟩ => ?_) (_, _)
    (fullAt nb last p .init, fun _ => none) (⟨[], [], [], [], [], 0⟩, fun _ => .init) ⟨rfl, rfl⟩
  · obtain ⟨t, T⟩ := t
    subst e e'
    rw [paired, avg_map']
    refine le_trans ?_ (Hyb.val_map ..).ge
    exact val_sides l g nb last ok (fun _ _ => rfl) (fun _ _ => rfl) _ (only_paired l i hi y u.1)
      (F' := fun r t => F' (r.1, r.2, t)) (fun r t e => le _ _ _ _ ⟨rfl, rfl⟩) u.2 T
  · subst e
    refine le_trans ?_ (Eq.ge (val_ret ..))
    rw [e', last_line]
    exact le_rfl
end MoulinUnaided.Whole.Marking.Spot.Kinds
