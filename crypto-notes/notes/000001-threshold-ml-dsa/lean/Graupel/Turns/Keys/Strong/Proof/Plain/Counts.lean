import Graupel.Proof.IdealKeygen.Strong.Answered
import Graupel.Turns.Keys.Strong.Proof.Plain.Plan
import Graupel.Turns.Keys.Strong.Proof.Wider
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms of Graupel: the three counts -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper (mm mb)
open Graupel.Tamper.Release (entries)
open Graupel.Release (Released)
open Graupel.Release.Marks (Mark released)
open Graupel.Release.Marks.Up (Listed fixed_point front)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ}

namespace Longer
theorem released_le {l l' : List Mark} (sub : l ⊆ l') (w h msg) : released F T N l w h msg ≤ released F T N l' w h msg :=
  have up {y z c r} (h : Released F T N (l.map Prod.fst) w y z c r) : Released F T N (l'.map Prod.fst) w y z c r :=
    h.imp_right (.imp fun _ => .imp_right fun m => List.map_subset _ sub m)
  Set.ncard_le_ncard (Set.image_mono fun _ ⟨y, z, r, I, a, b, c, d, enough, all, e⟩ => ⟨y, z, r, I, a, b, c, d,
    enough.trans (card_le_card fun _ n => mem_filter.2 ((mem_filter.1 n).imp_right (.imp_left up))), fun c n v => up (all c n v),
    e.imp fun _ => .imp fun _ => .imp_right fun m => sub m⟩) (Set.toFinite _)
theorem fixed_more (g l a) (c : Config (scheme F T N)) : fixed g (Release.Marks.moreGoal F T N l a c) =
    .pure (Listed F T N g a c.log ∧ released F T N l c.log a.1 a.2.1 < a.2.2.length) :=
  ((front g (ev := (fixed g : Prog _ _ Prop → _)) (fun _ _ => rfl) a).1 _).trans
    (congrArg PMF.pure (by simp only [Listed, and_assoc]))
theorem falls (form : Form) : Dealt.Falls (goal F T N form) := fun g l l' a c sub => by
  cases form <;> simp only [goal, fixed_map, fixed_point, fixed_more, PMF.pure_map] <;>
    refine Hops.Core.pure_le fun u => @decide_eq_true _ (propDecidable _) ?_ <;> replace u := @of_decide_eq_true _ (propDecidable _) u
  exacts [IdealKeygen.Strong.Longer.off_of F T N g sub u, ⟨u.1, (released_le sub ..).trans_lt u.2⟩]
end Longer
theorem counts : Counts := fun form E F T N o C c ε A => by
  refine Dealt.goal_counts (K := graupel F T N C) (M := model F T N) (note := noting F T N)
    (fun p s => s = (⟨p, fun _ => .idle, fun _ => none⟩ : State E)) Release.Reached
    (fun (s : State E) p a k => p = s.secrets ∧ ∃ run t rid view live, s.run run = .told t rid view live ∧ k ∈ live a)
    ?_ ?_ ?_ ?_ (fun _ => Release.stays F T N) ?_ (fun _ _ _ _ _ => rfl) (fun t t' κ g x r h => List.map_subset _ ?_)
    (Longer.falls form) o C c ε A
  · refine (congrArg (lazy _ · _) ((mm ..).trans (mb ..))).trans (lazy_first _ (fun κ _ => ?_) _)
    exact lazy_skip fun _ => lazy_skip fun _ => rfl
  · exact Leaves.map _ (leaves_bind (leaves_true _) fun _ _ _ _ _ => ⟨_, rfl, rfl⟩)
  · rintro f p _ rfl; rfl
  · rintro d κ i p _ rfl; exact ⟨_, rfl, .start⟩
  · rintro p s _ a k u ⟨rfl, run, _, _, _, _, told, m⟩
    have now := u.sound.run run
    rw [told] at now
    exact ⟨u.sound.secrets, now.2 a k m⟩
  · unfold entries
    split
    swap; · exact List.Subset.refl _
    dsimp only
    split
    swap; · exact List.Subset.refl _
    next told => exact listed_sub fun a k m l => h _ _ a k l ⟨rfl, _, _, _, _, _, told, m⟩
end Graupel.Turns.Keys.Strong.Plain
