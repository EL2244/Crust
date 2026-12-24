import Graupel.Turns.Keys.Strong.Proof.Tokens.Goals
import Graupel.Turns.Keys.Strong.Proof.Tokens.Plan
import Graupel.Turns.Keys.Strong.Proof.Wider
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms with tokens: the three counts -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper (mb)
open Graupel.Turns.Whole.Mirror.Booked (pickedVal eventPoints)
variable {E : Evaluator} {F : Whole.Primitives E} {Z : Whole.Sizes}

section
variable {l l' : List Whole.Pass.Entry} (sub : l ⊆ l') {w : Log (Whole.scheme F Z)} {h : Threshold.Holding Crew.types} {msg : Bytes}
include sub
theorem Excuses.mono {rid y z S} (u : Excuses F Z l w h msg rid y z S) : Excuses F Z l' w h msg rid y z S :=
  have up {c} : Whole.Pass.Locked F Z l w rid y z S msg c → Whole.Pass.Locked F Z l' w rid y z S msg c :=
    fun ⟨_, _, _, _, _, _, _, a, b, c, d, e⟩ => ⟨_, _, _, _, _, _, _, a, b, c, d, sub e⟩
  Model.Trivial.mono _ _ (fun _ _ => .imp_right (.imp_right fun e => ⟨e.1, e.2.1.imp fun _ => up, fun c a b => up (e.2.2 c a b)⟩)) u
theorem excused_le : excused F Z l w h msg ≤ excused F Z l' w h msg :=
  Set.ncard_le_ncard (fun _ ⟨y, z, S, e, u⟩ => ⟨y, z, S, e, u.mono sub⟩) (Set.toFinite _)
theorem points_sub (g μ e) : eventPoints g l w h msg μ e ⊆ eventPoints g l' w h msg μ e := by
  unfold eventPoints
  split
  swap; · exact List.nil_subset _
  next c run u _ _ =>
  rcases openedAt F Z w c run with _ | ⟨S, m, rid, view, A⟩
  · exact List.nil_subset _
  dsimp only [Option.elim]
  cases bodiesOf F Z w c rid
  · exact List.nil_subset _
  refine fun y b => (List.mem_filterMap.1 b).elim fun a k => List.mem_filterMap.2 ⟨a, k.1, ?_⟩
  obtain ⟨⟨p, q, v', z, r, t⟩, e⟩ := Option.ite_none_right_eq_some.1 k.2
  exact (if_pos ⟨p, q, v', z, r, t.mono sub⟩).trans e
theorem picked_sub (g) : pickedVal g l w h msg ⊆ pickedVal g l' w h msg := fun _ m =>
  let ⟨_, a, b⟩ := List.mem_flatten.1 m
  let ⟨_, ev, e⟩ := List.mem_map.1 a
  List.mem_flatten.2 ⟨_, List.mem_map_of_mem ev, points_sub sub g _ _ (e ▸ b)⟩
end
theorem falls (form : Form) : Dealt.Falls (form.goal F Z) := fun g l l' a c sub => by
  cases form <;> simp only [Form.goal, fixed_map, fixed_byPoints, fixed_oneMore, PMF.pure_map] <;>
    refine Hops.Core.pure_le fun u => decide_eq_true ?_ <;> replace u := of_decide_eq_true u
  · exact ⟨u.1, u.2.imp_left (.imp fun _ v => ⟨v.1, v.2.1, fun m => v.2.2 (picked_sub sub g m)⟩)⟩
  · exact ⟨u.1, u.2.1, u.2.2.1, (excused_le sub).trans_lt u.2.2.2⟩
theorem counts : Counts := fun form E F Z o C c ε A => by
  refine Dealt.goal_counts (K := WithTokens.dealt F Z C) (M := Whole.model F Z) (note := WithTokens.noting F Z)
    (fun p s => ∃ s1, s = (⟨p, s1, fun _ => .idle, fun _ => none⟩ : Whole.State E)) (Whole.Pass.Reached Z)
    (fun (s : Whole.State E) p a k => p = s.secrets ∧ ∃ run t rid view live, s.run run = .told t rid view live ∧ k ∈ live a)
    ?_ ?_ ?_ ?_ (fun _ => Whole.Pass.stays F Z) ?_ (fun _ _ _ _ _ => rfl) (fun t t' κ g x r h => ?_) (falls form) o C c ε A
  · refine (congrArg (lazy _ · _) (mb ..)).trans ((lazy_first _ (fun κ _ => ?_) _).trans Whole.Pass.keys_law)
    exact lazy_skip fun _ => lazy_skip fun _ => lazy_skip fun _ => rfl
  · exact leaves_bind (leaves_true _) fun _ _ _ _ _ _ => ⟨_, rfl, _, rfl⟩
  · rintro f p _ ⟨_, rfl⟩; exact ⟨_, rfl⟩
  · rintro d κ i p _ ⟨_, rfl⟩; exact ⟨_, rfl, .start _⟩
  · rintro p s _ a k u ⟨rfl, run, _, _, _, _, told, m⟩
    have now := u.sound.run run
    rw [told] at now
    exact ⟨u.sound.secrets, now.2 a k m⟩
  · unfold WithTokens.noting Whole.Pass.meeting
    split
    swap; · exact List.Subset.refl _
    dsimp only
    split
    swap; · exact List.Subset.refl _
    next told => exact listed_sub fun a k m l => h _ _ a k l ⟨rfl, _, _, _, _, _, told, m⟩
end Graupel.Turns.Keys.Strong.Tokens
