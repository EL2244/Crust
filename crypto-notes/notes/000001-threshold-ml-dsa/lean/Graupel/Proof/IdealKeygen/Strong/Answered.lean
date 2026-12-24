import Graupel.Proof.IdealKeygen.Answered
import Graupel.Proof.Strong.Release.Split
import Graupel.Statement.IdealKeygen.Strong.Claim
open Common.Hop Graupel.Proof
/-! # Graupel after the ideal key generation: a longer record gives more picked points -/
noncomputable section
namespace Graupel.IdealKeygen.Strong.Longer
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (avg avg_pure lazy_map)
open Graupel.Proof.Text (map_twice map_then then_map lazy_of_fixed)
open Graupel.Tamper (Short)
open Graupel.Tamper.Release (Test)
open Graupel.Release (Entry Released)
open Graupel.Release.Marks (Mark pointGoal)
open Graupel.Release.Marks.Up (eventPoints pointsVal pickedVal Off fixed_point)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (g : (z : Oracle) → z.Ans)
attribute [local irreducible] Short

theorem points_sub (w msg) {P P'} (h : ∀ c r o a, P c r o a → P' c r o a) :
    pointsVal F T N g w msg P ⊆ pointsVal F T N g w msg P' := by
  have one (μ e) : eventPoints F T N g w P μ e ⊆ eventPoints F T N g w P' μ e := by
    unfold eventPoints
    split
    swap; · exact List.nil_subset _
    next c run o _ _ =>
    rcases requestOf F T N w c run with _ | ⟨r, rid⟩
    · exact List.nil_subset _
    dsimp only [Option.elim]
    cases bodiesOf F T N w c rid
    · exact List.nil_subset _
    intro z m
    obtain ⟨a, ha, u⟩ := List.mem_filterMap.1 m
    refine List.mem_filterMap.2 ⟨a, ha, ?_⟩
    split_ifs at u with p
    exact (if_pos (h _ _ _ _ p)).trans u
  intro z m
  obtain ⟨_, u, v⟩ := List.mem_flatten.1 m
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 u
  exact List.mem_flatten.2 ⟨_, List.mem_map_of_mem he, one _ e v⟩
theorem picked_sub {l l' : List Mark} (sub : l ⊆ l') (w msg h) : pickedVal F T N g w msg l h ⊆ pickedVal F T N g w msg l' h := by
  have up {y z c r} (h : Released F T N (l.map Prod.fst) w y z c r) : Released F T N (l'.map Prod.fst) w y z c r :=
    h.imp_right (.imp fun _ => .imp_right fun m => List.map_subset _ sub m)
  exact points_sub F T N g w msg fun c r o a => .imp_right (.imp_right (.imp_left fun ⟨view, v', z, at', enough, all⟩ =>
    ⟨view, v', z, at', enough.trans (card_le_card fun c n => mem_filter.2 ((mem_filter.1 n).imp_right (.imp_left up))),
      fun c n v => up (all c n v)⟩))
theorem off_of {l l' : List Mark} (sub : l ⊆ l') {a w} (h : Off F T N g l' a w) : Off F T N g l a w :=
  h.imp_right (.imp_left (.imp fun _ => .imp_right (.imp_right fun new m => new (picked_sub F T N g sub _ _ _ m))))
theorem forge_eq (test : Test E) (A : Lister F T N) : forge F T N C test A = (lazy Oracle.dist (Hop.play
    ((fun y => (hide y.1, false, (false, y.2), [])) <$> Tamper.opening F T N C) (answer F T N C test)
    (fun a s => (fun b : Prop => decide ((s.2.1.1 ∧ Short s.2.1.2.1) ∧ b)) <$>
      pointGoal F T N (Tamper.Strong.blank s.2.2) a s.2.1.2.2) A) (fun _ => none) true).toReal := by
  unfold forge Tamper.Strong.Course.success Env.Pr
  rw [Out.law_random, ← Hops.Core.map_decide, ← lazy_map]
  refine congrArg (fun p => (lazy _ p _ true).toReal) ?_
  simp only [Hop.play, course, then_map, map_then, map_twice]
  exact bind_congr fun _ => bind_congr fun _ => congrArg (· <$> _) (funext fun _ => by congr)
theorem step_le (test : Test E) (x s t) (G G' : _ → ℝ≥0∞) (e : s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ t.2.2 ⊆ s.2.2)
    (le : ∀ r s' t', s'.1 = t'.1 ∧ s'.2.1 = t'.2.1 ∧ t'.2.2 ⊆ s'.2.2 → G (r, s') ≤ G' (r, t')) :
    avg (fixed g (answer F T N C Tamper.Release.Answered x s)) G ≤ avg (fixed g (answer F T N C test x t)) G' := by
  obtain ⟨b, u, l⟩ := s; obtain ⟨_, _, l'⟩ := t; obtain ⟨rfl, rfl, sub⟩ := e
  rcases x with x | c <;> simp only [answer] <;> split_ifs
  · rcases x with x | d <;> simp only [Tamper.Release.answer, fixed_map, avg_map] <;>
      refine avg_le_avg fun r _ => le _ _ _ ⟨rfl, rfl, ?_⟩
    exacts [List.append_subset.2 ⟨fun _ m => List.mem_append_left _ (entries_sub F T N test _ _ _ _ m),
      fun _ m => List.mem_append_right _ (sub m)⟩, sub]
  · exact (avg_pure ..).trans_le ((le _ (b, u, l) (b, u, l') ⟨rfl, rfl, sub⟩).trans_eq (avg_pure ..).symm)
  · exact (avg_pure ..).trans_le ((le _ (b, u, l) (b, u, l') ⟨rfl, rfl, sub⟩).trans_eq (avg_pure ..).symm)
  · rw [fixed_map, avg_map, avg_map]
    exact avg_le_avg fun r _ => le _ _ _ ⟨rfl, rfl, List.Subset.refl _⟩
end Graupel.IdealKeygen.Strong.Longer
namespace Graupel.IdealKeygen.Strong
open Classical Common Graupel.Proof.Hops.Tool Graupel.IdealKeygen.Strong.Longer
theorem answered : Answered := fun E F T N C A test => by
  rw [forge_eq, forge_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Text.lazy_of_fixed _ fun g => Out.play_le g _ (fun G G' le => ?_)
    (Longer.step_le F T N C g test) (fun a s t e => ?_) A)
  · exact avg_le_avg fun y m => by
      rw [fixed_map, PMF.mem_support_map_iff] at m
      obtain ⟨_, -, rfl⟩ := m
      exact le _ _ _ ⟨rfl, rfl, List.Subset.refl _⟩
  · obtain ⟨b, u, l⟩ := s; obtain ⟨_, _, l'⟩ := t; obtain ⟨rfl, rfl, sub⟩ := e
    rw [fixed_map, fixed_map, Graupel.Release.Marks.Up.fixed_point, Graupel.Release.Marks.Up.fixed_point, PMF.pure_map, PMF.pure_map]
    exact Hops.Core.pure_le fun h => decide_eq_true ((of_decide_eq_true h).imp_right (off_of F T N g (List.map_subset _ sub)))
end Graupel.IdealKeygen.Strong
