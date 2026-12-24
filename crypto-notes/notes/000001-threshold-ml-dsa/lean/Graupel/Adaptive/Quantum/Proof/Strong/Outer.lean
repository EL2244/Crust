import Graupel.Adaptive.Quantum.Proof.Strong.SplitPicks
open Common Common.Hop Graupel.Proof
/-! # The strong forms under adaptive corruption: the three rare events of the real game -/
noncomputable section
namespace Graupel.Adaptive.Strong
open Classical Function Common Common.Threshold Graupel.Falls
open Common (Game avg)
open Graupel.Falls.Mirror (Real Read first begin host closing event pr_eq first_le host_avg pure_le twin collision_le strings_le event_split)
open Graupel.Out (play_le)
open Graupel.Proof.Text (map_then then_map map_twice lazy_of_fixed)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}
namespace Split
/-- An adversary with its output in α. -/
abbrev Plays (α : Type) := Given E → Prog (Move (scheme F T N)) (Moves F T N) α
theorem success_eq (win : List Mark → Goal (scheme F T N) α) (A : Plays F T N α) : success F T N win A =
    (lazy Query.law (play (first F T N (·, [])) (answer F T N) (fun a g => (fun b => decide b) <$> win g.2 a g.1) A)
      (fun _ => none) true).toReal := by
  unfold success
  rw [pr_eq]
  simp only [play, first, then_map, map_then]
  rfl
/-- The goal, and what the last step of the plain game reads. -/
def reading (f : Forgery types) (s : Real F T N) : Prog Query Query.Ans (Prop × Read F T N) :=
  beyondGoal F T N (s.entries.map (·, none)) f s.g >>= fun b => (b, ·) <$> closing F T N f s
def judged (P : Prop × Read F T N → Prop) : Game (Given E) (Moves F T N) (Forgery types) :=
  .on Query.law (first F T N (begin F T N)) (host F T N) fun f s => (fun r => decide (P r)) <$> reading F T N f s
theorem fixed_judged (g) (P : Prop × Read F T N → Prop) (f s) : fixed g ((fun r => decide (P r)) <$> reading F T N f s) =
    fixed g ((fun r => decide (P (Beyond F T N g s.g.log (s.entries.map (·, none)) f, r))) <$> closing F T N f s) := by
  rw [reading, then_map, fixed_bind, fixed_beyond, PMF.pure_bind, map_twice]
variable (A : Adversary F T N)
theorem judged_split {P P₁ P₂ : Prop × Read F T N → Prop} (h : ∀ r, P r → P₁ r ∨ P₂ r) :
    (judged F T N P).chance A ≤ (judged F T N P₁).chance A + (judged F T N P₂).chance A := by
  have e (P : Prop × Read F T N → Prop) : judged F T N P = { judged F T N fun _ => True with
      last := fun f s => (fun r => decide (P r)) <$> lower (reading F T N f s) } := by
    unfold judged Game.on; congr 1; funext f s; exact Hop.via_map ..
  rw [e P, e P₁, e P₂]
  exact splits _ _ _ _ (judged F T N fun _ => True) A _ (fun f s => lower (reading F T N f s)) _ _ _ fun r u => by
    simpa using h r (by simpa using u)
theorem judged_le {l : Forgery types → Real F T N → Prog Query Query.Ans Bool} {P}
    (h : ∀ g f s, fixed g ((fun r => decide (P r)) <$> reading F T N f s) true ≤ fixed g (l f s) true) :
    (judged F T N P).chance A ≤ (Game.on Query.law (first F T N (begin F T N)) (host F T N) l).chance A :=
  on_le Query.law (fun _ s t => s = t) (fun _ _ _ le => avg_le_avg fun _ _ => le _ _ _ rfl)
    (fun _ _ _ _ _ _ e le => e ▸ avg_le_avg fun _ _ => le _ _ _ rfl) (fun g f s _ e => e ▸ h g f s) A
theorem beyond_le : beyond F T N A ≤ (judged F T N (·.1)).chance A := by
  erw [judged, chance_on]
  refine (success_eq F T N _ A).trans_le (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_))
  refine play_le g (fun (s : Config (scheme F T N) × List Mark) (t : Real F T N) => s.1 = t.g ∧ s.2.map (·.1) = t.entries)
    (first_le F T N (·, []) (begin F T N) g _ fun _ => ⟨rfl, rfl⟩) (fun x s t G G' e le => ?_) (fun a s t e => ?_) A
  · obtain ⟨_, k⟩ := s
    obtain ⟨rfl, e⟩ := e
    rw [answer, fixed_map, avg_map]
    exact host_avg F T N g x t _ _ fun r u e' => le _ _ _ ⟨rfl, by simp only [List.map_append, List.map_map, e', ← e, comp_def, List.map_id']⟩
  · obtain ⟨_, k⟩ := s
    obtain ⟨rfl, e⟩ := e
    rw [fixed_judged F T N g (·.1), beyond_congr F T N (l' := t.entries.map (·, none)) (by simp only [← e, List.map_map, comp_def]),
      decide_beyond, fixed_map, map_true]
    exact ((avg_const ..).trans (avg_pure ..).symm |>.trans (avg_true _)).ge
theorem checked_ge : (judged F T N fun r => r.1 ∧ Graupel.Apart F r.2.1.2.hashed ∧ r.2.1.2.strings.Nodup ∧ r.2.2.2.1 ∉ r.2.2.2.2).chance A ≤
    (checked F T N).chance A := by
  refine judged_le F T N A fun g f s => ?_
  rw [fixed_judged]
  refine le_of_le_of_eq ?_ (congrArg (· true) ((fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_beyond ..)).trans (PMF.pure_bind ..)))).symm
  simp only [closing, then_map, fixed_bind, bind_true]
  refine (avg_le_avg fun _ _ => ?_).trans (avg_const ..).le
  refine le_of_le_of_eq ?_ ((congrArg (· true) (fixed_bind ..)).trans (bind_true ..)).symm
  refine avg_le_avg fun _ _ => le_of_le_of_eq ?_ ((congrArg (· true) (fixed_bind ..)).trans (bind_true ..)).symm
  exact avg_le_avg fun _ _ => pure_le id
end Split
open Split in
set_option exponentiation.threshold 600 in
theorem outer : Outer := fun _ F T N A M _ _ _ b v gains => by
  have s₁ := judged_split F T N A (P := (·.1)) (P₁ := fun r => r.1 ∧ Graupel.Apart F r.2.1.2.hashed ∧ r.2.1.2.strings.Nodup ∧
    r.2.2.2.1 ∉ r.2.2.2.2) (P₂ := fun r => ¬ Graupel.Apart F r.2.1.2.hashed ∨ ¬ r.2.1.2.strings.Nodup ∨ r.2.2.2.1 ∈ r.2.2.2.2)
    fun r h => by tauto
  have s₂ : (judged F T N fun r => ¬ Graupel.Apart F r.2.1.2.hashed ∨ ¬ r.2.1.2.strings.Nodup ∨ r.2.2.2.1 ∈ r.2.2.2.2).chance A ≤
      (event F T N fun r => ¬ Graupel.Apart F r.1.2.hashed ∨ ¬ r.1.2.strings.Nodup ∨ r.2.2.1 ∈ r.2.2.2).chance A :=
    judged_le F T N A fun g f s => (congrArg (· true) (fixed_judged ..)).le
  have s₃ := event_split F T N A (P := fun r => ¬ Graupel.Apart F r.1.2.hashed ∨ ¬ r.1.2.strings.Nodup ∨ r.2.2.1 ∈ r.2.2.2) fun r h => h
  have s₄ := event_split F T N A (P := fun r => ¬ r.1.2.strings.Nodup ∨ r.2.2.1 ∈ r.2.2.2) fun r h => h
  have := beyond_le F T N A
  have := checked_ge F T N A
  have := collision_le F T N A
  have := strings_le F T N A
  have := Falls.Steady.twin_rare F T N A b gains
  unfold twin at this
  linarith
end Graupel.Adaptive.Strong
