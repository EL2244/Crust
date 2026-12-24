import Graupel.Adaptive.Quantum.Proof.Strong.Outer
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Plan
open Common Common.Hop Graupel.Proof
/-! # The strong form after influenced keys: the three rare events of the real game -/
noncomputable section
namespace Graupel.Adaptive.After.Strong
open Classical Function Common Common.Threshold Graupel.Falls Graupel.Adaptive.After.Mirror
open Common (Game avg avg_pure onSide)
open Graupel.Adaptive.Strong (Mark beyondGoal)
open Graupel.Adaptive.Strong.Split (Beyond fixed_judged fixed_beyond decide_beyond beyond_congr)
open Graupel.Falls.Mirror (Real Read closing begin pure_le watch)
open Graupel.Out (play_le)
open Graupel.Proof.Text (map_then then_map map_twice lazy_of_fixed)
open Graupel.Tamper.Release (Test Opens)
variable {S : Source} {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}
attribute [local irreducible] Tamper.Short
namespace Front
/-- An adversary with its output in α. -/
abbrev Plays (S : Source) (α : Type) := Given E → Prog (Call S F T N) (Reply S F T N) α
/-- The verdict of the game. -/
def verdict (win : List Mark → Goal (scheme F T N) α) (a : α) (s : Play F T N) : Prog Query Query.Ans Bool :=
  (fun b => @decide (s.changed ∧ Short s.κ ∧ b) (propDecidable _)) <$> win (s.record.map (·, none)) a s.g
theorem success_play (test : Test E) (win : List Mark → Goal (scheme F T N) α) (A : Plays F T N S α) : success F T N test win A =
    (lazy Query.law (play ((fun y => (y.1, (⟨false, false, y.2.1, y.2.2, []⟩ : Play F T N))) <$> opening F T N) (answer S F T N test)
      (verdict F T N win) A) (fun _ => none) true).toReal := by
  rw [success, Falls.Mirror.pr_eq]
  simp only [play, verdict, then_map, map_then, map_twice]
attribute [local irreducible] opening
variable (S) in
def judged (P : Now F T N × Prop × Read F T N → Prop) : Game (Given E) (Reply S F T N) (Forgery types) :=
  .on Query.law (starting F T N) (serving S F T N) fun f u => (fun r => decide (P (u, r))) <$> Adaptive.Strong.Split.reading F T N f u.s
variable (A : Adversary S F T N)
theorem judged_split {P P₁ P₂ : Now F T N × Prop × Read F T N → Prop} (h : ∀ r, P r → P₁ r ∨ P₂ r) :
    (judged S F T N P).chance A ≤ (judged S F T N P₁).chance A + (judged S F T N P₂).chance A := by
  have e (P : Now F T N × Prop × Read F T N → Prop) : judged S F T N P = { judged S F T N fun _ => True with
      last := fun f (u : Now F T N) => (fun r => decide (P r)) <$> lower ((u, ·) <$> Adaptive.Strong.Split.reading F T N f u.s) } := by
    unfold judged Game.on; congr 1; funext f s
    refine Eq.trans (congrArg lower ?_) (Hop.via_map ..)
    rw [map_twice]
  rw [e P, e P₁, e P₂]
  exact splits _ _ _ _ (judged S F T N fun _ => True) A _ (fun f (u : Now F T N) => lower ((u, ·) <$> Adaptive.Strong.Split.reading F T N f u.s)) _ _ _
    fun r u => by simpa using h r (by simpa using u)
theorem judged_le (P : Now F T N × Read F T N → Prop) :
    (judged S F T N fun r => P (r.1, r.2.2)).chance A ≤ (event S F T N P).chance A :=
  on_le Query.law (fun _ s t => s = t) (fun _ _ _ le => avg_le_avg fun _ _ => le _ _ _ rfl)
    (fun _ _ _ _ _ _ e le => e ▸ avg_le_avg fun _ _ => le _ _ _ rfl)
    (fun g f s _ e => e ▸ (congrArg (· true) (fixed_judged F T N g (fun r => P (s, r.2)) f s.s)).le) A
theorem beyond_le : beyond S F T N A ≤ (judged S F T N fun r => r.1.changed ∧ Short r.1.κ ∧ r.2.1).chance A := by
  refine (success_play F T N _ _ A).trans_le (le_of_le_of_eq ?_ (chance_on ..).symm)
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  refine play_le g (fun (s : Play F T N) (u : Now F T N) => s = ⟨u.chosen, u.changed, u.κ, u.s.g, u.s.entries⟩)
    (opening_le F T N (fun y => ⟨false, false, y.1, y.2, []⟩) (fun y => ⟨false, false, y.1, begin F T N y.2⟩) g _ fun _ => rfl) ?_ ?_ A
  · rintro ((x | d) | c) _ ⟨a, b, κ, s⟩ G G' rfl le
    · cases b
      · erw [answer_early, serving, fixed_map, fixed_map, avg_map, avg_map]; exact avg_le_avg fun r _ => le _ _ _ rfl
      · erw [answer_late, serving, fixed_map, fixed_map, avg_map, avg_map, ← Falls.Mirror.hosting_fst F T N g x s.g s.hashed, host,
          fixed_map, avg_map, avg_map]
        exact avg_le_avg fun r _ => le _ _ _ rfl
    · cases a <;> cases b <;> exact (avg_pure ..).trans_le (le_of_le_of_eq (by exact le _ _ _ rfl) (Eq.symm (avg_pure ..)))
    · cases a
      · exact (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun y _ =>
          (avg_pure ..).trans_le (le_of_le_of_eq (by exact le _ _ _ rfl) (Eq.symm (avg_pure ..)))) (avg_bind ..).symm)
      · exact (avg_pure ..).trans_le (le_of_le_of_eq (by exact le _ _ _ rfl) (Eq.symm (avg_pure ..)))
  · rintro f _ u rfl
    rw [fixed_judged F T N g (fun r => u.changed ∧ Short u.κ ∧ r.1), verdict, fixed_map, fixed_beyond, PMF.pure_map, fixed_map, map_true]
    exact ((avg_const ..).trans (avg_pure ..).symm |>.trans (avg_true _)).ge
theorem checked_ge : (judged S F T N fun r => (r.1.changed ∧ Short r.1.κ ∧ r.2.1) ∧ Graupel.Apart F r.2.2.1.2.hashed ∧
    r.2.2.1.2.strings.Nodup ∧ r.2.2.2.2.1 ∉ r.2.2.2.2.2).chance A ≤ (checked S F T N).chance A := by
  have e : checked S F T N = layer S F T N (fun κ s => (decide (Short κ), κ, s))
      (fun x s => lower ((fun r => (r.1, s.1, r.2)) <$> host F T N s.1 x s.2))
      (fun f s => (Adaptive.Strong.checked F T N).last f s.2) false := by
    unfold checked Release.relast layer staged Mirror.checked staged
    congr 1
    funext f s
    rcases s with _ | ⟨_ | _, _⟩ <;> rfl
  rw [e]
  refine (chance_on ..).trans_le (le_of_le_of_eq ?_ (chance_eq ..).symm)
  refine (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed Query.law fun g => ?_))
  refine (stage_le F T N A _ _ _ _ g id _ (fun κ x s G => ?_) ?_).trans_eq (by simp only [id_map]; rfl)
  · exact Eq.symm ((congrArg (avg · _) ((congrArg (fixed g) (raise_lower _)).trans (fixed_map ..))).trans (avg_map ..))
  have zero (a) (s : Real F T N) (P : Prop × Read F T N → Prop) (h : ∀ r, ¬ P r) :
      fixed g ((fun r => @decide (P r) (propDecidable _)) <$> Adaptive.Strong.Split.reading F T N a s) true = 0 := by
    simp only [h, decide_false, fixed_map, map_true]; simp [indB, avg]
  rintro a _ _ (⟨b, κ, s⟩ | ⟨κ, s⟩)
  · exact (zero _ _ _ fun _ h => nomatch h.1.1).trans_le zero_le
  by_cases ok : Short κ
  swap; · exact (zero _ _ _ fun _ h => ok h.1.2.1).trans_le zero_le
  rw [id_map, decide_eq_true ok]
  erw [raise_lower]
  refine (congrArg (· true) (fixed_judged F T N g (fun r => (true = true ∧ Short κ ∧ r.1) ∧ Graupel.Apart F r.2.1.2.hashed ∧
    r.2.1.2.strings.Nodup ∧ r.2.2.2.1 ∉ r.2.2.2.2) a s)).trans_le ?_
  refine le_of_le_of_eq ?_ (congrArg (· true) ((fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_beyond ..)).trans (PMF.pure_bind ..)))).symm
  simp only [closing, then_map, fixed_bind, bind_true]
  refine (avg_le_avg fun _ _ => ?_).trans (avg_const ..).le
  refine le_of_le_of_eq ?_ ((congrArg (· true) (fixed_bind ..)).trans (bind_true ..)).symm
  refine avg_le_avg fun _ _ => le_of_le_of_eq ?_ ((congrArg (· true) (fixed_bind ..)).trans (bind_true ..)).symm
  exact avg_le_avg fun _ _ => pure_le fun h => ⟨h.1.2.2, h.2⟩
end Front
open Front in
set_option exponentiation.threshold 600 in
theorem outer : Outer := fun S E F T N A M _ _ _ b v gains => by
  have mu : (twin S F T N).chance A ≤ v.collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 512) := by
    have := (((collides _ _ _ _ (twin S F T N) (isOracle F T N) watch A).2 v 1 (2 ^ 15 * (M + 2)) (profile F T N)
      gains).1 _ Falls.Mirror.marks (1 / 2 ^ 512) (by positivity) (spread F T N)).1
      ((owns _ _ _ _ _ _ _ _ (twin S F T N) (isOracle F T N) (onSide watch) A M b).2.1 _ _ (budget F T N M))
    exact (twin_le F T N A).trans this
  have s₁ := judged_split F T N A (P := fun r => r.1.changed ∧ Short r.1.κ ∧ r.2.1)
    (P₁ := fun r => (r.1.changed ∧ Short r.1.κ ∧ r.2.1) ∧ Graupel.Apart F r.2.2.1.2.hashed ∧ r.2.2.1.2.strings.Nodup ∧
      r.2.2.2.2.1 ∉ r.2.2.2.2.2)
    (P₂ := fun r => ¬ Graupel.Apart F r.2.2.1.2.hashed ∨ ¬ r.2.2.1.2.strings.Nodup ∨ r.2.2.2.2.1 ∈ r.2.2.2.2.2) fun r h => by tauto
  have s₂ := judged_le F T N A fun r => ¬ Graupel.Apart F r.2.1.2.hashed ∨ ¬ r.2.1.2.strings.Nodup ∨ r.2.2.2.1 ∈ r.2.2.2.2
  have s₃ := event_split F T N A (P := fun r => ¬ Graupel.Apart F r.2.1.2.hashed ∨ ¬ r.2.1.2.strings.Nodup ∨ r.2.2.2.1 ∈ r.2.2.2.2) fun r h => h
  have s₄ := event_split F T N A (P := fun r => ¬ r.2.1.2.strings.Nodup ∨ r.2.2.2.1 ∈ r.2.2.2.2) fun r h => h
  have := beyond_le F T N A
  have := checked_ge F T N A
  have := collision_le F T N A
  have := strings_le F T N A
  unfold twin at mu
  linarith
end Graupel.Adaptive.After.Strong
