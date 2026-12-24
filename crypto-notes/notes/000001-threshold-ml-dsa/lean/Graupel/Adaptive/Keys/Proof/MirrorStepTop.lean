import Graupel.Adaptive.Keys.Proof.MirrorStepBatch
import Graupel.Adaptive.Keys.Proof.MirrorStepSign
import Graupel.Adaptive.Whole.Proof.MirrorLow
import Graupel.Adaptive.Whole.Proof.MirrorTop
/-! # The simulation at fixed tables from related states, move by move and for any shares -/
noncomputable section
namespace Graupel.Falls.Mirror.World
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Memory)
open scoped ENNReal
variable {E : Evaluator} {G : World E} {m : Memory E} {γ : Gate.Record} {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N}

variable (G) in
/-- The answers of the real game, with the record under the opening key. -/
abbrev hosts := After.Mirror.host G.F G.T G.N (Tamper.above G.κ.1)
theorem spoiled_entries {a b c c' d} (u : Spoiled (G := G) ⟨a, b, c, d⟩) : Spoiled (G := G) ⟨a, b, c', d⟩ := u
/-- The record plays no part in this loss. -/
theorem spoiled_lasts (g) (x) (b : Spoiled s) : ∀ r ∈ (fixed g (G.hosts x s)).support, Spoiled r.2 := fun r u => by
  rw [hosts, After.Mirror.host, fixed_map] at u
  obtain ⟨y, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
  have w := spoiled_stays g x b
  rw [host, fixed_map] at w
  exact spoiled_entries (a := y.2.1) (b := y.2.2) (d := drawn G.F G.T G.N s.g y.2.1 x ++ s.strings)
    (w _ ((PMF.mem_support_map_iff ..).2 ⟨y, v, rfl⟩))
theorem marks_none (t κ g) (i run x) : After.entries G.F G.T G.N t κ g (.step i run x) none = [] ∧
    After.entries G.F G.T G.N t κ g (.step i run x) (some (Output.refused, [])) = [] := by
  rcases x with _ | x
  · exact ⟨rfl, rfl⟩
  · cases x <;> exact ⟨rfl, rfl⟩
/-- One move of the adversary. -/
theorem Rel.moves (r : G.Rel s h m γ) (keeps : Keeps) (reads : Reads) (steps : Followed fun _ _ => True)
    (good : ¬ Spoiled s) (x) (F F') (dead : ∀ y s', Spoiled s' → F (y, s') = 0)
    (next : ∀ y s' (t' : Holding G.F G.T G.N × Floor E), G.Rel s' t'.1 t'.2.1 t'.2.2 → F (y, s') ≤ F' (y, t')) :
    avg (fixed G.D.query (G.hosts x s)) F ≤ avg (right G.F G.T G.N G.rel G.D G.κ x (h, m, γ)) F' := by
  have apart := (not_not.1 good).1
  cases x with
  | oracle z =>
    obtain ⟨γ', e, low⟩ := ora_run keeps reads apart r.calm r.tidy (p := call z) (noDraw_call z) r.low
    have e' : go G.below (wide (.ora z)) (m, γ) = (G.D.query z, m, γ') := ((go_bind _ (wide (.ora z)) pure _).trans rfl).symm.trans e
    rw [right_pure (noDraw_map _ (noDraw_call _))]
    simp only [fronting, go_map, e']
    exact (avg_pure ..).trans_le (next _ s (h, m, γ') { r with low := low })
  | corrupt i =>
    by_cases c : (Adaptive.model G.F G.T G.N).corruptible h.log i ∧ ¬ h.log.Corrupt i
    · obtain ⟨e, r'⟩ := r.fall keeps reads apart c.1 c.2
      rw [right_pure (by simp only [fronting, if_pos c]; exact noDraw_map _ (noDraw_falling _ _))]
      simp only [fronting, if_pos c]
      erw [go_map, e]
      rw [← r.log] at c
      simp only [hosts, After.Mirror.host, Falls.hosting, Model.answer, if_pos c]
      exact (avg_pure ..).trans_le (next _ _ (_, _) r')
    · rw [right_pure (by simp only [fronting, if_neg c]; trivial)]
      simp only [fronting, if_neg c, hosts, After.Mirror.host, Falls.hosting, Model.answer, r.log]
      exact (avg_pure ..).trans_le (next _ s (h, m, γ) r)
  | ideal _ x => exact x.elim
  | step i run x =>
    revert F F' dead next
    change Command types ⊕ Input at x
    intro F F' dead next
    by_cases c : Steps G.F G.T G.N h.log i run x
    swap
    · rw [right_pure (by simp only [fronting, if_neg c]; trivial)]
      simp only [fronting, if_neg c, hosts, After.Mirror.host, Falls.hosting, r.log]
      refine (avg_pure ..).trans_le ?_
      dsimp only
      erw [(marks_none ..).1, drawn_same s.g s.g.log]
      exact next _ s (h, m, γ) r
    have same : input (s.g.state i).1.secrets x = input (h.state i).secrets x := by
      rw [r.state, r.open']; unfold input; split <;> rfl
    have c' : Steps G.F G.T G.N s.g.log i run x := r.log ▸ c
    cases e : input (h.state i).secrets x with
    | none =>
      rw [right_pure (by simp only [fronting, if_pos c, e]; trivial)]
      simp only [fronting, if_pos c, if_pos c', hosts, After.Mirror.host, Falls.hosting, same, e, Option.elim]
      refine (avg_pure ..).trans_le ?_
      dsimp only
      erw [(marks_none ..).2, update_eq_self, drawn_same s.g, go_map, go_pure, update_eq_self]
      exact next _ _ (_, m, γ) (r.skip c)
    | some y =>
      have keys : (s.g.state i).1.secrets.keys = (G.sec i).keys := by rw [r.state]; rfl
      have left : fixed G.D.query (G.hosts (.step i run x) s) = (unif Seed).map fun z =>
          (some ((G.after s i run x y z).1, notes (G.after s i run x y z).1), G.recorded s i run x y z) := by
        simp only [hosts, After.Mirror.host, Falls.hosting, if_pos c', same, e, Option.elim, keys]
        erw [fixed_map, fixed_map, fixed_map, G.fixed_step, PMF.map_comp, PMF.map_comp, PMF.map_comp]
        rfl
      rw [left, right]
      refine (avg_map _ _ _).trans_le (le_of_le_of_eq ?_ (avg_map _ _ _).symm)
      simp only [fronting, if_pos c, e, Option.elim, r.pub]
      refine le_of_le_of_eq (avg_le_avg fun z _ => ?_) (avg_bind ..).symm
      by_cases b : Spoiled (G.after s i run x y z).2
      · exact (dead _ (G.recorded s i run x y z) fun c => b ⟨c.1, c.2⟩).trans_le zero_le
      obtain ⟨o, r'⟩ := steps E G s h m γ i run x y z ⟨keeps, r, c, e, (not_not.1 b).1, (not_not.1 b).2⟩ trivial
      refine le_of_le_of_eq ?_ (avg_go G.below (noDraw_map _ (noDraw_thin G.P (h.state i) (noting h.notes i run y z) run y z)) (m, γ) _).symm
      rw [go_map]
      refine le_of_eq_of_le (congrArg (fun v => F (some (v, notes v), _)) o.symm) ?_
      exact next _ _ (_, _) r'
end Graupel.Falls.Mirror.World
namespace Graupel.Adaptive.After.Mirror
open Graupel.Falls.Mirror Graupel.Falls.Mirror.World
theorem simulated : Simulated := fun _ G s h m γ p _ _ _ r => by
  have steps : Followed fun _ _ => True := fun E G s h m γ i run x₀ x z S _ => (Classical.em (Falls.Mirror.Signing ((h.state i).run run) x)).elim
    (sign_steps' E G s h m γ i run x₀ x z S) (batch_steps' E G s h m γ i run x₀ x z S)
  refine val_le_spoiled (fun s t => G.Rel s t.1 t.2.1 t.2.2) Spoiled (fun x _ => spoiled_lasts _ x) (fun f _ => spoiled_lost _ f)
    ?_ ?_ p _ _ r
  · exact fun f _ ⟨_, _, _⟩ r => r.last f
  · exact fun x _ ⟨_, _, _⟩ F F' r good => r.moves keeps reads steps good x F F'
end Graupel.Adaptive.After.Mirror
