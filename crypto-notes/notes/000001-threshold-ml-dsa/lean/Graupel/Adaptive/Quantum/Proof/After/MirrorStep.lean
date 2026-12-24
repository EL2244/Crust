import Graupel.Adaptive.Quantum.Proof.After.Plan
import Graupel.Adaptive.Quantum.Proof.MirrorTop
/-! # The simulation at fixed tables from related states, for any shares and with oracle calls that keep the state -/
noncomputable section
namespace Graupel.Falls.Mirror.Steady
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Memory)
open Graupel.Falls.Wide.Steady (Cache)
open Graupel.Falls.Mirror.World
open scoped ENNReal
variable {E : Evaluator} {G : World E} {m : Memory E} {γ : Gate.Record} {v : Cache} {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N}

/-- One move of the adversary, with the record under the opening key. -/
theorem moves (r : G.Rel s h m γ) (held : Cached G m v) (steps : Followed fun _ _ => True) (good : ¬ Spoiled s) (x) (F F')
    (dead : ∀ y s', Spoiled s' → F (y, s') = 0)
    (next : ∀ y s' (t' : Holding G.F G.T G.N × Floor E), G.Rel s' t'.1 t'.2.1 t'.2.2.1 ∧ Cached G t'.2.1 t'.2.2.2 → F (y, s') ≤ F' (y, t')) :
    avg (fixed G.D.query (G.hosts x s)) F ≤ avg (right G.F G.T G.N G.rel G.D G.κ x (h, m, γ, v)) F' := by
  have apart := (not_not.1 good).1
  cases x with
  | oracle z =>
    rw [right_pure (noDraw_map _ (noDraw_call _))]
    simp only [fronting, go_map, show go (below G) (wide (.ora z)) (m, γ, v) = _ from go_ora r.low held z]
    exact (avg_pure ..).trans_le (next _ s (h, m, γ, v) ⟨r, held⟩)
  | corrupt i =>
    by_cases c : (Adaptive.model G.F G.T G.N).corruptible h.log i ∧ ¬ h.log.Corrupt i
    · obtain ⟨m', γ', γ'', v', old, new, low, held'⟩ := falling_run (v := v) r apart (i := i) ⟨⟨r.calm, fun u => c.2 ((r.marked i).1 u)⟩, by
        rw [show m.book.marked = univ.filter fun j => h.log.Corrupt j from Finset.ext fun j => by simp [r.marked]]; exact c.1⟩
      have r' := (r.fall keeps reads apart c.1 c.2).2
      rw [old] at r'
      rw [right_pure (by simp only [fronting, if_pos c]; exact noDraw_map _ (noDraw_falling _ _))]
      simp only [fronting, if_pos c]
      erw [go_map, new]
      rw [← r.log] at c
      simp only [hosts, After.Mirror.host, Falls.hosting, Model.answer, if_pos c]
      exact (avg_pure ..).trans_le (next _ _ (_, m', γ'', v')
        ⟨{ r' with low := low.mono (List.Subset.refl _) (attempts_mono (List.subset_cons_self ..)) }, held'⟩)
    · rw [right_pure (by simp only [fronting, if_neg c]; trivial)]
      simp only [fronting, if_neg c, hosts, After.Mirror.host, Falls.hosting, Model.answer, r.log]
      exact (avg_pure ..).trans_le (next _ s (h, m, γ, v) ⟨r, held⟩)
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
      exact next _ s (h, m, γ, v) ⟨r, held⟩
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
      exact next _ _ (_, m, γ, v) ⟨r.skip c, held⟩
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
      obtain ⟨new, stay⟩ := go_mild (G := G) (v := v) (mild_thin G.P (h.state i) (noting h.notes i run y z) run y z) (m := m) (γ := γ)
        (Prod.eta _).symm
      refine le_of_le_of_eq ?_ (avg_go (below G) (noDraw_map _ (noDraw_thin G.P (h.state i) (noting h.notes i run y z) run y z))
        (m, γ, v) _).symm
      rw [go_map, new]
      refine le_of_eq_of_le (congrArg (fun v => F (some (v, notes v), _)) o.symm) ?_
      exact next _ _ (_, _, _, v) ⟨r', fun e u => held e (stay ▸ u)⟩
theorem simulated (r : G.Rel s h m γ) (held : Cached G m v) (p) :
    val (fun x s => fixed G.D.query (G.hosts x s)) (fun f s => fixed G.D.query (Mirror.last G.F G.T G.N G.rel f s) true) p s ≤
      val (right G.F G.T G.N G.rel G.D G.κ) (ending G.F G.T G.N G.rel G.D G.κ) p (h, m, γ, v) := by
  have steps : Followed fun _ _ => True := fun E G s h m γ i run x₀ x z S _ => (Classical.em (Signing ((h.state i).run run) x)).elim
    (sign_steps' E G s h m γ i run x₀ x z S) (batch_steps' E G s h m γ i run x₀ x z S)
  refine val_le_spoiled (fun s t => G.Rel s t.1 t.2.1 t.2.2.1 ∧ Cached G t.2.1 t.2.2.2) Spoiled (fun x _ => spoiled_lasts _ x)
    (fun f _ => spoiled_lost _ f) ?_ ?_ p _ _ ⟨r, held⟩
  · exact fun f _ ⟨_, _, _, _⟩ r => r.1.last f
  · exact fun x _ ⟨_, _, _, _⟩ F F' r good => moves r.1 r.2 steps good x F F'
end Graupel.Falls.Mirror.Steady
