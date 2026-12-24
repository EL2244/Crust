import Graupel.Turns.Whole.Proof.MirFrame
import Graupel.Turns.Whole.Proof.MirLogic
/-! Graupel with tokens: a party's ties after a step that prepares a batch. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
namespace Ground
variable {G : Ground F Z C} {w w₀ : Under E Z C} {l l₀ : Seen E} {i : Party} {s : State E} {g g' : Numbers} {r : ℕ}
  {x : Run E} {rid : Digest} {b : Batch E}
theorem put_ne {r' : ℕ} (c : r' ≠ r) : (s.put r x).run r' = s.run r' := update_of_ne c ..
theorem put_same : (s.put r x).run r = x := update_self ..
/-- The party's ties after run r takes the state x, which holds no attempt. -/
theorem Member.put (h : G.Member l₀ w₀ i s g) (runs : ∀ r', r' ≠ r → G.TieRun l w i s g r' (s.run r'))
    (batches : ∀ rid, ∀ b ∈ s.batch rid, G.TieBatch l w i (g.batch rid) rid b) (gb : g'.batch = g.batch)
    (gr : ∀ r', r' ≠ r → g'.run r' = g.run r') (tie : G.TieRun l w i (s.put r x) g' r x)
    (early : ∀ r', r' ≠ r → (s.run r').Early → g.run r' ≠ g'.run r) (none : ∀ rid a, ¬ x.Holds rid a) :
    G.Member l w i (s.put r x) g' := by
  refine ⟨h.secrets, h.share, fun r' => ?_, gb ▸ batches, fun a b u v e => ?_, fun a b k c u v => ?_⟩
  · by_cases c : r' = r
    · subst c; rwa [put_same]
    · rw [put_ne c]; exact (runs r' c).move (fun _ => gr r' c) fun _ _ => ⟨rfl, congrFun gb _⟩
  · by_cases c : a = r <;> by_cases d : b = r
    · rw [c, d]
    · subst c; rw [put_ne d] at v; exact (early b d v ((gr b d).symm.trans e.symm)).elim
    · subst d; rw [put_ne c] at u; exact (early a c u ((gr a c).symm.trans e)).elim
    · rw [put_ne c] at u; rw [put_ne d] at v; exact h.early a b u v ((gr a c).symm.trans (e.trans (gr b d)))
  · by_cases e : a = r
    · subst e; rw [put_same] at u; exact (none _ _ u).elim
    by_cases d : b = r
    · subst d; rw [put_same] at v; exact (none _ _ v).elim
    rw [put_ne e] at u; rw [put_ne d] at v; exact h.apart a b k c u v
/-- No run signs on a batch that is neither ready nor dropped. -/
theorem Member.free (h : G.Member l w i s g) (a : s.batch rid ≠ some .dropped) (b : ¬ s.Alive rid) (r : ℕ) :
    (s.run r).rid ≠ some rid := fun d => by
  have := h.runs r
  cases y : s.run r <;> rw [y] at d this <;> cases d <;> exact this.elim a fun u => b u.1
/-- The party's ties after run r leaves its first steps and the batch rid takes the state b. -/
theorem Member.store (h : G.Member l₀ w₀ i s g) (free : ∀ r, (s.run r).rid ≠ some rid)
    (runs : ∀ r', r' ≠ r → G.TieRun l w i s g r' (s.run r'))
    (batches : ∀ rid', rid' ≠ rid → ∀ b ∈ s.batch rid', G.TieBatch l w i (g.batch rid') rid' b) (gr : g'.run = g.run)
    (gb : ∀ rid', rid' ≠ rid → g'.batch rid' = g.batch rid') (late : x = .idle ∨ x = .bound rid)
    (tie : G.TieBatch l w i (g'.batch rid) rid b) : G.Member l w i ((s.put r x).store rid b) g' := by
  have e1 {a} (u : ((s.put r x).run a).Early) : (s.run a).Early := by
    by_cases c : a = r
    · subst c; rw [put_same] at u; rcases late with rfl | rfl <;> exact u.elim
    · rwa [put_ne c] at u
  have e2 {a k c} (u : ((s.put r x).run a).Holds k c) : (s.run a).Holds k c := by
    by_cases c : a = r
    · subst c; rw [put_same] at u; rcases late with rfl | rfl <;> exact u.elim
    · rwa [put_ne c] at u
  refine ⟨h.secrets, h.share, fun r' => ?_, fun rid' b' m => ?_, fun a b u v e => h.early a b (e1 u) (e1 v) (gr ▸ e),
    fun a b k c u v => h.apart a b k c (e2 u) (e2 v)⟩
  · show G.TieRun l w i _ g' r' ((s.put r x).run r')
    by_cases c : r' = r
    · subst c; rw [put_same]; rcases late with rfl | rfl <;> trivial
    · rw [put_ne c]
      exact (runs r' c).move (fun _ => congrFun gr _) fun k m =>
        have ne : k ≠ rid := fun z => free r' (z ▸ m); ⟨update_of_ne ne .., gb k ne⟩
  · by_cases c : rid' = rid
    · subst c; obtain rfl : b = b' := Option.some.inj ((update_self rid' _ s.batch).symm.trans m); exact tie
    · rw [gb rid' c]; exact batches rid' c b' ((update_of_ne c ..).symm.trans m)
/-- The right side makes a call with one answer. -/
theorem Sim.ask {α β : Type} {p : Secrets} {a : Code E α} {x : Below (E := E) Z C} {k : x.Reply → Mixed (E := E) Z C β} {y w'} {P}
    (u : ∀ Y, G.low.ask x Y w = Y y (G.low.up w')) (h : G.Sim p a (k y) l w' P) : G.Sim p a (wide x >>= k) l w P :=
  fun X Y d e => (h X Y d e).trans_eq ((val_wide_bind ..).trans (u _)).symm
end Ground
/-- A new state of the run n below, with the same task. -/
theorem touch_running {w : Under E Z C} {n : ℕ} {x : Wide.Tokens.Run (setup E Z C)} (e : x.task = (w.mem.run n).task) :
    Touch w (w.running n x) n :=
  ⟨rfl, rfl, fun _ c => ⟨update_of_ne c .., rfl, rfl, fun _ _ => rfl⟩, by simp only [Floor.running, update_self]; exact e,
    fun _ _ _ _ => rfl⟩
end Graupel.Turns.Whole.Mirror
