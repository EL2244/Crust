import Common.Ladder.Statement.OnSupport
import Common.Ladder.Pruned
import Common.Hops.Proof.Basic
/-! # The step to the published form, with calls counted on the support

The bounds follow from those for pruned solvers, since the cut changes no distribution. The count is proved directly. -/
noncomputable section
namespace Common.Ladder
open Classical

theorem law_serve_one {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Law.Calls (fun _ => true) (h x s) 1) {p : Prog Q R α} {n : ℕ} (hp : Law.Calls (fun _ => true) p n) (s : σ) :
    Law.Calls (fun _ => true) (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact Hop.calls_le (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; simp at this ⊢; omega)
theorem law_toOne {n : ℕ} {B : Rho × Mat → Vec 6 Fq → P World.Target} (h : ∀ a t, Law.Calls (fun _ => true) (B a t) n) (A t) :
    Law.Calls (fun _ => true) (toOne B A t) (n + 2) := by
  have one := fun x T => law_calls_of_calls (merged_calls x T)
  rw [toOne, sample_bind]
  intro rho _
  refine Hop.calls_add (law_serve_one one (h _ _) _) fun ⟨⟨mu, w1, z⟩, T⟩ => ?_
  exact Hop.calls_add (m := 0) (law_serve_one one (law_calls_of_calls (challengeOf_calls mu w1)) T) fun _ => trivial
theorem stmsis_prune (ζ : ℕ) (B : Rho × Mat → Vec 6 Fq → P World.Target) :
    World.rom.stmsis ζ ζ (fun a t => prune (B a t)) = World.rom.stmsis ζ ζ B := by
  unfold World.stmsis
  refine Prog.Same.pr (Prog.Same.right _ fun a => Prog.Same.right _ fun t => ?_) _
  exact Prog.Same.left (Prog.Same.of_alike (prune_alike _)) _
theorem stmsisOne_congr (κ) (ζ : ℕ) {B B'} (e : ∀ A t, Prog.Same (B A t) (B' A t)) : stmsisOne κ ζ B = stmsisOne κ ζ B' := by
  unfold stmsisOne
  exact Prog.Same.pr (Prog.Same.right _ fun A => Prog.Same.right _ fun t => Prog.Same.left (e A t) _) _
theorem toOne_prune (B : Rho × Mat → Vec 6 Fq → P World.Target) (A t) : Prog.Same (toOne (fun a t => prune (B a t)) A t) (toOne B A t) := by
  unfold toOne
  exact Prog.Same.right _ fun rho => Prog.Same.left ((Prog.Same.of_alike (prune_alike _)).serve _ _) _

theorem oneOracleOnSupport : OneOracleOnSupport := fun ζ n B hζ h => by
  refine ⟨?_, law_toOne h⟩
  rw [← stmsis_prune, ← stmsisOne_congr _ _ (toOne_prune B)]
  exact (oneOracle ζ n _ hζ fun a t => prune_calls (h a t)).1
theorem uniformBallOnSupport : UniformBallOnSupport := fun ζ n B h => by
  have e := fun κ => stmsisOne_congr κ ζ fun A t => Prog.Same.of_alike (prune_alike (B A t))
  rw [← e, ← e]
  exact uniform_ball.2.2.2 ζ n _ fun A t => prune_calls (h A t)
set_option exponentiation.threshold 600 in
theorem publishedOnSupport : PublishedOnSupport := by
  refine ⟨fun n B h => ⟨?_, law_toOne h⟩, ?_, ?_, ?_⟩
  · rw [← pruneIsIdle]; exact (pruned B n h).1
  all_goals (unfold oracleLoss; push_cast; norm_num)
end Common.Ladder
