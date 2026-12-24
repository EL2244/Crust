import Moulin.Proof.Chain.DitherSwap
import MoulinMajority.Proof.Reduction.DitherForm
open Moulin.Proof Moulin.Proof.Chain.Dither
noncomputable section
namespace MoulinMajority.Reduction.Dither
open Moulin.Proof Moulin.Proof.Chain Moulin.Proof.Chain.Dither MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Function Shared.Games Common
open scoped ENNReal
variable (s : Pair) (A : Mat)

theorem swap_first {cls : Moulin.Proof.Class} {A : Mat} (G : Good cls A) (C : Caps) (g s rho t1 i m Wq n) :
    LocLe (stripped i) (drawn cls.row s A i) (swapWeight C n)
      (first1 C (muOf g ⟨rho, A, t1⟩ m) (set1 g cls.row ⟨rho, A, t1⟩ m Wq))
      (first1 C (muOf g ⟨rho, A, t1⟩ m) (early1 g cls.row ⟨rho, A, t1⟩ (image A s) m Wq)) := by
  refine le_first (keeps_stripped i) (keeps_drawn _ s A i) fun Ψ Ψ' H τ mus set e l => ?_
  simp only [stripped, drawn_made _ s A e, set1, early1, mean_pure, mean_map, mean_bind, pick_put G.2]
  rw [mean_comm, ← mean_mul, weight_succ n l]
  refine mean_mono _ fun o _ => ?_
  generalize muOf g ⟨rho, A, t1⟩ m set = mu
  have after (w Z) := H (some w) { τ with y := Z, stage := .opened mu w (pickAt g cls.row A set (enc' 14 (w + Wq)) o) }
    (mu :: mus) (set.put (points cls.row A mu (enc' 14 (w + Wq))) o)
  cases pick : first fun j => sampleInBall (rd g set (take 48 (o j))) with
  | none =>
    simp only [stripped, Chain.Dither.drawn, pickAt, pick, Option.map_none, mean_pure, List.length_cons, Option.elim_none] at after ⊢
    refine le_trans ?_ (mul_le_mul_left (le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 one_le_swapped)) _)
    rw [← mean_mul]
    refine (mean_const _ _).symm.trans_le (mean_mono _ fun Z _ => ?_)
    rw [← mean_mul]
    exact mean_mono _ fun w _ => after w Z
  | some j =>
    simp only [stripped, Chain.Dither.drawn, pickAt, pick, Option.map_some, mean_pure, mean_map, List.length_cons,
      Option.elim_some] at after ⊢
    refine (mean_mono _ fun w _ => after w 0).trans ?_
    rw [mean_mul, mul_assoc]
    exact mul_le_mul_right (Dither.swap_le (μ := centre cls.row τ) G _ _) _
theorem swap_step (C : Caps) (g) (cls : Moulin.Proof.Class) (rho A s u) (G : Good cls A) :
    Dither.Step stripped (drawn cls.row s A) (swapWeight C) (ans (code C .set s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g u)
      (ans (code C .first s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g u) :=
  step_form (a := ans (code C .set s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g)
    (a' := ans (code C .first s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g)
    (set_form C g s _ _ _) (first_form C g s _ _ _) (swap_block _ s A C)
    (fun i m Wq n => swap_first G C g s rho _ i m Wq n) (fun i c _ => swap_second _ s A _ i c)
    (fun i _ => swap_third _ s A _ rho _ i) u
end MoulinMajority.Reduction.Dither
