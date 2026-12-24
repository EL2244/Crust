-- Counterpart under static corruption: `MoulinMajority.Proof.EarlyDith`.
import Moulin.Proof.Gauss.Core.ManyLateBase
import MoulinMajority.Adaptive.Static.Proof.EarlyTable
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {U : Above G}

theorem early_pmf_bind {α β : Type} (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
theorem early_pmf_pure {α : Type} (a : α) : (Pure.pure a : PMF α) = PMF.pure a := rfl
def seatDith (j : Party G) : PMF (Fin 64 → Pair) := each 64 fun _ => dither (G.roundingRow (G.committee j))
def early_dithLaw : PMF (Party G → Fin 64 → Pair) := each G.n seatDith
theorem drawLaw_eq : (drawLaw : PMF (Draw G)) = (unif (Table G)).bind fun T => early_dithLaw.map (T, ·) := rfl
theorem each_redraw {α : Type} : ∀ {n : ℕ} (P : Fin n → PMF α) (j : Fin n) (F : (Fin n → α) → ℝ≥0∞),
    avg (each n P) (fun v => avg (P j) fun x => F (Function.update v j x)) = avg (each n P) F
  | n + 1, P, j, F => by
    have succ (H : (Fin (n + 1) → α) → ℝ≥0∞) : avg (each (n + 1) P) H =
        avg (P 0) fun a => avg (each n fun i => P i.succ) fun v => H (Fin.cons a v) := Shared.Gauss.Core.Late.mean_succ P H
    rw [succ, succ]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.update_cons_zero]
      exact (mean_const _ _).trans (mean_comm ..)
    · simp only [← Fin.cons_update]
      exact congrArg _ (funext fun a => each_redraw (fun i => P i.succ) i fun v => F (Fin.cons a v))
def Mode.givenOn (μ : Mode G (Laws U)) (k : ℕ) (T : Table G) (D : Finset (Party G)) (v : Party G → Fin 64 → Pair) :
    Mode G (Laws U) := { μ.fixT k T with
  dither := fun w a => if w.index a.transcript = some k ∧ a.party ∈ D then pure (nth (v a.party)) else μ.dither w a }
theorem givenOn_empty (μ : Mode G (Laws U)) (k T v) : μ.givenOn k T ∅ v = μ.fixT k T := by
  simp only [Mode.givenOn, notMem_empty, and_false, if_false]; rfl
theorem givenOn_univ (μ : Mode G (Laws U)) (k T v) : μ.givenOn k T univ v = μ.given k (T, v) := by
  simp only [Mode.givenOn, mem_univ, and_true]; rfl
def World.DrewAt (k : ℕ) (j : Party G) (w : World G) : Prop := ∃ a ∈ w.runs, a.party = j ∧ w.Drew k a
end MoulinMajority.Adaptive
