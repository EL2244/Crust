import Moulin.Proof.Layer.Prim.Law
import Moulin.Proof.Majority.Link.ComCoin
open Common
noncomputable section
namespace Moulin.Engine.Maj.Com
open Classical Finset
open scoped ENNReal
open _root_.Common (each)
open _root_.Common (avg ofCoins)
open Shared.Gauss.Tool.Hyb (avg_comm avg_const avg_map avg_bind')
variable {α β : Type}

def late (K : ComKey) (u : Value) : PMF (Piece × Bits) :=
  (unif Piece).bind fun x => (fit K (digits x.val) u).map (x, ·)
abbrev Slot := ℕ × Fin 2

def meanL : List (Slot × ComKey × Value) → (List (Slot × Piece × Bits) → ℝ≥0∞) → ℝ≥0∞
  | [], g => g []
  | y :: t, g => avg (late y.2.1 y.2.2) fun b => meanL t fun l => g ((y.1, b) :: l)
variable (t : List (Slot × ComKey × Value)) (k : Slot)
theorem meanL_avg (μ : PMF β) (g : List (Slot × Piece × Bits) → β → ℝ≥0∞) :
    meanL t (fun l => avg μ (g l)) = avg μ fun b => meanL t (g · b) := by
  induction t generalizing g with
  | nil => rfl
  | cons y t ih => simp only [meanL, ih]; exact avg_comm ..
theorem meanL_filter (g : List (Slot × Piece × Bits) → ℝ≥0∞) :
    meanL t (fun l => g (l.filter (·.1 ≠ k))) = meanL (t.filter (·.1 ≠ k)) g := by
  induction t generalizing g with
  | nil => rfl
  | cons y t ih =>
    by_cases h : y.1 = k
    · simp only [meanL, List.filter_cons, h, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false, avg_const]
      exact ih g
    · simp only [meanL, List.filter_cons, h, ne_eq, not_false_eq_true, decide_true, if_true]
      exact congrArg _ (funext fun b => ih fun l => g ((y.1, b) :: l))
theorem meanL_take (μ : PMF (Piece × Bits)) (g : Piece × Bits → List (Slot × Piece × Bits) → ℝ≥0∞) :
    meanL t (fun l => avg ((l.lookup k).elim μ .pure) fun b => g b (l.filter (·.1 ≠ k))) =
      avg ((t.lookup k).elim μ fun z => late z.1 z.2) fun b => meanL (t.filter (·.1 ≠ k)) (g b) := by
  induction t generalizing g with
  | nil => rfl
  | cons y t ih =>
    obtain ⟨k', y⟩ := y
    by_cases h : k' = k
    · subst h
      simp only [meanL, List.lookup_cons_self, Option.elim_some, avg_pure, List.filter_cons, ne_eq, not_true,
        decide_false, Bool.false_eq_true, if_false]
      exact congrArg _ (funext fun b => meanL_filter t k' (g b))
    · have h' : (k == k') = false := beq_false_of_ne (Ne.symm h)
      simp only [meanL, List.lookup_cons, h', List.filter_cons, h, ne_eq, not_false_eq_true, decide_true, if_true]
      exact (congrArg _ (funext fun b => ih fun b' l => g b' ((k', b) :: l))).trans (avg_comm ..)
end Moulin.Engine.Maj.Com
