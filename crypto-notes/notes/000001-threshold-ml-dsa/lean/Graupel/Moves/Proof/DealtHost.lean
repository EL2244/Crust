import Graupel.Moves.Proof.DealtHostSteps
import Aggregate.Advice.Proof.Programs
/-! # Both boxes of resharing on coins that are drawn at the start -/
noncomputable section
namespace Graupel.Reshare.Moves.Deal
open Classical Finset Function Common Common.Hop
open scoped ENNReal
open Sums.Box (host exact game)
open Views (replies)
variable {L : Line}

/-- The bytes of dealers and the pools in one table. -/
abbrev Bytes' (L : Line) := Dealer L ⊕ Digest × Fin 128 → Blinds
/-- Each list of calls has a shift of the dealer's coefficients, a shift of the streams that reads bytes alone, and a choice
of distinct places for the dealers' bytes, which keep all replies. -/
def Matched (L : Line) (x : RQ) : Prop := ∀ l : List (Sums.Box.Call L), ∃ (c : Fin (L.t 0 - 1) → RQ)
  (D : Bytes' L → Digest × Party × Party → Point) (f : Dealer L → Dealer L ⊕ Digest × Fin 128), Injective f ∧ ∀ a P W,
    replies (step (P + D W) (fun z => W (f z)) x none) l (none, .start, .start x (a + c)) =
      replies (step P (fun z => W (.inl z)) 0 (some (x, fun n k => W (.inr (n, k))))) l (none, .start, .start 0 a)

instance : (z : Cell L) → Fintype z.Ans | .inl _ => inferInstanceAs (Fintype Point) | .inr _ => inferInstanceAs (Fintype Blinds)
instance : (z : Cell L) → Nonempty z.Ans | .inl _ => inferInstanceAs (Nonempty Point) | .inr _ => inferInstanceAs (Nonempty Blinds)
instance : Fintype (Digest × Party × Party → Point) := inferInstance
instance : Fintype (Dealer L → Blinds) := inferInstance
instance : Fintype (Bytes' L) := inferInstance
instance : Fintype Pools := inferInstance
/-- A table of both families is a pair of tables. -/
def tablesEquiv : (Digest × Party × Party → Point) × (Dealer L → Blinds) ≃ ((z : Cell L) → z.Ans) where
  toFun y := tables y.1 y.2
  invFun g := (fun z => g (.inl z), fun z => g (.inr z))
  left_inv _ := rfl
  right_inv _ := funext fun | .inl _ => rfl | .inr _ => rfl
/-- The bytes of dealers and the pools are one table. -/
def bytesEquiv : Bytes' L ≃ (Dealer L → Blinds) × Pools where
  toFun W := (fun z => W (.inl z), fun n k => W (.inr (n, k)))
  invFun y := Sum.elim y.1 fun z => y.2 z.1 z.2
  left_inv _ := funext fun | .inl _ => rfl | .inr _ => rfl
  right_inv _ := rfl
theorem chance_tables (x : RQ) (flood) (B) : (game (L := L) x flood).chance B =
    (mean (unif (Fin (L.t 0 - 1) → RQ)) fun a => mean (unif (Digest × Party × Party → Point)) fun P => mean (unif (Dealer L → Blinds)) fun U =>
      val (fun y t => fixed (tables P U) (host x flood y t)) (fun b _ => indB b) (B ()) (none, .start, .start x a)).toReal := by
  have law : Cell.law (L := L) = fun z : Cell L => unif z.Ans := funext fun | .inl _ => rfl | .inr _ => rfl
  rw [game, chance_on, law, ← avg_true, mean_comm]
  simp only [mean_comm (unif (Fin (L.t 0 - 1) → RQ))]
  refine congrArg _ ((Aggregate.Advice.Proof.lazy_eq ..).trans ((@mean_unif_congr _ _ _ _ (_) (_) tablesEquiv _).symm.trans
    ((mean_unif_prod _).trans (congrArg _ (funext fun P => congrArg _ (funext fun U => ?_))))))
  refine (avg_true _).trans ?_
  rw [play, fixed_bind, bind_true, fixed_map, avg_map]
  refine (congrArg (avg · _) (PMF.bind_pure _)).trans (congrArg _ (funext fun a =>
    (fixed_run (tables P U) (host x flood) (fun b _ => pure b) (B ()) _).trans ?_))
  exact congrArg (val _ · _ _) (funext fun b => funext fun _ => (avg_true _).symm.trans (avg_pure ..))
theorem mean_moved {A S I J X : Type} [AddGroup A] [Fintype A] [AddGroup S] [Fintype S] [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [Fintype X] [Nonempty X] (c : A) (D : (I → X) → S) {f : J → I} (inj : Injective f) (F : A × S × (J → X) → ℝ≥0∞) :
    mean (unif (A × S × (I → X))) (fun ω => F (ω.1 + c, ω.2.1 + D ω.2.2, fun z => ω.2.2 (f z))) = mean (unif _) F := by
  simp only [mean_unif_prod]
  refine Eq.trans (congrArg _ (funext fun a => ?_))
    (mean_unif_equiv (Equiv.addRight c) fun a => mean (unif S) fun P => mean (unif (J → X)) fun U => F (a, P, U))
  rw [mean_comm]
  refine (congrArg _ (funext fun W => mean_unif_equiv (Equiv.addRight (D W)) fun P => F (a + c, P, fun z => W (f z)))).trans ?_
  rw [mean_comm]
  exact congrArg _ (funext fun P => Views.mean_pick inj fun U => F (a + c, P, U))
theorem chance_of_matched {x : RQ} (h : Matched L x) (B) :
    (game (L := L) x none).chance B ≤ (game 0 (some (exact x))).chance B := by
  have key := Views.views (unif ((Fin (L.t 0 - 1) → RQ) × (Digest × Party × Party → Point) × (Dealer L → Blinds)))
    (unif ((Fin (L.t 0 - 1) → RQ) × (Digest × Party × Party → Point) × Bytes' L)) (fun ω => step ω.2.1 ω.2.2 x none)
    (fun ω => step ω.2.1 (fun z => ω.2.2 (.inl z)) 0 (some (x, fun n k => ω.2.2 (.inr (n, k)))))
    (fun ω => (none, .start, .start x ω.1)) (fun ω => (none, .start, .start 0 ω.1)) (fun l => by
      obtain ⟨c, D, f, inj, same⟩ := h l
      exact ⟨fun ω => (ω.1 + c, ω.2.1 + D ω.2.2, fun z => ω.2.2 (f z)), fun F => by convert mean_moved c D inj F using 3,
        fun ω => same ..⟩) indB (B ())
  rw [chance_tables, chance_tables]
  refine le_of_eq (congrArg _ ?_)
  simp only [mean_unif_prod] at key
  simp only [real_step]
  refine key.trans (congrArg _ (funext fun a => congrArg _ (funext fun P => ?_)))
  refine (mean_unif_congr bytesEquiv fun y => val (fun c t => .pure (step P y.1 0 (some (x, y.2)) c t)) (fun b _ => indB b) (B ())
    (none, .start, .start 0 a)).trans ((mean_unif_prod _).trans (congrArg _ (funext fun U => Eq.symm ?_)))
  exact Views.early _ (fun V => step P U 0 (some (x, V))) (fun t n => t.2.2.lists n ≠ none)
    (fun V y t n => lists_stay P U 0 _ y t n) (ideal_step P U x) ..
end Graupel.Reshare.Moves.Deal
