import Graupel.Proof.BindSlot
import Graupel.Proof.HeadPoly
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RoundTable
import Graupel.Proof.RowsField
import Graupel.Proof.Top.KeyWorld
import Graupel.Proof.TwoSignCoreEarly
import Graupel.Proof.TwoSignLabelAll
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
import Graupel.Proof.TwoSignSetCount
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Proof.TwoUpFit
import Graupel.Proof.TwoWholeWideMoreStream
open Graupel.Proof
/-! # Graupel: one coefficient of the signers' summed shares, against one ideal draw

Each signer rounds its share of one coefficient with a draw of the sampler. The sum of the rounded values modulo q has
nearly the law of one discrete Gaussian draw at the summed deviation, whose centre is the sum of the real centres. -/
noncomputable section
namespace Graupel.Luck.Close
open Classical Finset Function Common
open Common (avg)
open Graupel.Proof.Flood (Div three)
open Graupel (coined)
open Graupel.NoiseDraw (bits)
open scoped ENNReal

/-- One coefficient of the sum, modulo q, of the signers' rounded values, for the integer centres C. -/
def coordLaw (d : NoiseDraw) (S : Finset Party) (C : Party → ℤ) : PMF Fq :=
  (each 128 fun _ => NoiseDraw.noise d).map fun v => ((∑ j ∈ S, roundGrid (bits d) (C j) (v j) : ℤ) : Fq)
/-- One ideal draw at the summed deviation of η values, with their coins, modulo q. -/
def idealLaw (d : NoiseDraw) (η : ℕ) (X : ℝ) : PMF Fq :=
  (coined (each η fun _ => roundCoin (bits d)) fun e => gauss (NoiseDraw.deviation d * √η) (X + ∑ j, (e j : ℝ) / 2 ^ bits d)).map
    fun p => ((p.2 : ℤ) : Fq)
/-- The cost of one coefficient at the order 4,096, for a shift x of the centre. -/
def cost (d : NoiseDraw) (η : ℕ) (x : ℝ) : ℝ := (1 + 1 / 4096) * three 16384 (2 ^ Round.within2 d) (NoiseDraw.deviation d) x η

theorem sum_enum {α : Type} [AddCommMonoid α] (S : Finset Party) (f : Party → α) :
    ∑ j ∈ S, f j = ∑ k : Fin #S, f (S.orderEmbOfFin rfl k) := by
  rw [← Finset.sum_coe_sort S f]
  exact (Equiv.sum_comp (S.orderIsoOfFin rfl).toEquiv fun x : S => f x).symm
theorem each_push' {α β : Type} {n : ℕ} (p : Fin n → PMF α) (f : Fin n → α → β) :
    (each n fun i => (p i).map (f i)) = (each n p).map fun v i => f i (v i) := by
  induction n with
  | zero => exact (congrArg PMF.pure (funext fun i => i.elim0)).trans (PMF.pure_map ..).symm
  | succ n ih =>
    show ((p 0).map (f 0)).bind (fun a => (each n fun i => (p i.succ).map (f i.succ)).bind fun v =>
        .pure (Fin.cons a v : Fin _ → β)) =
      ((p 0).bind fun a => (each n fun i => p i.succ).bind fun v => .pure (Fin.cons a v : Fin _ → α)).map _
    simp only [ih, PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def]
    refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg _ (funext fun i => ?_)))
    cases i using Fin.cases <;> rfl
theorem coordLaw_eq (d : NoiseDraw) (S : Finset Party) (C : Party → ℤ) : coordLaw d S C =
    (shownSum fun k : Fin #S => roundedDraw (NoiseDraw.noise d) (bits d) (C (S.orderEmbOfFin rfl k))).map
      fun p => ((p.2 : ℤ) : Fq) := by
  have inj : Injective (S.orderEmbOfFin rfl) := (S.orderEmbOfFin rfl).injective
  have h1 : (fun v : Party → ℤ => ((∑ j ∈ S, roundGrid (bits d) (C j) (v j) : ℤ) : Fq)) =
      (fun w : Fin #S → ℤ => ((∑ k, roundGrid (bits d) (C (S.orderEmbOfFin rfl k)) (w k) : ℤ) : Fq)) ∘ (· ∘ S.orderEmbOfFin rfl) := by
    funext v; simp only [comp_apply, sum_enum S]
  rw [coordLaw, h1, ← PMF.map_comp, Lock.each_restrict (NoiseDraw.noise d) inj, shownSum, PMF.map_comp]
  simp only [roundedDraw]
  rw [each_push' (fun _ => NoiseDraw.noise d) (fun k => roundPair (bits d) (C (S.orderEmbOfFin rfl k))), PMF.map_comp]
  rfl
/-- The ideal law modulo q does not see a multiple of q in the centre. -/
theorem idealLaw_shift (d : NoiseDraw) {η : ℕ} (pos : 0 < η) (X : ℝ) (M : ℤ) : idealLaw d η (X + M * q) = idealLaw d η X := by
  have s : NoiseDraw.deviation d * √η ≠ 0 := mul_ne_zero (ne_of_gt (lt_of_lt_of_le (by norm_num) ((Round.two_le_least d).trans
    (Round.table d).1))) (Real.sqrt_ne_zero'.2 (by exact_mod_cast pos))
  simp only [idealLaw, coined, PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun e => ?_)
  have := (Round.modulo q M).2 (NoiseDraw.deviation d * √η) (X + ∑ j, (e j : ℝ) / 2 ^ bits d) s
  rw [show X + M * q + ∑ j, (e j : ℝ) / 2 ^ bits d = X + ∑ j, (e j : ℝ) / 2 ^ bits d + M * q by ring]
  exact this
theorem coord_div (d : NoiseDraw) {S : Finset Party} (hS : S.Nonempty) {C : Party → ℤ} {c : Party → ℝ} {X x : ℝ}
    (hC : ∀ j ∈ S, |(C j : ℝ) - 2 ^ bits d * c j| ≤ 2) (sum : ∑ j ∈ S, c j = X + x) :
    Flood.Div 4096 (coordLaw d S C) (idealLaw d #S X) (cost d #S x) := by
  have mem (k : Fin #S) : S.orderEmbOfFin rfl k ∈ S := S.orderEmbOfFin_mem rfl k
  have m := (Round.mend d #S 1024 (fun k => c (S.orderEmbOfFin rfl k)) (fun k => C (S.orderEmbOfFin rfl k)) X x
    (one_le_card.2 hS) ((card_le_univ S).trans_eq (Fintype.card_fin _)) (by norm_num) (fun k => hC _ (mem k))
    (by rw [← sum_enum S c]; exact sum)).1
  rw [coordLaw_eq, idealLaw]
  exact m.map (by norm_num) _
end Graupel.Luck.Close
