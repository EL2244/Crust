import Graupel.Proof.SignTableRun
import Graupel.Proof.TwoSignHalf
import Graupel.Proof.TwoSignPlan
open Common.Hop
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caller Caps Holder Rowed)
export Graupel (SlotField)
end Graupel.Proof.Two.Sign
namespace Graupel.Proof.Two.Sign.Table
export Graupel.Proof.Sign.Table (avg_comm avg_then lazy_call lazy_cells lazy_sample put_ne won)
end Graupel.Proof.Two.Sign.Table
noncomputable section
namespace Graupel.Proof.Two.Sign.Table
open Classical Function Graupel.Proof.Games Common
open Graupel (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable {Q Z S α β : Type} (C : Caps) (E : Engine) (B : Caller E)

def table (rows : Holder → PMF (Rowed E)) : ℝ≥0∞ := avg (unif Key) fun rho => avg (unif Key) fun seed => avg (unif Mat) fun A =>
  avg (holder E rho A) fun k => avg (rows k) (won C E B rho seed A k)
theorem table_bind (p : PMF S) (rows : S → Holder → PMF (Rowed E)) :
    table C E B (fun k => p.bind (rows · k)) = avg p fun s => table C E B (rows s) := by
  simp only [table, avg_then, avg_comm p]
theorem table_le_one (rows : Holder → PMF (Rowed E)) : table C E B rows ≤ 1 := by
  have one {γ : Type} (p : PMF γ) {F : γ → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : avg p F ≤ 1 :=
    (avg_le_avg fun a _ => h a).trans (avg_const p 1).le
  exact one _ fun _ => one _ fun _ => one _ fun _ => one _ fun _ => one _ fun _ => PMF.coe_le_one _ _

def rowed (b b' : Bool) (k : Holder) : PMF (Rowed E) := E.sub.secret.bind fun x' => E.main.secret.bind fun x =>
  (E.main.drawn b x (E.pay x k.s k.γ)).bind fun r => (E.sub.drawn b' x' (E.fed x k x')).map (E.key x, r, ·)
theorem drawn_fed (b : Bool) (x : E.main.Sec) (k : Holder) (x' : E.sub.Sec) : E.sub.drawn b x' (E.fed x k x') =
    (E.sub.drawn b x' (E.feed x k.s.1 + E.plain k.D)).map fun y => (y.1 + E.moved k.D, y.2) := by
  cases b
  exacts [(drawn_uniform ..).symm, (drawn_moved ..).symm]
theorem sign_eq : (sign C E).chance B = (table C E B (rowed E true true)).toReal := by
  rw [sign, chance_on, play, bind_map_left, start]
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind, lazy_sample, table]
  refine congrArg _ (congrArg _ (funext fun rho => congrArg _ (funext fun seed => ?_)))
  rw [lazy_call _ _ _ rfl]
  refine congrArg _ (funext fun A => ?_)
  rw [lazy_call _ _ _ (by simp [put_ne])]
  refine Eq.trans (b := avg (unif E.main.R) fun a => avg (unif E.sub.R) fun a' => avg (holder E rho A) fun k =>
    avg E.main.secret fun x => avg E.sub.secret fun x' => avg (E.main.body a x (E.pay x k.s k.γ)) fun b =>
      avg (E.sub.body a' x' (E.fed x k x')) fun b' => won C E B rho seed A k (E.key x, (a, b), a', b'))
    (congrArg _ (funext fun a => ?_)) ?_
  · rw [lazy_call _ _ _ (by simp [put_ne])]
    refine congrArg _ (funext fun a' => ?_)
    simp only [lazy_sample, won, ← lazy_cells]
    rfl
  · simp only [rowed, Rows.drawn, if_true, avg_then, avg_map, comp_def]
    simp only [avg_comm (unif E.sub.R), avg_comm (unif E.main.R) (holder E rho A),
      avg_comm (unif E.main.R) E.main.secret, avg_comm (unif E.main.R) E.sub.secret, avg_comm E.main.secret E.sub.secret]
end Graupel.Proof.Two.Sign.Table
