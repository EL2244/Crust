import Graupel.Adaptive.Keygen.Proof.Wire.Plan
import Graupel.Keygen.Links.Proof.Starts
/-! # Real messages under adaptive corruption: the values that are drawn before the run have the right laws -/
set_option synthInstance.maxSize 1024
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire
open Classical Finset Function Common Common.Threshold
open Common.Channels (win)
open Graupel.Keygen.Whole (Point follows)
open Graupel.Keygen.Links (Lines Coins MaskTape ErrorTape)
open Graupel.Keygen.Links.Tapes (even unif_eq mean_prod Even mean_draw)
open scoped ENNReal
namespace Drawn
local instance : Finite Coins := inferInstance
local instance : Finite Lines := inferInstance
local instance : Finite Point := inferInstance
local instance : Finite MaskTape := inferInstance
local instance : Finite ErrorTape := inferInstance
/-- The draws of the layer, the true values and the two unread parts, as one tuple. -/
abbrev All := (Party → Point) × (Party → Lines) × (Party × Party → Lines) × (Party × Party → Lines) × (Party → Coins) ×
  MaskTape × ErrorTape × (Party → Point) × (Party × Party → Key) × Coins × Coins
/-- The parts that hold the classes, and the others. -/
def apart : All ≃ Early × (Party → Point) × MaskTape × ErrorTape × (Party → Point) × (Party × Party → Key) where
  toFun := fun (s, d, x, n, c, m, e, y, K, a, b) => (fun
    | .masks => a | .errors => b | .coin i => c i | .dealt j => d j | .hidden p => x p | .named p => n p, s, m, e, y, K)
  invFun := fun (v, s, m, e, y, K) => (s, fun j => v (.dealt j), fun p => v (.hidden p), fun p => v (.named p), fun i => v (.coin i),
    m, e, y, K, v .masks, v .errors)
  left_inv _ := rfl
  right_inv := fun (v, _) => Prod.ext (funext fun n => by cases n <;> rfl) rfl
variable (T N : ℕ) (h : Party)
/-- The true values change places with the parts that they replace. -/
def swap : All → All := fun (s, d, x, n, c, m, e, y, K, a, b) =>
  (fun j => if j ∈ follows T N h then s j else (d j).2.1, fun j => ((d j).1, if j ∈ follows T N h then y j else s j, (d j).2.2),
    fun p => ((x p).1, (x p).2.1, if p.1 = p.2 then (x p).2.2 else K p), n, fun i => ((c i).1, (c i).2.1, (c i).2.2.1, K (i, i)),
    a.1, b.2.1, fun j => if j ∈ follows T N h then (d j).2.1 else y j, fun p => if p.1 = p.2 then (c p.1).2.2.2 else (x p).2.2,
    (m, a.2), (b.1, e, b.2.2))
theorem swap_swap : Involutive (swap T N h) := fun (s, d, x, n, c, m, e, y, K, a, b) => by
  simp only [swap, Prod.mk.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext j
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · rw [if_pos trivial]
  · split_ifs <;> rfl
  · split_ifs with u
    exacts [congrArg K (Prod.ext rfl u), rfl]
theorem early (φ : Early → ℝ≥0∞) : mean (unif Early) φ = mean Spare.law fun e => mean Stand.law fun P =>
    mean (unif Coins) fun a => mean (unif Coins) fun b => φ (values T N h e P a b) := by
  rw [unif_eq, ← (Even.fst.comp ((Even.equiv apart).comp (Even.equiv (swap_swap T N h).toPerm))) φ]
  simp only [Spare.law, Stand.law, mean_bind', mean_pure', unif_eq]
  iterate 10 refine (mean_prod _).trans (congrArg _ (funext fun _ => ?_))
  exact congrArg _ (funext fun _ => congrArg φ (funext fun n => by cases n <;> rfl))
end Drawn
theorem starts : Starts := by
  refine ⟨Drawn.early, fun Λ T N h loads E F c whole A _ => ?_⟩
  dsimp only
  rw [Keygen.Whole.Host.chance, Env.ofReal_pr, Env.law_true, mean_comm]
  refine Eq.symm ((mean_pure ..).trans ((Plays.mean_solo ..).trans ?_))
  simp only [Plays.Lone.law, Stand.law, mean_bind', mean_pure']
  rw [← mean_draw]
  iterate 4 refine congrArg _ (funext fun _ => ?_)
  refine (mean_lawWith_seq ..).trans ((mean_bind ..).trans (congrArg _ (funext fun e => ?_)))
  refine Eq.trans ?_ (mean_lawWith_seq ..).symm
  exact (congrArg (fun p => mean (lawWith (ro dist) p _) _) (serve_map ..)).trans (mean_lawWith_map ..)
end Graupel.Adaptive.Keygen.Wire
