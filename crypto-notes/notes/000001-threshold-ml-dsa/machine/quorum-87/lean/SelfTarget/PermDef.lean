import SelfTarget.RedDef
import SelfTarget.InjDef
/-! Laws near that of a uniform injection of the keys into the slots. -/
namespace Threshold.Target
open Skel Classical Quant
open Cnt (Key)

structure Mixes {J : Type} [MM.FinT J] [Nonempty J] (D : Dist (Maps J)) (F : Rat) : Prop where
  one : ∀ m, D.Supp m → Inverse m.1 m.2
  near : Close (1 / 2 ^ 528) (inj Classical.ofNonempty (MM.univ Key) (MM.univ (Slot J))) (D.map (·.1))
  room : MM.card Key ≤ MM.card (Slot J)
  size : (MM.card (Slot J) : Rat) ≤ F * MM.card Key
end Threshold.Target
