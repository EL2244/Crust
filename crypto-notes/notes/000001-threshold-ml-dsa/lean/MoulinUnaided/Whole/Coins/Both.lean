import MoulinUnaided.Whole.Coins.Setting
import MoulinUnaided.Whole.Coins.Source
/-! # Two hops on the draws of a game

This module pairs two settings and defines caps and a bound on the chance for both hops together. The first setting
applies to a game `Γ`. The second applies to the hashed game of the first setting, in which the calls of `Γ` that `o` does not mark
are counted. From a machine of the second setting, the module builds an adversary against `Γ`. The module contains no
ideal functionality. -/
noncomputable section
namespace MoulinUnaided.Whole.Draws
open Classical Common Shared.Gauss
variable {I Q α : Type} {R : Q → Type}
/-- A pair of settings. `S` is a setting for the game `Γ`. `T` is a setting for the hashed game of `S`, in which the
calls of `Γ` that `o` does not mark are counted. -/
structure Hops (Γ : Game I R α) (o : Q → Bool) where
  (S : Setting Γ) (T : Setting (counted (S.m.hashed S.K S.read) (marked o)))
variable {Γ : Game I R α} {o : Q → Bool} (W : Hops Γ o)
/-- The adversary against `Γ` built from the machine `F` of the second setting. It runs the second setting's adversary for
`F` through `apartG` with the `B` and `K` of the first setting. -/
def Hops.behind (F : W.T.Machine) : I → Prog Q R α := (apartG I α W.S.B R W.S.K).run (W.T.behind F)
/-- The caps for the machine `F`. In the first setting, `δ` is nonnegative, the reading `read` holds with `δ`, and the
index type `ι` has at most 2^100 elements. The second setting's caps hold for `F` under the marking by `o`. -/
def Hops.Capped (F : W.T.Machine) : Prop :=
  0 ≤ W.S.δ ∧ Reads W.S.read W.S.δ ∧ Fintype.card W.S.ι ≤ 2 ^ 100 ∧ W.T.Capped (marked o) F
def Hops.Under (F : W.T.Machine) (c y : ℝ) : Prop := W.T.Under F c (y + Fintype.card W.S.ι * W.S.K * W.S.δ)
end MoulinUnaided.Whole.Draws
