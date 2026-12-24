import Model.Lighter.AsFin
/-! The bound on the grid. -/
namespace Lighter.Row
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
theorem on_grid {R : Row} {C : Num} (h1 : R.p1.Ok R.L) (h2 : R.p2.Ok R.L) (hC : C.Fits) (hc : C.Cuts) (P1 : R.Poly1 C) (P2 : R.Poly2 C)
    {ν : Sh} {p : Nat → ℝ} {A A' : Acc} {ok : Nat → XI → Prop} (T : R.Test C ν p A A' ok) :
    Ev (R.OnGrid ν p A (ofRat C.del) fun e => ofRat (C.rho e)) := As.on_grid' h1 h2 T hC hc P1 P2
end Lighter.Row
