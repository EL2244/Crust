import Quant.Model
/-! Closed algorithms: all classical queries go to the oracle. -/
namespace Skel.Q
open Skel Skel.Prog

section closed
variable {X Y α : Type} [DecidableEq X] {R : Reg X Y}
/-- The chance that a closed algorithm ends with true, from the table τ. -/
noncomputable def val (uY : List Y) (τ : Table X Y) (G : QP R X Y Bool) : Rat := ((G.den id).run (lazy uY) τ).Pr (·.1)
/-- The weight of the payoff g on the table h, from the state v, which is not normalised. -/
def ev (h : X → Y) (g : α → Rat) : QP R X Y α → R.V → Rat
  | .ret x, v => R.nrm v * g x
  | .ask x k, v => ev h g (k (h x)) v
  | .coin d k, v => d.E fun b => ev h g (k b) v
  | .meas I k, v => lsum I.l fun o => ev h g (k o) (R.app (I.M o) v)
  | .qry ov k, v => ev h g k (R.orc (over ov h) v)
/-- Uniform tables on the points zs. -/
def tabs (uY : List Y) (y0 : Y) (zs : List X) : Dist (X → Y) := prodF (fun _ => Dist.unif uY) (fun _ => y0) zs
def Cov (zs : List X) : QP R X Y α → Prop
  | .ret _ => True
  | .ask x k => x ∈ zs ∧ ∀ y, Cov zs (k y)
  | .coin d k => ∀ b, d.Supp b → Cov zs (k b)
  | .meas I k => ∀ o ∈ I.l, Cov zs (k o)
  | .qry _ k => Cov zs k
end closed

structure Full {Y : Type} (uY : List Y) : Prop where
  nodup : uY.Nodup
  all : ∀ y, y ∈ uY

end Skel.Q
