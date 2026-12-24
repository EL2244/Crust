import MoulinProg.KStepGG
/-! Contracts: the replies 1 to 14 of a key generation. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {R : Par} {i : Place} {o : Ops} {rid : Y} {v : View} {key : E2E.Vec} {k : Key} {hd px a ks d inp ix res : Vec} {s : Val → FP}
  {cs : List Common} (hO : Tied O o) (kb : KB R) (hh : HdrK R i hd px a) (hk : Keys o R i rid v.s key hd ks) (hd' : IsD R d)
variable {tr : List Reply} {y : Got} {rc t : Nat} {c : Common} {ok : Place → Bool} (hs : StepIn o R i rid v tr y rc c cs hd inp ix res t)
include hO kb hh hk hd' hs
variable (h1 : 1 ≤ tr.length) (hr : tr.length < R.k) (hS : Shares R i (R.shP v i tr) (R.shQ v i tr) a)
  (hI : InvK o R i k (R.shP v i tr) (R.shQ v i tr) cs tr.length px a)
include h1 hr hS hI
theorem keyStep_spec (hg : R.kind = .keygen) : j_keyStep.Does O [t] [px, a, res, hd, ks, inp, d] fun r out =>
      StepOut o R i v key k tr ⟨c, { y.1.x.prv with ok := ok }⟩ cs hd px a ks t r (out 0) (out 1) (out 2) :=
  keyStep_aux O hO kb hh hk hd' hs h1 hr hS hI hg
end Threshold.JPf
