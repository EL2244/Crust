import MoulinProg.KRoundB
import MoulinProg.KRoundC
import MoulinProg.KDraw
/-! The contract of rounding. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {R : Par} {i : Place} {o : Ops} {rid : Y} {v : View} {key : E2E.Vec} {a hd ks salt : Vec}
theorem rounding_spec (hO : Tied O o) (hb : R.kind = .batch) (ok : R.Ok) (hh : Params R i hd) (hk : Keys o R i rid v.s key hd ks) (hi : i ∈ R.D)
    (hs : Octs 64 salt.toList) (hdi : Dithers o R i rid ks v.blk (.salt salt.toList)) (ba : Bnd a 256) (sa : a.size < 2 ^ 40)
    {ox oy ot np t : Nat} {s : Val → FP} {u : Nat → Fq} (hn : np = nPairs R) (hn' : np ≤ 64) (hx : W8 a ox (2048 * np) fun n => s (.inr n))
    (hy : W4 a oy (2048 * np) u) (h1 : ox + 16384 * np ≤ ot ∧ oy + 8192 * np ≤ ot) (h2 : ot + 16384 * np ≤ t) (h3 : t + 6144 * np ≤ a.size) :
    j_rounding.Does O [ox, oy, ot, np, t] [a, hd, ks, salt] fun _ out => Only a (out 0) [(ot, ot + 16384 * np), (t, t + 6144 * np)] ∧
      Has (out 0) t (encQ (tab (2048 * np) fun n => R.rounded v i s n - R.wt ptQ i * u n + padAt v.s.q .round R.D i n)) :=
  KR.rounding O hO hb ok hh hk hi hs hdi ba sa hn hn' hx hy h1 h2 h3
end Threshold.JPf
