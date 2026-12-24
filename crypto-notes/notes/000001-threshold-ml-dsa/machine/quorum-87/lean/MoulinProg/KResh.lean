import MoulinProg.KReshC
/-! Contracts: the parts of a resharing. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {R : Par} {i : Place} {o : Ops} {rid : Y} {v : View} {key : E2E.Vec} {hd px a ks d inp ix res : Vec} {s : Val → FP}
  (hO : Tied O o) (hr : R.kind = .reshare) (hh : HdrK R i hd px a) (hk : Keys o R i rid v.s key hd ks) (hd' : IsD R d)
theorem entry_spec {x y : Vec} {f : Nat → FP} {g : Nat → Fq} {t : Nat} (ba : Bnd a 256) (sa : a.size < 2 ^ 40) (hx : IsP x 16 f) (hy : IsQ y 32 g)
    (h1 : res.size = 4) (ht : 8192 ≤ t ∧ t + 232 ≤ a.size) : j_entry.Does O [t] [a, res, x, y] fun _ out =>
      Only a (out 0) [(0, 168), (t + 64, t + 232)] ∧ Has (out 0) 0 (body ⟨tab 16 f, tab 32 g⟩) ∧ Has (out 0) (t + 64) (body ⟨tab 16 f, tab 32 g⟩) ∧
      (out 1).size = 4 ∧ rd (out 1) 1 = 232 ∧ rd (out 1) 2 = 16 ∧ rd (out 1) 3 = 32 := Resh.entry_aux O ba sa hx hy h1 ht
include hO hr hh hk hd'
theorem resh4_spec {tr : List Reply} {t : Nat} (hi : i ∈ R.S) (h2 : tr.length = 2) (hS : Shares R i (R.shP v i tr) (R.shQ v i tr) a)
    (ht : word hd 288 ≤ t ∧ t ≤ word hd 288 + 40064) : j_resh4.Does O [t] [a, hd, ks, d] fun _ out =>
      Only a (out 0) [(t, t + 23400)] ∧ Has (out 0) t (body (R.sendR v key i tr).sum) ∧ (body (R.sendR v key i tr).sum).length = 23400 :=
  Resh.resh4_aux O hO hr hh hk hd' hi h2 hS ht
theorem resh6_spec {tr : List Reply} {x : Reply} {y : Got} {rc t : Nat} (h3 : tr.length = 3) (hS : Shares R i (R.shP v i tr) (R.shQ v i tr) a)
    (hl : Located (runPlan R i 3 rc) y inp ix) (he : x.com.ents = y.1.x.com.ents) (h1 : res.size = 4) (ht : word hd 288 ≤ t ∧ t ≤ word hd 288 + 40000) :
    j_resh6.Does O [t] [px, a, res, hd, ks, inp, ix, d] fun r out => r = bit (R.testR (tr.map (·.com)) x.com) ∧
      Only px (out 0) [(292896, 293280)] ∧ Only a (out 1) [(0, 168), (t + 64, t + 232)] ∧
      (out 2).size = 4 ∧ rd (out 2) 1 = 232 ∧ rd (out 2) 2 = 16 ∧ rd (out 2) 3 = 32 ∧ (r = 1 →
        W8 (out 0) 292896 16 (XP'.coord (R.coinP' x.com)) ∧ Wd 8 (out 0) 293024 32 (MM.XQ'.coord (R.coinQ' x.com)) ∧
        let e := (R.sendR v key i (tr ++ [x])).ent; e.Len (16, 32) ∧ Has (out 1) 0 (body e) ∧ Has (out 1) (t + 64) (body e)) :=
  Resh.resh6_aux O hr hh hk hd' h3 hS hl he h1 ht
omit hO hk hd' in
theorem resh7_spec {cs : List Common} {c : Common} {y : Got} {rc : Nat} (h4 : cs.length = 4) (hI : InvR R cs 4 px)
    (hl : Located (runPlan R i 4 rc) y inp ix) (he : c.ents = y.1.x.com.ents) :
    j_resh7.Does O [] [px, hd, inp, ix] fun r _ => r = bit (R.testR cs c) := Resh.resh7_aux O hr hh h4 hI hl he
end Threshold.JPf
