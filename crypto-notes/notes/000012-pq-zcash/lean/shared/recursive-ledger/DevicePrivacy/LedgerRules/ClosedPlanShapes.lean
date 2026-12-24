import DevicePrivacy.LedgerRules.PlainRunWords
import LedgerRules.SafeRun
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Term shapes of closed plans; the worlds around event k of a play. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits
abbrev hT (t : Nat) (xs : List Term) : Term := .h t (.ofList xs)
abbrev nT (i : Nat) : Term := .num (limbs (.ofNat i) 0 0 0 : Nat)
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} (p : KP P two R accts roles)
/-- plan r of party q, born in event k (step k + 1), with nin inputs and wire order ord -/
structure Shape (r q : Nat) (pl : Plan Term) (k : Nat) (ck dg rho : Term) (nin : Nat) (ord : List Nat) : Prop where
  born : ∃ tip ins outs pub cap chg len ext hk, p.x[k]? = some (.plan r q tip ins outs pub cap chg r len ext hk 0 true) ∧ ins.length = nin ∧
    PlanIs p r q pl ins outs pub cap chg len ext hk ord
  key : ∃ vw, ck = hT DomainTagNumber.ck [hT DomainTagNumber.key [hT DomainTagNumber.key [.seed q, .num 4, .num 0], .num 3, .num 0], .coin (3 * (k + 1)) 0, vw]
  out : ∀ (t i : Nat) (a : Act Term) (j : Nat), ord[t]? = some (nin + i) → (wired pl)[t]? = some (a, j) →
    a.nt.psi = hT DomainTagNumber.pad [rho, hT DomainTagNumber.co [ck, nT (4 * i + 2)]] ∧ a.nt.rcm = hT DomainTagNumber.rcm [.coin (3 * (k + 1)) (2 * i + 1), a.nt.psi]
  A : ∀ (j : Nat) a, pl.q.hd.As[j]? = some a → ∃ rg os rest, a = hT DomainTagNumber.A [hT DomainTagNumber.rk (hT DomainTagNumber.al [hT DomainTagNumber.co [ck, dg, nT (8 * j + 5)], rg] :: os), rest]
  chg : ∀ n, pl.q.chg (symOps p.lt) P = some n → n.rcm = hT DomainTagNumber.co [ck, dg, nT 0]
  small : ord.length < 2 ^ 16 ∧ pl.q.hd.As.length ≤ ord.length
def Shapes : Prop := ∀ r q pl, Shut p r q pl → ∃ k ck dg rho nin ord, Shape p r q pl k ck dg rho nin ord

/-- u before event k, v after it -/
structure At (k : Nat) (u : World (designQ P two R Term (symOps p.lt))) (m : Move (designQ P two R Term (symOps p.lt)))
    (v : World (designQ P two R Term (symOps p.lt))) (e : Ev) : Prop where
  pre : run (env p) (World.start _) (p.ms.take k) = some u
  mv : p.ms[k]? = some m
  step : step (env p) u m = some v
  rest : run (env p) v (p.ms.drop (k + 1)) = some p.w
  ev : p.x[k]? = some e ∧ v.ev = e :: u.ev ∧ u.ev.reverse = p.x.take k
  view : v.view = ent p k :: u.view ∧ u.view.reverse = p.w.view.reverse.take k
  t : u.t = k + 1
  le : Le u v ∧ Le v p.w
end DevicePrivacy.LedgerRules.Criterion
