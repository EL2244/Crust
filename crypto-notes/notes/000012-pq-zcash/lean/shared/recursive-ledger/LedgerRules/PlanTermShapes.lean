import LedgerRules.HonestShownWords
/-! Term shapes of closed plans, each born in some event k of a play. -/
namespace LedgerRules.Criterion.PlanWorlds.ReadBack
open LedgerRules.Own
open LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} (p : KP P Hs accts roles)
/-- plan r of party q, born in event k (step k + 1), with nin inputs and wire order ord -/
structure Shape (r q : Nat) (pl : Plan Term) (k : Nat) (ck dg rho : Term) (nin : Nat) (ord : List Nat) : Prop where
  born : ∃ tip ins outs pub cap chg len ext hk, (∃ o c h, p.x[k]? = some (.plan r q tip ins o pub c chg r len ext h 0 true)) ∧ ins.length = nin ∧
    PlanIs p r q pl ins outs pub cap chg len ext hk ord
  key : ∃ vw, ck = hT DomainTagNumber.ck [hT DomainTagNumber.key [hT DomainTagNumber.key [.seed q, .num 4, .num 0], .num 3, .num 0], .coin (3 * (k + 1)) 0, vw]
  out : ∀ (t i : Nat) (a : Act Term) (j : Nat), ord[t]? = some (nin + i) → (wired pl)[t]? = some (a, j) →
    ∃ u < 2 ^ 16, rn P p.x r u = i ∧ a.nt.psi = hT DomainTagNumber.pad [rho, hT DomainTagNumber.co [ck, nT (4 * u + 2)]] ∧ a.nt.rcm = hT DomainTagNumber.rcm [.coin (3 * (k + 1)) (2 * u + 1), a.nt.psi]
  A : ∀ (j : Nat) a, pl.q.hd.As[j]? = some a → ∃ rg os rest, a = hT DomainTagNumber.A [hT DomainTagNumber.rk (hT DomainTagNumber.al [hT DomainTagNumber.co [ck, dg, nT (8 * j + 5)], rg] :: os), rest]
  chg : ∀ n, pl.q.chg (symOps p.lt) P = some n → n.rcm = hT DomainTagNumber.co [ck, dg, nT 0]
  small : ord.length < 2 ^ 16 ∧ pl.q.hd.As.length ≤ ord.length
def Shapes : Prop := ∀ r q pl, Shut p r q pl → ∃ k ck dg rho nin ord, Shape p r q pl k ck dg rho nin ord

end LedgerRules.Criterion.PlanWorlds.ReadBack
