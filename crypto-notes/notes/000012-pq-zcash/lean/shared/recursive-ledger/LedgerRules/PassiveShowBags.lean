import LedgerRules.ShowBags
import LedgerRules.BuiltSlotDials
import LedgerRules.PassiveSimInterface
/-! Show + Cov => DP: what the other parts owe (Br: one world; BrP: one closed plan); the bags and XM (matched items) are in ShowBags. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim.QuadFileSlot
open LedgerRules.BuiltQuadSlot
variable [Dm]
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.TallyMatch LedgerRules.Criterion

variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat}
/-- the closed plan x, named q, is run q.me of the world c.X -/
structure BrP (c : Cx) (q : AllowedLeakage.Plan) (x : PlanRec (cD lt P two Kc)) : Prop where
  run : c.X.run q.me ∧ c.X.hf q.me = true ∧ c.X.own q.me = x.p ∧ c.X.rs q.me = some q.me ∧ q.f = q.me
  laid : Laid P lt c.X q.me x.plan.dr.x1 (0 - x.plan.q.hd.vbal) (x.plan.q.hd.coin == 0) x.plan
  solo : Solo P lt c.X q.me x.plan
  nw : x.plan.nw = true ∧ cu0 lt x.plan = (x.plan.q.hd.coin != 0)
  hd : let h := x.plan.q.hd; h.vbal = ofInt q.pub ∧ h.coin = q.ext.coin ∧ h.till = .ofNat q.ext.till ∧ h.branch = P.branch ∧ h.lane = n2 0 0 ∧
    h.memo = (List.range q.len).map (.coin (6 * q.memo + 1))
  dr : let d := x.plan.dr; d.hd = { x.plan.q.hd with As := [], memo := [] } ∧ d.acts = [] ∧ d.ck = n2 0 0 ∧ d.au = x.plan.au ∧ d.rc = none ∧
    d.chg = c.X.pkw (c.X.pl q.me).chg ∧ d.w = uu (c.X.pl q.me).cap ∧ d.cap = uu (c.X.kc q.me)
  wire : q.ord.length = c.X.n q.me ∧ ∀ t, t < c.X.n q.me → q.acts[q.ord.getD t 0]? = some (c.orig q.me t)
structure Br (c : Cx) (w : World (cD lt P two Kc)) (s : CoreLeakView.S) (τ : List Nat) : Prop where
  nm : ∀ n m, NM w s n m → c.X.sc n ∧ c.X.kn n = m
  cl : ∀ r x, QuadFileSlot.Cl w r x → BrP c (s.t.plan r).q x
  rx : ∀ v t, τ[v]? = some t → c.rx v = t
end LedgerRules.Priv.DeliverySim.QuadFileSlot
