import LedgerRules.CoFundingShares
import LedgerRules.JointAuthorityPlain
/-! The screen of signF read as a display of the joint clause, with fee f as mined, as in dispJ. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par)
def svF (n : Note W) : W × Nat := (n.cm o, n.v.toNat)
def FReq.disp (F : FReq W) (p f : Nat) : JointAuthority.Disp W := let D := F.q.display o P; let t := if D.chg.isSome then none else F.tlNote o
  { party := p, ins := D.ins.map (svF o), outs := D.outs.map (svF o), conds := D.conds.map (svF o), rest := D.rest, net := D.net - sumV t.toList, pub := D.pub
    cap := (F.fees.head?.map (·.2.2.2.toNat)).getD 0, chg := (D.chg <|> t).map fun n => ((atFee n f).cm o, n.v.toNat)
    pays := (.fee, (F.tail o P).1.toNat) :: (.withdraw, (F.tail o P).2.toNat) :: (F.pays o P).map fun y => (.out (y.1.cm o), y.2.toNat) }
end LedgerRules.ChainCircuits
