import LedgerRules.CoreGame
/-! The pool part of the one device, in the games' syntax: sign, on whole, balanced requests with nothing unshown. Card, memo, lane and pages lie outside the games. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par)
def SReq.one (q : SReq W) : Bool := q.lo == 0 && q.hi == q.hd.As.length && q.net o P == toInt q.hd.vbal && (q.display o P).rest == 0
def signD (sd : W) (q : SReq W) := (sign o P box (fun _ => SReq.plain) sd q).filter fun _ => q.one o P
end LedgerRules.ChainCircuits
