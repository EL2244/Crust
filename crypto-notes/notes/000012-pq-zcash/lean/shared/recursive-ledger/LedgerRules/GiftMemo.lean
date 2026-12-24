import LedgerRules.CoFundingShares
import LedgerRules.EntryPerCellMemo
/-! Gifts under the default memo (stock or diversified KEM): the giver recomputes the holder's entry from its coin m, all but the two words under ovk. -/
namespace LedgerRules.ChainCircuits.Vs
open PS
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (V : Vs W)
def fix (m : W) : Vs W := match V with | .inl X => .inl { X with enc := fun ek _ => X.enc ek m } | .inr X => .inr { X with mu := fun _ => X.mu m }
def cut (e : List W) : List W := (e.set 2 (zero o)).set 4 (zero o)
def gift (gs : List (Payee W × W)) (h : Hd W) (es : List (List W)) (c : Cond W) : Option (Shown W) := do
  let y ← gs.find? (V.s.fits o c.nt ·.1); let p := c.j * P.C + c.i; let z := zero o
  let e := (V.fix y.2).entry o (V.s.key o z 1 0) h y.1 c.nt p
  guard (!y.1.own && (P.off (.slot 90) || (es.map (cut o)).contains (cut o e)))
  (V.fix y.2).line o P [y.1] z z h [e] (c.nt, p)
/-- A share of the cap is a payment to the note's owner if the fee stays low: it shows the fingerprint of a public address with that key -/
def refund (as : List (Adr W)) (F : FReq W) (pk : W) : Option (Shown W) := if P.off (.slot 43) || (F.tail o P).1 == 0 then some ⟨zero o, zero o, true, false⟩ else
  (as.find? fun a => a.pk == pk && V.s.has a.j).map fun a => ⟨V.s.fp o a, zero o, true, false⟩
def chkF (ys : List (Payee W)) (gs : List (Payee W × W)) (au vr : W) (F : FReq W) : Option (List (Shown W)) := do
  let m ← V.s.parse o F.q.hd.memo
  pure ((← V.chk o P ys au vr F.q) ++ (← F.q.conds.mapM (V.gift o P gs F.q.hd m.2)) ++ (← F.tl.toList.mapM fun t => V.refund o P (gs.map (·.1.a)) F t.2.2.1))
end LedgerRules.ChainCircuits.Vs
