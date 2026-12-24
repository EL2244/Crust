import LedgerRules.EitherOrderShift
/-! Profile W, own form: nothing is proved after the press. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist)
def isOwn : Step α β γ → Bool | .own .. => true | _ => false
def FactW.kept : FactW W → Bool | .k (.s _) => false | _ => true
/-- Either order: rows ride, 32 B a cell are kept, and nothing is proved after the press: no strip, a pack claims V, L and the rows.
    The device's request also names the key and theta of the row it signs. -/
def coreO (low : W → U) (ar : List (Blk W) → Arch W (Hs.S W)) (full : Bool) : Core W := let c := coreKw o P Hs low ar full
  { coreKw o P Hs low ar full with
    SReq := SReq W × List W, docSReq := fun q => .cons (dSReq q.1) (.ws q.2), sign := fun sd q => c.sign sd q.1
    sreq := fun p _ => (p.q, p.au :: (p.q.cells.take 1).map fun c => o.H DomainTagNumber.co [p.tmp, c.z])
    prove := fun ks d ch p ss hs fee dp co => (c.prove ks d ch p ss hs fee dp co).map fun r =>
      (r.1, r.2.1.filter isOwn, r.2.2)
    claims := fun k => ((c.claims k).1.filter FactW.kept, []) }
def nodeO (P : Par) (Hs : Hist) (full : Bool) : Design := fun _ _ o => coreO o P Hs (fun _ => 0) (arch o P Hs) full
end LedgerRules.ChainCircuits
