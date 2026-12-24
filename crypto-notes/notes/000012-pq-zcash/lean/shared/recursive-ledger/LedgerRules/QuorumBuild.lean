import LedgerRules.DefaultMemo
import LedgerRules.SpreadQuorum
/-! Build for a quorum t above r: voids up to w cells, the spread between closing and memo. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Au : Auth) (V : Vs W)
/-- more voids, numbered on -/
def Vs.more (ck : W) (i k w : Nat) : List (W × Nat × W) := let c := Vs.cells P i k
  (List.range' (P.C * c - (i + k + 1)) (P.C * (w - c))).map fun a : Nat => (zero o, 0, o.H DomainTagNumber.sco [ck, o.num a, zero o, zero o])
/-- the plan keeps the cells' first coins for the rows -/
def Plan.wide (r : Nat) (bs : Nat → U) (p : Plan W) : Plan W := { p.spread o P r bs with dr.hd.As := p.q.cells.map Cell.z }
/-- the coin names t, r and every bound that a cell can read -/
def PS.Ask.quo (a : PS.Ask W) (n t r : Nat) (bs : Nat → U) : PS.Ask W :=
  { a with z := o.H DomainTagNumber.dig (a.z :: o.num t :: o.num r :: (List.range (t + a.ins.length + a.to.length + n + 1)).map fun k => (val o).n (bs k)) }
def DefaultFormat.buildW (low : W → U) (live : W → Bool) (au vr : W) (x : Nat) (a : PS.Ask W) (os : List U) (t r : Nat) (bs : Nat → U) : Option (Plan W × List (Payee W)) := do
  let a ← DefaultFormat.ask o P V au vr x (a.quo o os.length t r bs) os; let (ck, j, ys, q) ← V.req o P au vr x a
  let p ← ChainCircuits.build o P Au low live (fun y => pakV o au vr y.2) x { q with outs := q.outs ++ Vs.more o P ck a.ins.length a.to.length ((t + r - 1) / r) } a.z [] a.lane
  let p := p.wide o P r bs
  let m ← V.memo o P vr j a.chg (fun i k => o.H DomainTagNumber.sco [ck, o.num i, o.num k]) ys p.q
  guard (m.length ≤ 32768 && V.shape P (p.withMemo m).q.hd && t ≤ r * p.q.cells.length && (V.chk o P ys au vr (p.withMemo m).q).isSome)
  pure (p.withMemo m, ys)
end LedgerRules.ChainCircuits
