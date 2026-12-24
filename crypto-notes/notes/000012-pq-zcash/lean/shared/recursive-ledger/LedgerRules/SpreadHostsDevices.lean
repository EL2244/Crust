import LedgerRules.SpreadQuorum
import LedgerRules.StaticMemo
import LedgerRules.Press
/-! Hosts and devices of wide accounts. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth) (r d : Nat)
/-- bounds for the signers s who said yes (no press): the last place of each cell -/
def tight (s : Nat → Nat) (k : Nat) : U := .ofNat (s (k * r + (r - 1)))
/-- actions that give r c >= t -/
def wideN (t : Nat) : Nat := P.C * ((t - 1) / r) + 1
/-- Build with the static memo: bind the bounds, pad with own notes of value 0, close, spread, memo. Out: the plan before spread (for S), the plan, payees. -/
def PS.buildW (X : PS W) (full : Bool) (low : W → U) (live : W → Bool) (au vr : W) (x t : Nat) (bs : Nat → U) (a : PS.Ask W) : Option (Plan W × Plan W × List (Payee W)) := do
  let z := o.H DomainTagNumber.dig (a.z :: o.num t :: o.num r :: (List.range t).map fun k => (val o).n (bs k))
  let pad := (List.range (wideN P r t - (a.ins.length + a.to.length + (!P.own).toNat))).map fun i : Nat =>
    (X.self o P au vr (o.H DomainTagNumber.sco [z, o.num i]), (0 : U), List.replicate X.t (zero o))
  let a := { a with z, to := a.to ++ pad }
  let (ck, j, ys, q) ← X.req o P full au vr x a
  let p ← ChainCircuits.build o P Au low live (fun a => pakV o au vr a.2) x q z [] a.lane
  let s := p.spread o P r bs
  let m ← X.memo o P full vr j a.chg (fun i k => o.H DomainTagNumber.sco [ck, o.num i, o.num k]) ys s.q
  guard (m.length ≤ 32768 && t ≤ p.q.cells.length * r && p.q.tau.isNone && (X.chk o P ys au vr (s.withMemo m).q).isSome)
  pure (p, s.withMemo m, ys)
/-- Prove: as for the plain S, with the rows of each cell -/
def proveW (a : Arch W X) (nk : Nat → W) (p0 p : Plan W) (Q : Quo W) (s : Nat → Nat) (bs : Nat → U) (fee n : Nat) : Option (Pack W × List (Stp W)) :=
  (prove o P Hs a nk p [] fee n).map fun y => (y.1, y.2.map fun
    | .own (.s x) (.s w) => .own (.s x) (.s { w with auth := p0.rowsAt o P r d Q s bs x.k.toNat }) | e => e)
/-- Enrol: wide only if the newest row of the device's table has the rule (sp) -/
def enrolW (sd : W) (KL : W → W × W) (sp : Bool) (lz : W → Roster W → Bool) (R : Roster W) := enrolN o P d sd KL (if sp then 2 ^ d else r) lz R
/-- Press: the plain one, but none that no S can use -/
def pressW (sd : W) (R : Reads W) (chk : W → W → SReq W → Option (List (Shown W))) (c : Card W) (en : W) (ln : Option Nat) (own : Bool) (q : SReq W) (x : Option R.Sec) :=
  (pressL o P d sd R chk c en ln own q x).filter fun _ => q.tau.isSome || c.fits r q
end LedgerRules.ChainCircuits
