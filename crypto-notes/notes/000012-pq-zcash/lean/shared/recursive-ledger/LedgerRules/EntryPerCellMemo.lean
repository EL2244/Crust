import LedgerRules.DiversifiedKemMemo
/-! One entry a cell, on the stock or the diversified KEM: a range fills its cells with void outputs (key 0, value 0; no entry, no line on the screen) and has one entry
    a cell, so memo length is a function of n. Unfolded layout. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Au : Auth) (V : Vs W)
namespace Vs
open PS
def entry (ovk : W) (h : Hd W) (y : Payee W) (n : Note W) (p : Nat) : List W :=
  match V with | .inl X => X.entry o ovk y n p | .inr X => X.entry o ovk (X.lab o h) y n p
def line (ys : List (Payee W)) (au vr : W) (h : Hd W) (es : List (List W)) (x : Note W × Nat) : Option (Shown W) :=
  match V with | .inl X => X.line o P ys au vr es x | .inr X => X.line o P ys au vr (X.lab o h) es x
def filler (co : Nat → W) : List W := match V with | .inl X => X.filler co | .inr X => X.filler co
def void (n : Note W) : Bool := (P.off (.slot 101) || n.v == 0) && (P.off (.slot 102) || n.pk == zero o)
/-- line shown for a void output: fingerprint 0, value 0; the screen skips it -/
def blank : Shown W := ⟨zero o, zero o, true, false⟩
def chk (ys : List (Payee W)) (au vr : W) (q : SReq W) : Option (List (Shown W)) := do
  let m ← V.s.parse o q.hd.memo
  guard (q.plain && (P.off (.slot 92) || (q.chg o P).all fun n => (V.s.mine o P au vr q.hd).any (·.2.1 == n)))
  let ls ← (q.outsAt P).mapM fun x => if V.s.isMine o P au vr q.hd x.1 then some (kept o) else
    if void o P x.1 then some (blank o) else V.line o P ys au vr q.hd m.2 x
  pure (ls ++ (q.chg o P).toList.map fun _ => kept o)
def memo (vr : W) (j : Nat) (v : U) (co : Nat → Nat → W) (ys : List (Payee W)) (q : SReq W) : Option (List W) := do
  let c ← q.chg o P
  let es := (q.outsAt P).filterMap fun x => (ys.find? (V.s.fits o x.1)).map (V.entry o (V.s.key o vr 1 0) q.hd · x.1 x.2)
  let es := es ++ (List.range (q.cells.length - es.length)).map fun i => V.filler fun k => o.H DomainTagNumber.sco [co i k, c.psi]
  pure (V.s.par o :: V.s.ownRec o vr c.psi c.rcm c.v j v ++ (es.foldr (insBy o fun e => o.H DomainTagNumber.sc (V.s.ct e)) []).flatten)
/-- cells of an ask with i inputs and k payees -/
def cells (i k : Nat) : Nat := max k (P.cells (i + k + 1))
def req (au vr : W) (x : Nat) (r : Ask W) : Option (W × Nat × List (Payee W) × Req (Note W) W) := do
  let (ck, j, ys, q) ← V.s.req o P true au vr x r; let i := r.ins.length; let k := r.to.length
  pure (ck, j, ys, { q with outs := q.outs ++ (List.range (P.C * cells P i k - (i + k + 1))).map fun a : Nat =>
    (zero o, 0, o.H DomainTagNumber.sco [ck, o.num a, zero o, zero o]) })
/-- what anyone can test of a one-version bundle (relay policy) -/
def shape (h : Hd W) : Bool := h.n.toNat == P.C * h.As.length && h.memo.length == 3 + V.s.wide * h.As.length
def build (low : W → U) (live : W → Bool) (au vr : W) (x : Nat) (r : Ask W) : Option (Plan W × List (Payee W)) := do
  let (ck, j, ys, q) ← V.req o P au vr x r
  let p ← ChainCircuits.build o P Au low live (fun a => pakV o au vr a.2) x q r.z [] r.lane
  let m ← V.memo o P vr j r.chg (fun i k => o.H DomainTagNumber.sco [ck, o.num i, o.num k]) ys p.q
  guard (m.length ≤ 32768 && V.shape P (p.withMemo m).q.hd && (V.chk o P ys au vr (p.withMemo m).q).isSome)
  pure (p.withMemo m, ys)
end Vs
/-- The device check with several versions: row gives a branch's live versions (true: one entry a cell); the memo's first word picks one.
    A body is valid under its branch only, and readers that follow a branch know its row. Mints (shwM, ownRow) always use memo version 1's par. -/
def chkB (row : U → List (Vs W × Bool)) (ys : List (Payee W)) (au vr : W) (q : SReq W) : Option (List (Shown W)) := do
  match ← (row q.hd.branch).find? fun V => q.hd.memo.head? == some (V.1.s.par o) with
  | (V, true) => V.chk o P ys au vr q
  | (.inl X, false) => X.chk o P ys au vr q
  | (.inr X, false) => X.chk o P ys au vr q
end LedgerRules.ChainCircuits
