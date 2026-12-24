import LedgerRules.SignatureLaneRows
/-! The recursive design: the node rl and null, sgx with roots H_item(ok, .). S leaves are read for the box; authority is Signed. Linked rows enter by two predicates on (f, kw): lk (the link leaf), rr (the rows verify). -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe List
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (sg : W → W → Bool) (d : Nat) (alg : U) (lk rr : W → W → Bool)
/-- the rows on the word x -/
def core (w : Gw W) : Option (U × U) := if (!w.on || w.x == hc o (okC o w.need w.last w.msg w.au)) && (w.on || decide (1 ≤ w.t)) && ((w.on && !w.rs.any (·.1)) || w.au == hc o (polC o d alg w.t w.kr w.hv))
  then rows o sg d w.kr w.msg w.rs (if w.on then w.need else w.t) (if w.on then w.last else 0) else none
def coreC (w : Gw W) : Cs W := okC o w.need w.last w.msg w.au :: polC o d alg w.t w.kr w.hv :: rowC o (w.rs.map (·.2.1))
def gTop (w : Gw W) (y : U × U) : Call W := (DomainTagNumber.it, [hc o (w.out o y), if w.keep && !w.nul then w.ca else zero o])
def k1 : Cfg := ⟨1, 0, 0, 0, 0, false⟩
/-- a leaf: word, S joins, S replaces (the circuit has it for leaf 0 only), S is masked as H_lk(item, kw), the S -/
structure Lf (W : Type) where
  (u kw : W)
  (e rep m : Bool)
  y : SPub W U
  w : SWit W U Bool
def Lf.dl (x : Lf W) : Call W := (1050, [itemS (val o) x.y, x.kw])
def Lf.it (x : Lf W) : W := if x.m then hc o (x.dl o) else itemS (val o) x.y
def Lf.out (x : Lf W) : W := if x.e then (if x.rep then x.it o else sn o x.u (x.it o)) else x.u
structure Rl (W : Type) where
  w : RecursiveRows.Wit W
  (t x : W)
  (s0 s1 : Slot W)
  g : Gw W
  lv : List (Lf W)
  j : List Bool
def Rl.inn (w : Rl W) := tree o false false w.lv.length (w.lv.map (·.u)) w.j
def Rl.out (w : Rl W) := tree o false false w.lv.length (w.lv.map (·.out o)) w.j
def Rl.ok (w : Rl W) (kid : W) (y : U × U) : Bool := w.w.ok o P k1 [kid] && (Step.n k1 [kid] w.w).root o == o.H DomainTagNumber.it [w.t, w.x] && w.s0.ok o true 5 w.t && w.s1.ok o true 5 w.t && w.g.x == w.s0.v &&
  core o sg d alg w.g == some y && (w.inn o).1 == w.s1.v && w.lv.all fun x => (R o P Hs box (.s x.y) (.s x.w)).isSome && (!x.e || y.1 == 0 && w.g.au == x.w.au && w.g.msg == x.w.msg (val o) P x.y)
inductive StStep (W : Type)
  | baseStep (s : Step W) | g (w : Gw W) (y : U × U) | r (kid : W) (w : Rl W) (y : U × U) | l (f kw : W) | a (q : List ((W × W) × Bool))
/-- the list of a row leaf -/
def raL (q : List ((W × W) × Bool)) := chain o (zero o) (q.map fun x => (o.H 1051 [x.1.1, x.1.2], x.2))
/-- the base steps inside -/
def StStep.base : StStep W → List (Step W)
  | baseStep s => [s] | g .. | l .. | a _ => [] | r kid w _ => .n k1 [kid] w.w :: (w.lv.filter (·.e)).map fun x => .s x.y x.w
def StStep.root : StStep W → W
  | baseStep s => s.root o | g w y => if w.nul && !w.keep then zero o else hc o (gTop o w y) | r _ w _ => o.H DomainTagNumber.it [(w.out o).1, w.x]
  | l f kw => o.H DomainTagNumber.it [o.H 1050 [f, kw], zero o] | a q => o.H DomainTagNumber.it [(raL o q).1, zero o]
def StStep.own : StStep W → Cs W
  | baseStep _ => [] | g w y => (DomainTagNumber.it, [w.x, w.ca]) :: w.out o y :: gTop o w y :: coreC o d alg w
  | r _ w _ => (DomainTagNumber.it, [w.t, w.x]) :: (DomainTagNumber.it, [(w.out o).1, w.x]) :: (ups o w.s0.v w.s0.p).2 ++ (ups o w.s1.v w.s1.p).2 ++ coreC o d alg w.g ++ (w.inn o).2 ++ (w.out o).2 ++ w.lv.flatMap fun x => [(tsn, [x.u, x.it o]), x.dl o]
  | l f kw => [(DomainTagNumber.it, [o.H 1050 [f, kw], zero o]), (1050, [f, kw])] | a q => (DomainTagNumber.it, [(raL o q).1, zero o]) :: (raL o q).2 ++ q.map fun x => (1051, [x.1.1, x.1.2])
def StStep.calls (s : StStep W) : Cs W := s.own o d alg ++ s.base.flatMap (·.calls o)
def StStep.ok (known : List W) : StStep W → Bool
  | baseStep s => s.ok o P Hs box known
  | g w y => (if w.nul then w.x == zero o else known.contains w.kid && (!(w.on || w.keep) || w.kid == o.H DomainTagNumber.it [w.x, w.ca])) && core o sg d alg w == some y
  | r kid w y => known.contains kid && w.ok o P Hs sg d alg kid y
  | l f kw => lk f kw | a q => q.all fun x => rr x.1.1 x.1.2
def valid : List (StStep W) → Bool
  | [] => true
  | s :: r => s.ok o P Hs sg d alg lk rr (r.map (·.root o)) && valid r
/-! The statement without debts, used by StampStatement: a group shows its authority item S, or H_lk(item, kw) if it comes with a word kw for its one-time keys. The statement with debts is WideDebts.Ev. -/
def wordBase (K : SPub W U → Option W) (f : Fact W) : Call W := match f with
  | .s y => (match K y with | some k => (1050, [itemS (val o) y, k]) | none => dsC o y) | f => word o f
def unitBase (K : SPub W U → Option W) (fs : List (Fact W)) : W × Cs W := let c := fs.map (wordBase o K); let t := full o false (c.map (hc o)); (t.1, fs.map (word o) ++ c ++ t.2)
def elsBase (K : SPub W U → Option W) (p : Pack W) : List (W × Cs W) := p.map fun y => unitBase o K (y.1.facts o P y.2.2)
end LedgerRules.RecursiveRows.RecursiveSoundness
