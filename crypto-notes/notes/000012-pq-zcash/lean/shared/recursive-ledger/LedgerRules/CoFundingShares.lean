import LedgerRules.JointBundles
import LedgerRules.BranchPress
/-! Co-funding by shares; device and Build only. In a bundle of several ranges every output's θ and the fee note's rcm are H_shr(s, list); an entry (lo, x, y) says: the range
    from cell lo pays x of this note (0 for the fee note: one party pays the fee) and answers for y of |vbal| (fee note only). Tags 40-42. -/
namespace LedgerRules.ChainCircuits
namespace DomainTagNumber
abbrev gw := 40
abbrev gz := 41
abbrev shr := 42
end DomainTagNumber
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth)
abbrev Sh := List (U × U × U)
def shA (e : W × Sh) : List W := e.1 :: e.2.map fun y =>
  (val o).pk (uN (val o) P (.slot 46) y.1) (uN (val o) P (.slot 47) y.2.1) (uN (val o) P (.slot 47) y.2.2) 0
def shW (e : W × Sh) : W := o.H DomainTagNumber.shr (shA o P e)
def Sh.x (l : Sh) : Int := (l.map fun y => (y.2.1.toNat : Int)).sum
def Sh.y (l : Sh) : Int := (l.map fun y => (y.2.2.toNat : Int)).sum
def sgn (v y : Int) : Int := if v < 0 then -y else y
def gifts (t : Int × Int) (l : List (W × U × Int × W)) : List W := (val o).n2 (ofInt t.1) (ofInt t.2) ::
  (l.map fun y => o.H DomainTagNumber.gw [y.1, (val o).n2 y.2.1 (ofInt y.2.2.1), y.2.2.2]).foldr (insBy o id) []
def Sh.of (l : Sh) (lo : Nat) : Sh := l.filter (·.1 == .ofNat lo)
/-- q.conds: foreign outputs paid into; tl: the foreign fee note (opening of the last cell, words under B, pk, rcm, w, cap);
    op: openings; ln: this press releases the lane's signature -/
structure FReq (W : Type) where
  q : SReq W
  op : List (W × Sh) := []
  tl : Option (Link W U Bool × List W × W × W × U × U) := none
  ln : Bool := false
  deriving DecidableEq
namespace FReq
variable (F : FReq W)
def sh? (th : W) : Option Sh := (F.op.find? (shW o P · == th)).map (·.2)
def sh (th : W) : Sh := (F.sh? o P th).getD []
def outs : List (Act W) := (F.q.cells.flatMap (·.acts)).filter fun a => a.vr.isNone && a.sp == false
/-- what this press pays: of each output shown, of the fee note, of vbal (below 0: takes) -/
def pays : List (Note W × Int) := F.outs.map (fun a => (a.nt, a.nt.v.toNat - (F.sh o P a.th).x)) ++
  F.q.conds.map fun c => (c.nt, ((F.sh o P c.th).of F.q.lo).x)
def tail : Int × Int := match F.q.fee, F.tl with
  | some f, _ => (f.2.2.1.toNat - (F.sh o P f.2.1).x, toInt F.q.hd.vbal - sgn (toInt F.q.hd.vbal) (F.sh o P f.2.1).y)
  | none, some t => (((F.sh o P t.2.2.2.1).of F.q.lo).x, sgn (toInt F.q.hd.vbal) ((F.sh o P t.2.2.2.1).of F.q.lo).y)
  | none, none => (0, 0)
def paid : Int := ((F.pays o P).map (·.2)).sum + (F.tail o P).1 + (F.tail o P).2
def fees : List (W × W × U × U) := F.q.fee.toList ++ F.tl.toList.map (·.2.2)
def tlNote : Option (Note W) := F.tl.map fun t => ⟨t.2.2.1, F.q.hd.As.getLastD (zero o), t.2.2.2.1, t.2.2.2.2.1⟩
def whole : Bool := F.q.lo == 0 && F.q.hi == F.q.hd.As.length      -- no other range, so no giver
def cks : List (Ck × Bool) :=
  [(.slot 48, F.outs.all fun a => (F.sh? o P a.th).isSome || F.whole), (.slot 49, F.q.fee.all fun f => (F.sh? o P f.2.1).isSome || F.whole),
   (.slot 50, (F.outs.map (fun a => (a.th, a.nt.v)) ++ F.q.conds.map fun c => (c.th, c.nt.v)).all fun y => (F.sh o P y.1).x ≤ y.2.toNat),
   (.slot 51, F.fees.all fun f => (F.sh o P f.2.1).x == 0),
   (.slot 52, F.fees.all fun f => (F.sh o P f.2.1).y ≤ (toInt F.q.hd.vbal).natAbs),
   (.slot 53, F.tl.all fun t => F.q.fee.isNone && F.q.hd.As.getLast? == some (t.1.cell (val o) P) && t.1.b == o.H DomainTagNumber.B t.2.1 &&
      t.2.1.getLast? == some (feeDesc (val o) P (kOf (val o) t.2.2.2.1 t.2.2.1) t.2.2.2.2.1 t.2.2.2.2.2)),
   (.dNet, sumV (F.q.acts true) == F.paid o P),
   (.slot 54, !F.ln || (F.tail o P).2 == toInt F.q.hd.vbal)]
/-- A shared account's first ζ binds its gifts (payee, value, share, line; as agreed in round 1), so that members see one screen -/
def gw (ts : List W) : List W := gifts o (F.tail o P) ((F.q.conds.zip ts).map fun y => (y.1.nt.pk, y.1.nt.v, ((F.sh o P y.1.th).of F.q.lo).x, y.2)) ++
  ts.drop F.q.conds.length
def bound (ts : List W) : Bool := F.q.cells.head?.any fun c => F.op.any fun e => c.z == o.H DomainTagNumber.gz (e.1 :: F.gw o P ts)
end FReq
/-- The device: chk less dNet, then the shares. The screen adds pays, tail and the foreign fee note with its cap. -/
def signF (chk : W → SReq W → Bool) (sd : W) (F : FReq W) : Option (Display (Note W) W × List (W × W)) :=
  if ((F.q.cks o P Au chk sd).filter (fun c => c.1 != .dNet && c.1 != .slot 5) ++ F.cks o P).all fun c => P.off c.1 || c.2 then
    some (F.q.display o P, if F.q.tau.isNone then [(Au.au o sd, F.q.msg o P)] else []) else none
/-- The press of a branch with shares. chk gives a line for each own output, the change, each foreign output and fee note; a gift is
    never 'kept'. A press that holds or pays into the fee note opens the section; vbal paid out in part is one payout, no lane input or mint (one), surplus 0;
    lane keys sign only in a press that answers for all of vbal
    and owns all lane inputs (sole);
    a whole range has no list and nothing unshown; else a shared account's is bound and signs no lane key. -/
def pressF (d : Nat) (sd : W) (R : Reads W) (one sole : R.Sec → Bool) (chk : W → W → FReq W → Option (List (Shown W))) (c : Card W) (en : W) (ln : Option Nat) (own : Bool)
    (F : FReq W) (x : Option R.Sec) : Option ((Display (Note W) W × List (Note W × Int) × (Int × Int) × List (W × W × U × U) × List (Shown W) ×
      Option (Option R.Sec × Int)) × List (W × W) × Option W) := do
  let F := { F with ln := ln.isSome || own }; let k := (F.q.paid o P).length
  guard (c.ok o P d sd en && (P.off (.slot 76) || x.all (R.dig · != zero o)) && (P.off (.slot 44) || !F.ln || x.all sole))
  let s : Option (Option R.Sec × Int) ← if !P.off (.slot 73) && (F.fees != [] || F.ln) then (R.surplus o P F.q.hd x).map fun s => some (x, s) else some none
  guard (P.off (.slot 45) || (F.tail o P).2 ≤ 0 || (F.tail o P).2 == toInt F.q.hd.vbal || x.all one && s.all (fun y : Option R.Sec × Int => y.2 == 0))
  let ls ← chk (c.avk o d sd) (c.view o sd) F
  guard (P.off (.slot 71) || ls.length == k + F.q.conds.length + F.tl.toList.length)
  let (_, ss) ← signF o P byWord (fun _ _ => true) (c.avk o d sd) F
  guard (P.off (.slot 75) || if F.whole then F.op.isEmpty && (F.q.display o P).rest == 0 else c.single || !F.ln && F.bound o P ((ls.drop k).map fun y => o.H DomainTagNumber.gw [y.fp, y.text]))
  let mine := c.own o P ln F.q || !F.whole && F.q.tau.isNone && 0 ≤ (F.tail o P).2
  pure ((F.q.display o P, F.pays o P, F.tail o P, F.fees, ls.mapIdx (fun i (y : Shown W) => { y with kept := mine && (P.off (.slot 55) || i < k) && y.kept }), s),
    ss.map (fun y : W × W => (c.key, y.2)), if s.isSome && x.isSome && F.ln then some (F.q.hd.m o P) else none)
/-- A row's bit says which press its branch has, for ever; firmware refuses rows and bits it does not know. -/
def pressFB (d : Nat) (sd : W) (R : Reads W) (one sole : R.Sec → Bool) (tab : List (Par × Bool)) (chk : Par → W → W → FReq W → Option (List (Shown W))) (c : Card W) (en : W)
    (ln : Option Nat) (own : Bool) (F : FReq W) (x : Option R.Sec) :=
  ((tab.find? (·.1.branch == F.q.hd.branch)).filter fun Q => Q.2 && (Q.1.off (.slot 77) || F.q.ends)).bind fun Q => pressF o Q.1 d sd R one sole (chk Q.1) c en ln own F x
def pressOB (d : Nat) (sd : W) (R : Reads W) (tab : List (Par × Bool)) (chk : Par → W → W → SReq W → Option (List (Shown W))) (c : Card W) (en : W)
    (ln : Option Nat) (own : Bool) (q : SReq W) (x : Option R.Sec) :=
  ((tab.find? (·.1.branch == q.hd.branch)).filter fun Q => !Q.2 && (Q.1.off (.slot 77) || q.ends)).bind fun Q => pressL o Q.1 d sd R (chk Q.1) c en ln own q x
theorem rows_apart {d sd R one sole tab chk c en ln own F x r d' sd' R' chk' c' en' ln' own' q x' r'}
    (a : pressFB o d sd R one sole tab chk c en ln own F x = some r) (b : pressOB o d' sd' R' tab chk' c' en' ln' own' q x' = some r') : q.hd.branch ≠ F.q.hd.branch := fun e => by
  obtain ⟨_, a, _⟩ := Option.bind_eq_some_iff.1 a; obtain ⟨_, b, _⟩ := Option.bind_eq_some_iff.1 b
  have a := Option.filter_eq_some_iff.1 a; have b := Option.filter_eq_some_iff.1 b
  rw [e, a.1] at b; obtain ⟨⟨⟩, b⟩ := b; simp_all

/-- Build: solo plans are left as they are; a part wraps its coins. tb: the list of each output; tf: of the fee note. -/
def Act.wrap (tb : Note W → Sh) (a : Act W) : Act W := if a.sp then a else { a with th := shW o P (a.th, tb a.nt) }
def Cell.wrap (tb : Note W → Sh) (tf : Sh) (c : Cell W) : Cell W :=
  { c with acts := c.acts.map (·.wrap o P tb), fee := c.fee.map fun f => (f.1, shW o P (f.2.1, tf), f.2.2) }
def Plan.wrap (tb : Note W → Sh) (tf : Sh) (p : Plan W) : Plan W :=
  let cells := p.q.cells.map (·.wrap o P tb tf); let lks := cells.map (·.link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi))
  { p with q := { p.q with cells, hd.As := lks.map (·.cell (val o) P) }, prev := lks.getLastD p.prev }
/-- a shared account's part, after wrap: (old ζ, []) joins its openings -/
def Plan.bind (ws : List W) (p : Plan W) : Plan W :=
  let cells := p.q.cells.modifyHead fun c => { c with z := o.H DomainTagNumber.gz (c.z :: ws) }; let lks := cells.map (·.link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi))
  { p with q := { p.q with cells, hd.As := lks.map (·.cell (val o) P) }, prev := lks.getLastD p.prev }
def Plan.opens (tb : Note W → Sh) (tf : Sh) (p : Plan W) : List (W × Sh) :=
  ((p.q.cells.flatMap (·.acts)).filter (!·.sp)).map (fun a => (a.th, tb a.nt)) ++ p.q.fee.toList.map fun f => (f.2.1, tf)
def buildF (low : W → U) (live : W → Bool) (ks : Acct → PK W) (x : Nat) (q : Req (Note W) W) (z : W) (lane : W := zero o) : Option (Plan W × FReq W) :=
  (build o P Au low live ks x q z [] lane).map fun p => (p, ⟨p.q, [], none, q.ext.coin != 0⟩)
/-- lists by the payee's line of the request (pk, v, seed) -/
def byLine (tb : List ((W × Nat × W) × Sh)) (n : Note W) : Sh :=
  ((tb.find? fun y => y.1.1 == n.pk && o.H DomainTagNumber.rcm [y.1.2.2, n.psi] == n.rcm).map (·.2)).getD []
/-- Round 1: the last party hands each seat (rho, the sum that comes in). Round 2: parts. Coins bind the lists. -/
def stub (rho : W) (s : U) : Link W U Bool := ⟨zero o, zero o, rho, s, 0, true⟩
def partF (low : W → U) (a : Arch W X) (slack : Nat) (ks : Acct → PK W) (q : Req (Note W) W) (z : W) (r : Seat) (inn : Option (W × U))
    (tb : List ((W × Nat × W) × Sh)) (tf : Sh) (lane : W := zero o) : Option ((Plan W × U) × List (W × Sh)) :=
  (part o P Hs Au low a slack ks q (o.H DomainTagNumber.dig (shW o P (z, tf) :: tb.map fun y => shW o P (y.1.2.2, y.2))) r (inn.map fun i => stub o i.1 i.2) lane).map
    fun y => ((y.1.wrap o P (byLine o tb) tf, y.2), y.1.opens (byLine o tb) tf)
/-- The part: entries of 0 are dropped, so no seat is handed an opening for nothing -/
def Sh.nz (l : Sh) : Sh := l.filter (·.2 != (0, 0))
def partH (low : W → U) (a : Arch W X) (slack : Nat) (ks : Acct → PK W) (q : Req (Note W) W) (z : W) (r : Seat) (inn : Option (W × U))
    (tb : List ((W × Nat × W) × Sh)) (tf : Sh) (lane : W := zero o) := partF o P Hs Au low a slack ks q z r inn (tb.map fun y => (y.1, y.2.filter (·.2.1 != 0))) tf.nz lane
/-- what the holder of plan p hands the range from cell lo, with its cell words -/
def Plan.hand (p : Plan W) (op : List (W × Sh)) (lo : Nat) : FReq W :=
  let F : FReq W := ⟨p.q, op, none, false⟩; let lk (c : Cell W) := c.link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi)
  let conds : List (Cond W) := p.q.cells.zipIdx.flatMap fun c => (c.1.acts.zipIdx.filter fun a => !a.1.sp && (F.sh o P a.1.th).of lo != []).map
    fun a => ⟨p.q.lo + c.2, a.2, lk c.1, c.1.as o P p.au, a.1.nt, a.1.th⟩
  ⟨{ p.q with cells := [], tau := none, conds }, op.filter (·.2.of lo != []),
   p.q.cells.getLast?.bind fun c => (c.fee.filter fun f => (F.sh o P f.2.1).of lo != []).map fun f => (lk c, c.as o P p.au, f), false⟩
/-- Round 3: the request of a joined plan, from its openings and what the others handed -/
def askF (p : Plan W) (op : List (W × Sh)) (hs : List (FReq W)) (ln := false) : FReq W :=
  ⟨{ p.q with conds := hs.flatMap (·.q.conds) }, op ++ hs.flatMap (·.op), hs.findSome? (·.tl), ln⟩
end LedgerRules.ChainCircuits
