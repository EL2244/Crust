import LedgerRules.GiftMemo
import LedgerRules.DefaultMemoBranchPress
import LedgerRules.SpreadQuorum
import LedgerRules.EffectingWord
import LedgerRules.KeyLeaf
/-! The device: seed, table and request in; screen and signatures out. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (A : Tab W) (KL : W → W × W) (d : Nat) (sd : W) (R : Reads W)
/-- one row a branch: dials, and the rows r of its one authority file; cc: the dial for effecting words; tmax: its largest quorum (spread 16, else r); memo versions are in Tab -/
structure BrRow where
  par : Par
  r : Nat
  cc : Bool := false
  tmax : Nat := r
def BrRow.fits (B : BrRow) (c : Card W) (q : SReq W) : Bool := c.fits B.r q && c.t.toNat ≤ B.tmax
/-- firmware's test of its table (rows in order) -/
def tabOk (tab : List BrRow) : Bool := tab.Pairwise fun a b => a.par.branch ≠ b.par.branch ∧ a.tmax ≤ b.tmax
/-- single account i, or a roster with a t >= 2 that every row can meet; KL = leafK; the lane text has the same t -/
def enrolK (tab : List BrRow) (LZ : W → W) (lz : W → Roster W → Bool) : Nat ⊕ Roster W → Option (Card W × W)
  | .inl i => DefaultFormat.enrol o P A KL d sd LZ i | .inr Ro => if 2 ≤ Ro.t then enrolN o P d sd KL (tab.foldr (min ·.tmax) (2 ^ d)) lz Ro else none
/-- the version that the memo names, an entry a cell -/
def chkK (ys : List (Payee W)) (gs : List (Payee W × W)) (au vr : W) (F : FReq W) : Option (List (Shown W)) :=
  (((DefaultFormat.row A F.q.hd.branch).find? fun V => F.q.hd.memo.head? == some (V.1.s.par o)).filter (·.2)).bind fun V => V.1.chkF o P ys gs au vr F
/-- share (after the pages of its output): fingerprint, 0 if own; value, what this press pays. fee, gift (a foreign fee note: its owner's fingerprint; a gift
    unless spent as fee): value, cap, paid. pub: lane digest; vbal, the part answered for, surplus if a section is read. life: expiry, last index.
    range: spent, branch, lo, hi, cells, actions not shown. keys: the accounts whose lane keys sign (-1: the card's). held: a payment that another range makes
    (its receipt is not this account's). addr: an address shown. -/
inductive Title | share | fee | gift | pub | life | range | keys | held | addr deriving DecidableEq
inductive Pg (W : Type) | pg (p : Page W) | inf (t : Title) (w : W) (ns : List Int) deriving DecidableEq
def Pg.base (ps : List (Pg W)) : List (Page W) := ps.filterMap fun | .pg p => some p | _ => none
def banner (c : Card W) : Pg W := .pg (.acct (c.avk o d sd) c.label c.t.toNat c.n)
def showK (c : Card W) (en : W) (j : Nat) : Option (Adr W × List (Pg W)) := (DefaultFormat.shw o P A d sd c en j).map fun y => (y.1, [banner o d sd c, .inf .addr y.2 []])
def laneKeys (ln : Option Nat) (own : Bool) : List Int := ln.toList.map Int.ofNat ++ if own then [-1] else []
def FReq.mine (F : FReq W) (c : Card W) (ln : Option Nat) : Bool := c.own o P ln F.q || !F.whole && F.q.tau.isNone && 0 ≤ (F.tail o P).2
/-- outputs shown, own range then gifts, each with its share and line -/
def FReq.lines (F : FReq W) (ls : List (Shown W)) : List ((Note W × Int) × Shown W) :=
  (F.pays o P).zip (ls.take F.outs.length ++ ls.drop (F.q.paid o P).length)
def pageK (ys : List (Payee W)) (y : (Note W × Int) × Shown W) : Option (List (Pg W)) := (DefaultFormat.page o P ys (y.1.1, y.2)).map fun l => l.map Pg.pg ++
  if y.1.2 = y.1.1.v.toNat then [] else [.inf .share (if y.2.first then y.2.fp else zero o) [y.1.1.v.toNat, y.1.2]]
def FReq.info (F : FReq W) (ls : List (Shown W)) (s : Option Int) (ks : List Int) : List (Pg W) := let q := F.q; let t := F.tail o P; let z := zero o
  F.fees.map (fun f => (if F.tl.isSome then .inf .gift ((ls.map (·.fp)).getLastD z) else .inf .fee z : List Int → Pg W) [f.2.2.1.toNat, f.2.2.2.toNat, t.1]) ++
  .inf .pub q.hd.lane (toInt q.hd.vbal :: t.2 :: s.toList) :: .inf .life z (q.hd.till.toNat :: (q.cells.map fun c => (c.x1.toNat : Int)).min?.toList) ::
  .inf .range z [sumV (q.acts true), q.hd.branch.toNat, q.lo, q.hi, q.hd.As.length, (q.display o P).rest] :: .inf .keys z ks ::
  (q.conds.zip (ls.drop (q.paid o P).length)).map fun y => .inf .held y.2.fp [y.1.nt.v.toNat]
abbrev Reply := (Display (Note W) W × List (Note W × Int) × (Int × Int) × List (W × W × U × U) × List (Shown W) × Option (Option R.Sec × Int)) × List (W × W) × Option W
/-- The press. Out: pressF's answer (the lane draws the section in it) and the screen. -/
def pressK (one sole : R.Sec → Bool) (tab : List BrRow) (ys : List (Payee W)) (gs : List (Payee W × W)) (c : Card W) (en : W) (ln : Option Nat) (own : Bool)
    (F : FReq W) (x : Option R.Sec) : Option (Reply R × List (Pg W)) := (tab.find? (·.par.branch == F.q.hd.branch)).bind fun B => do
  let P := B.par
  guard ((P.off (.slot 77) || F.q.ends) && DefaultFormat.lim o P A c && (P.off (.slot 78) || B.fits c F.q) && (!B.cc || F.q.hd.full P) && (P.off (.slot 103) || ln.all (· < A.cap)))
  let r ← pressF o P d sd R one sole (chkK o P A ys gs) c en ln own F x
  let ps ← (F.lines o P r.1.2.2.2.2.1).mapM (pageK o P (ys ++ if F.q.conds = [] then [] else gs.map (·.1)))
  pure (r, .pg (.acct (c.avk o d sd) c.label c.t.toNat c.n) :: ps.flatten ++ r.1.1.chg.toList.map (fun n => .pg (.own (n.v - .ofNat r.1.1.cap) (F.mine o P c ln))) ++
    F.info o P r.1.2.2.2.2.1 (r.1.2.2.2.2.2.map (·.2)) (laneKeys ln own))
/-- The user: the share, gift and held pages are, as a multiset, those she means (none in a plain payment) -/
def approvesK (means : List (W × U)) (into : Option W) (parts : List (Pg W)) (ps : List (Pg W)) : Bool :=
  DefaultFormat.approves means into (Pg.base ps) && (ps.filter fun | .inf t .. => t == .share || t == .gift || t == .held | _ => false).isPerm parts
/-- what she means: the account that pays, actions left to others; payments with their texts, funding, shares; most that she pays as fee; her part of vbal, the lane section that she read (digest) and its surplus; latest expiry or last index -/
structure Means (W : Type) where
  src : W
  (rest seat : Int := 0)    -- seat: her first cell, fixed for the act, so that a retry is no second range
  cells : Int := 2          -- most cells, so that change is not cut to dust
  pay : List (W × U × List W)
  keys : List Int := []
  into : Option W := none
  parts : List (Pg W) := []
  (cap out tip till last : Int)
  lane : W
  total : Option Int := none   -- the value spent, if she names it (SingleDevice.yes)
def trips : List (Pg W) → List (W × U × List W)
  | .pg (.to f v) :: .pg (.text t) :: r => (f, v, t) :: trips r | _ :: r => trips r | [] => []
/-- The user's test -/
def consents (M : Means W) (ps : List (Pg W)) : Bool := approvesK (M.pay.map fun y => (y.1, y.2.1)) M.into M.parts ps && (trips ps).isPerm M.pay && ps.all fun
  | .pg (.acct a ..) => a == M.src
  | .inf .keys _ l => l == M.keys
  | .inf .range _ l => l.getLast?.all (· ≤ M.rest) && (l[2]? == some M.seat && l[4]?.all (· ≤ M.cells))
  | .inf .fee _ [w, cap, t] => t - (w - cap) ≤ M.cap
  | .inf .pub l (_ :: y :: s) => y == M.out && (s.all (· ≤ M.tip) && l == M.lane)
  | .inf .life _ (t :: x) => t != 0 && t ≤ M.till || x.any (· ≤ M.last)
  | _ => true
/-- Bytes: titles S, F, G, V, D, I, L, H, P; a word; a sign and 16 bytes a number -/
def Title.byte : Title → Nat | .share => 83 | .fee => 70 | .gift => 71 | .pub => 86 | .life => 68 | .range => 73 | .keys => 76 | .held => 72 | .addr => 80
def Pg.body (un : W → Nat) : Pg W → List Nat
  | .pg p => DefaultFormat.body P un p
  | .inf t w ns => t.byte :: (DefaultFormat.le 32 (un w) ++ ns.flatMap fun n => (decide (n < 0)).toNat :: DefaultFormat.le 16 n.natAbs).flatMap DefaultFormat.hex
def drawK (un : W → Nat) (ps : List (Pg W)) : List Nat := ps.flatMap (Pg.body P un · ++ [12])
end LedgerRules.ChainCircuits
