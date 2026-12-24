import LedgerRules.CoFundingDisplay
import LedgerRules.JointPlan
import LedgerRules.ShareDealing
import LedgerRules.Device
import LedgerRules.CoreGame
import TraceKit
/-! Co-funded bundles through partJ, handJ, joinJ, pressK, consents, provePart, apply, scan; the toy KEMs. Accounts 10 s + i; seed 9 is hostile, and no user means to pay it. -/
open LedgerRules LedgerRules.ChainCircuits
structure Pa where (who : Nat) (ins : List Nat) (outs : List (Nat × Nat × List (Nat × Nat)))   -- payee, value, (giving part, x)
abbrev Sec := Nat × List Nat × List Nat
structure Sc where
  ps : List Pa
  (cap : Nat := 2) (tf : List (Nat × Nat × Nat) := []) (sec : Option Sec := none) (ln : Option Nat := none)
  ed : {W : Type} → (W × Sh → W) → Nat → FReq W → FReq W := fun _ _ F => F
  drop : Bool := false
  bind : Nat := 9
  (fj : Nat := 0) (oy : Nat := 0)
variable {W : Type} [DecidableEq W]
def run (o : Ops W) (w : Nat → W) (V : Vs W) (off : List Ck) (s : Sc) : String × List W := Option.getD (do
  let P : Par := { C := 4, win := 3, lgE := 2, L := 1, dI := 6, dH := 6, room := 64, maxN := 60, own := false, branch := 2, off := off.contains }; let Hs := hGap P false 8
  let ms := [5, 6].foldr (insBy o fun m => (myLeaf o (fun y => (y, y)) (w m) (w 9)).1) []; let R0 : Roster W := ⟨w 9, zero o, 2, ms.map fun m => myLeaf o (fun y => (y, y)) (w m) (w 9), []⟩
  let cd (a : Nat) := (if a = 50 || a = 60 then enrol o P (fun y => (y, y)) 2 1 (w (a / 10)) { R0 with cs := ms.map fun m => myShare o (w m) R0 } else enrol1 o P (fun y => (y, y)) 1 (w (a / 10)) (a % 10)).getD (⟨true, w 0, 0, 0, 0, w 0, w 0, w 0, w 0⟩, w 0)
  let au a := (cd a).1.avk o 1 (w (a / 10)); let vr a := (cd a).1.view o (w (a / 10)); let ks a (y : Acct) := pakV o (au a) (vr a) y.2
  let all := s.ps.zipIdx.flatMap fun (p, i) => p.ins.zipIdx.map fun (v, j) => ((ks p.who (0, 0)).pk o P, v, w (100 + 10 * i + j))
  let p0 ← build o P box (fun _ => 5) (fun _ => true) (ks 99) 0 ⟨[], (w 1, 0, w 1) :: all, -((all.map (·.2.1)).sum : Nat), 0, w 2, [], ⟨2, 0⟩⟩ (w 20)
  let (k, _) ← prove o P Hs (arch o P Hs []) (fun _ => w 0) p0 [] 0 0
  let ch (n : Nat) := arch o P Hs (.replicate n [] ++ [[k]]); let a := ch 5; let L := s.ps.length - 1
  let ps := s.ps; let wh i := (ps[i % 10]?.map (·.who)).getD 0; let z := zero o
  let adr b j : ChainCircuits.Adr W := match V with | .inl X => X.adr o P (au b) (vr b) j | .inr X => X.adr o P (au b) (vr b) j
  let to (p : Pa) := p.outs.filter (·.1 < 1000); let fp b := V.s.fp o (adr b (V.s.idx (w 7))); let jc := V.s.idx (w 8)
  let sz := ps.zipIdx.map fun (p, i) => max ((to p).length + (decide (i < L)).toNat) (P.cells (p.ins.length + (to p).length + 1)); let lo i := (sz.take i).sum
  let pub := ps.zipIdx.map fun (p, i) => (p.ins.sum : Int) - ((p.outs.map (·.2.1)).sum : Nat) - if i = L then s.cap else 0; let vb := pub.sum
  let R : Reads W := ⟨Sec, fun x => o.H 55 ((x.1 :: x.2.1.length :: x.2.1 ++ x.2.2).map fun n : Nat => o.num n), (·.2.1), (·.1), (·.2.2.sum), fun _ _ _ => [], fun _ => ([], [])⟩
  let coin := (s.sec.map (·.2.1.headD 0)).getD 0; let seat i : Seat := ⟨lo i, 4 * sz.sum, 6, ofInt vb⟩; let lane := (s.sec.map R.dig).getD z
  let gv i := ps.flatMap fun u => (to u).flatMap fun v => (v.2.2.filter fun g => g.1 == i && g.2 > 0).map fun g => (v.1, v.2.1, g.2)
  let tl i : Int × Int := let l := s.tf.filter fun g => i == L || g.1 == i; let x : Nat := (l.map (·.2.1)).sum; let y := sgn vb ((l.map (·.2.2)).sum : Nat); if i = L then (s.cap - x, vb - y) else (x, y)
  let rd i := i < L && tl i != (0, 0); let rf i := if (tl i).1 = 0 then z else V.s.fp o (adr (wh L) jc)
  let ask (i : Nat) inn A : Option (JAsk W) := do
    let p ← ps[i]?; let ins ← (List.range p.ins.length).mapM fun j => p0.outs.find? fun n => n.rcm == o.H DomainTagNumber.rcm [w (100 + 10 * i + j), n.psi]
    pure ⟨⟨ins.map ((0, 0), ·), (to p).map fun y => (adr y.1 (V.s.idx (w 7)), .ofNat y.2.1, [w 3]), pub.getD i 0, if i = L then .ofNat s.cap else 0, .ofNat ((p.outs.filter (·.1 ≥ 1000)).map (·.2.1)).sum, ⟨coin, 0⟩, lane, w 30⟩,
      (to p).map (·.2.2.map fun g => (.ofNat (lo g.1), .ofNat g.2, .ofNat s.oy)), if i = L then s.tf.map fun g => (.ofNat (lo g.1), .ofNat g.2.1, .ofNat g.2.2) else [], seat i, inn,
      if p.who != 50 then none else some (gifts o (tl i) (((gv i).take s.bind).map fun g => ((adr g.1 (V.s.idx (w 7))).pk, .ofNat g.2.1, g.2.2, o.H DomainTagNumber.gw [fp g.1, o.H DomainTagNumber.stx [w 3]])) ++ if rd i then [o.H DomainTagNumber.gw [rf i, z]] else []), A⟩
  let pt i inn A : Option (JPart W) := do V.partJ o { P with off := fun c => c == .slot 51 || P.off c } Hs box (fun _ => 77) a 2 (au (wh i)) (vr (wh i)) (← ask i inn A)
  let l ← pt L none z; let rc := V.recJ o (vr (wh L)) (← ask L none z).r.chg l
  let pp := (← (List.range L).mapM fun i => pt i (some (l.p.1.prev.rho, l.p.1.prev.s + if i = 0 then 0 else ofInt ((pub.take i).sum - vb))) l.A) ++ [l]
  let es := pp.zipIdx.flatMap fun (t, i) => V.entsJ o P (vr (wh i)) (if s.drop && wh i / 10 = 9 then { t with ys := [] } else t)
  let hs i := (pp.zipIdx.filter (·.2 != i)).map fun (t, k) => V.handJ o P (vr (wh k)) t (lo i)
  let jf ← pp.zipIdx.mapM fun (t, i) => do V.joinJ o { P with off := fun c => wh i / 10 == 9 && [Ck.slot 101, .slot 102].contains c || P.off c } (au (wh i)) (vr (wh i)) (if s.drop && wh i / 10 = 9 then { t with ys := [] } else t) (pp.flatMap (·.p.1.q.hd.As)) (← pp[(i + L) % (L + 1)]?).p.1.prev rc es ((hs i).map (·.1))
  let js := jf.map (·.1); let cg ← (← js.getLast?).q.chg o P
  let Fs : List (FReq W × Nat) := jf.zipIdx.flatMap fun ((p, F), i) => if wh i / 10 = 9 || p.q.tau.isSome && s.ln != some i then [] else (if wh i = 50 then [i, i + 10] else [i]).map fun k => (s.ed (shW o P) k F, k)
  let mean (i : Nat) : Means W := let l := ((((ps[i]?.map to).getD []).map fun y => (y.1, y.2.1, y.2.1 - (y.2.2.map (·.2)).sum)) ++ gv i).filter (·.1 / 10 != 9)
    { src := au (wh i), rest := 99, seat := lo i, keys := if s.ln == some i then [(wh i % 10 : Nat)] else [], pay := l.map fun y => (fp y.1, .ofNat y.2.1, [w 3]), cells := 99, cap := 9, out := (tl i).2, tip := 0, till := 0, last := 9, lane
      parts := (l.filter fun y => y.2.2 != y.2.1).map (fun y => .inf .share (fp y.1) [y.2.1, y.2.2]) ++ ((gv i).filter (·.1 / 10 != 9)).map (fun y => .inf .held (fp y.1) [y.2.1]) ++ if rd i && (wh L / 10 != 9 || (tl i).1 == 0) then [.inf .gift (rf i) [s.cap, s.cap, (tl i).1]] else [] }
  let pr : Option (List (List (W × W) × Bool × Bool)) := Fs.mapM fun (F, k) => let i := k % 10; let c := cd (wh i + k - i); let ra := { adr (wh L) jc with pk := cg.pk }
    (pressK o ⟨[(2, [(V, true)])], V.s, 8⟩ 1 (w ((wh i + k - i) / 10)) R (fun x => x.2.1.isEmpty && x.2.2.length == 1) (·.2.1.all (· == 7)) [{ par := P, r := 2 }] ((pp[i]?.map (·.ys)).getD [])
      ((hs i).flatMap (·.2) ++ [(⟨if s.fj == 1 || s.fj == 2 && k ≥ 10 then { ra with j := V.s.idx (w 77) } else ra, [], z, false⟩, z)]) c.1 c.2 (if s.ln == some i then some (wh i % 10) else none) false F s.sec).map fun r =>
      (r.1.2.1.map (au (wh i), ·.2), r.1.2.2.isSome, consents (mean i) r.2)
  let some pr := pr | pure ("refused", [])
  guard (coin == 0 || s.ln.isNone || pr.any (·.2.1))
  let rs : List (Bool × Bool) ← [(0, 5, 6), (s.cap, 5, 6), (s.cap / 2, 10, 11)].mapM fun (fee, m, n) => do      -- first form, bump, re-proof an epoch on
    let a := ch m; let an ← a.ancs[n]?
    let rs : List (Body W × List (Stp W)) ← js.zipIdx.mapM fun (q, i) => provePart o P Hs a (seat 0) (fun j => (ks (wh i) (0, j)).nk) q [] fee n
    let b ← joinBody (rs.map (·.1))
    guard ((apply o P Hs a.st [[(b, n, an.word o P)]]).toBool && (b.facts o P (an.word o P)).all fun f => (rs.flatMap (·.2)).any fun
      | .own g x => g == f && (ChainCircuits.R o P Hs box g x).any (·.all fun y => (pr.flatMap (·.1)).contains y || ps.all fun p => p.who / 10 = 9 || y.1 != au p.who) | _ => false)
    let x : JointAuthority.Tx W := ⟨js.zipIdx.flatMap fun (p, i) => (p.q.acts true).map fun n => (n.cm o, n.v.toNat, (some (wh i / 10)).filter (· != 9)),
      js.flatMap (·.q.acts false |>.map (svF o)), [svF o (atFee cg fee)], fee, vb, s.ln.map (wh · / 10), true⟩
    let owed := ((wh L, s.cap - fee) :: ps.flatMap (·.outs.map fun y => (y.1 % 1000, y.2.1))).filter (·.1 / 10 != 9)
    pure (JointAuthority.okJoint x (Fs.map fun (F, i) => F.disp o P (wh i / 10) fee), owed.all fun y => ((V.scan o P (au y.1) (vr y.1) b).map (·.nt.v.toNat)).sum == JointAuthority.amt owed y.1)
  pure (s!"pressed, consent {pr.all (·.2.2)}, mined x3, Z {rs.all (·.1)}, found {rs.all (·.2)}", rc ++ es.flatten ++ pp.flatMap fun t => t.p.1.q.hd.As ++ t.ys.map (·.r))) ("stuck", [])
def XD : PD Nat := let mix := Tr.o.H; ⟨2, 2, 2, 1, fun sd j sg => [sd ^^^ mix 300 [j, sg]], (· % 2 ^ 247),
  fun j ek m ad => (j ^^^ mix 301 [m, ad] % 2 ^ 128, [m ^^^ mix 302 [ek.getD 1 0 ^^^ mix 300 [j, ek.headD 0], ad], mix 303 (m :: ad :: j :: ek)]),
  fun sd ad c => let m := c.2.headD 0 ^^^ mix 302 [sd, ad]; (c.1 ^^^ mix 301 [m, ad] % 2 ^ 128, m), fun m ad j pk => mix 304 [m, ad, j, pk], (· ^^^ ·), id⟩
def XS : PS Nat := let o := Tr.o; ⟨1, 1, 2, 1, fun s => [o.H 900 [s.1, s.2]], fun _ => true, fun e m => ([m], o.H 901 (m :: e)), fun s c => o.H 901 (c ++ [o.H 900 [s.1, s.2]]), Nat.xor, id, fun _ _ => true⟩
def flows : List (String × Sc) := [
  ("two accounts of one seed, one note", { ps := [⟨10, [30], [(1010, 5, [])]⟩, ⟨11, [40], [(30, 60, [(0, 25)]), (1011, 3, [])]⟩] }),
  ("three givers, one note", { ps := [⟨10, [10], []⟩, ⟨20, [20], []⟩, ⟨11, [30], []⟩, ⟨40, [42], [(30, 100, [(0, 10), (1, 20), (2, 30)])]⟩] }),
  ("three givers: 3, 2, 1 into 5", { ps := [⟨10, [3], []⟩, ⟨10, [2], []⟩, ⟨20, [1], [(30, 5, [(0, 3), (1, 2)])]⟩], cap := 1 }),
  ("payjoin", { ps := [⟨20, [7], [(20, 57, [(1, 50)])]⟩, ⟨10, [60], [(1010, 8, [])]⟩] }),
  ("swap", { ps := [⟨10, [5], [(10, 9, [(1, 9)])]⟩, ⟨20, [11], [(20, 5, [(0, 5)])]⟩] }),
  ("shared fee", { ps := [⟨10, [12], [(30, 10, [])]⟩, ⟨20, [21], [(40, 20, [])]⟩, ⟨11, [6], [(30, 5, [(0, 2), (1, 1)])]⟩], cap := 4 }),
  ("fee paid back by a note to the holder", { ps := [⟨10, [12], [(30, 10, [])]⟩, ⟨20, [9], [(40, 3, []), (20, 2, [(0, 2)])]⟩], cap := 6 }),
  ("sponsor pays all the fee", { ps := [⟨10, [5], [(30, 5, [])]⟩, ⟨20, [9], [(1020, 7, [])]⟩] }),
  ("shared withdrawal and fee", { ps := [⟨10, [31], []⟩, ⟨20, [71], []⟩], tf := [(0, 0, 31)], sec := some (0, [], [100]) }),
  ("co-payer beside a deposit", { ps := [⟨20, [30], []⟩, ⟨10, [], [(30, 78, [(0, 30)])]⟩], sec := some (50, [7], []), ln := some 1 }),
  ("deposit pays into a peer's note", { ps := [⟨20, [30], [(30, 70, [(1, 40)])]⟩, ⟨10, [], [(1010, 8, [])]⟩], sec := some (50, [7], []), ln := some 1 }),
  ("depositor without the fee note", { ps := [⟨10, [], [(1010, 20, [])]⟩, ⟨20, [12], [(30, 40, [(0, 30)])]⟩], tf := [(0, 0, 50)], sec := some (50, [7], []), ln := some 0 }),
  ("shared 2-of-2 (account 50) gives twice", { ps := [⟨50, [12], []⟩, ⟨20, [9], [(30, 10, [(0, 5)]), (40, 9, [(0, 7)])]⟩] }),
  ("shared account holds the cap and gets", { ps := [⟨10, [12], []⟩, ⟨50, [9], [(30, 19, [(0, 12)])]⟩] }),
  ("payee without input", { ps := [⟨30, [], [(30, 50, [(1, 20), (2, 30)])]⟩, ⟨10, [20], []⟩, ⟨20, [32], []⟩] }),
  ("hostile holder, true table", { ps := [⟨10, [20], []⟩, ⟨11, [30], []⟩, ⟨90, [2], [(30, 50, [(0, 20), (1, 30)])]⟩] }),
  ("co-located, no share", { ps := [⟨10, [5], [(30, 5, [])]⟩, ⟨20, [9], [(40, 7, [])]⟩] })]
def lie (f : Nat → U → U × U × U → U × U × U) {W} (_ : W × Sh → W) (i : Nat) (F : FReq W) : FReq W := { F with op := F.op.map fun e => (e.1, e.2.map (f i (.ofNat F.q.lo))) }
def hide {W} (_ : W × Sh → W) (i : Nat) (F : FReq W) : FReq W := if i = 1 then { F with op := F.op.filter (·.2 == []) } else F
def two (t : List (Nat × Nat)) : List Pa := [⟨10, [100], []⟩, ⟨11, [100], []⟩, ⟨90, [2], [(30, 100, t), (90, 100, [])]⟩]
def atks : List (String × Ck × Sc) := [
  ("two presses, one note, sink 100", .slot 50, { ps := two [(0, 100), (1, 100)] }),
  ("with shares of 1, sink 99 each", .dNet, { ps := two [(0, 1), (1, 1)] }),
  ("one share shown to two givers", .slot 46, { ps := two [(0, 99), (1, 1)], ed := lie fun _ lo y => (lo, y.2) }),
  ("amounts told apart", .slot 47, { ps := two [(0, 50), (1, 50)], ed := lie fun _ lo y => (y.1, if y.1 = lo then 100 else 0, 0) }),
  ("holder not told of a gift", .slot 48, { ps := [⟨10, [100], []⟩, ⟨11, [100], [(30, 100, [(0, 100)])]⟩, ⟨90, [2], [(90, 100, [])]⟩], ed := hide }),
  ("holder not told of a withdrawal share", .slot 49, { ps := [⟨90, [], [(90, 9, [])]⟩, ⟨10, [9], []⟩, ⟨11, [11], []⟩], tf := [(1, 0, 9)], sec := some (0, [], [9]), ed := fun h i F => hide h (i - 1) F }),
  ("cap paid twice", .slot 51, { ps := [⟨10, [9], []⟩, ⟨11, [9], []⟩, ⟨90, [1], [(90, 10, [])]⟩], cap := 9, tf := [(0, 9, 0), (1, 9, 0)] }),
  ("withdrawal paid twice", .slot 52, { ps := [⟨10, [50], []⟩, ⟨11, [50], []⟩, ⟨90, [2], [(90, 50, [])]⟩], tf := [(0, 0, 50), (1, 0, 50)], sec := some (0, [], [50]) }),
  ("false fee note", .slot 53, { ps := [⟨90, [], [(90, 9, [])]⟩, ⟨10, [9], []⟩, ⟨11, [11], []⟩], sec := some (0, [], [9]), ed := fun h i F => let a := F.q.hd.lane; let e := (a, [(.ofNat F.q.lo, 0, 9)]); if i = 1 then { F with op := e :: F.op, tl := some (⟨a, a, a, 0, 0, false⟩, [], a, h e, 2, 2) } else F }),
  ("lane key signs off the fee note", .slot 54, { ps := [⟨10, [5], [(1010, 5, [])]⟩, ⟨90, [], [(90, 48, [])]⟩], sec := some (50, [7], []), ln := some 0 }),
  ("deposit drawn in part by the lane signer", .slot 54, { ps := [⟨10, [], [(1010, 10, [])]⟩, ⟨90, [2], [(90, 40, [])]⟩], tf := [(0, 0, 10)], sec := some (50, [7], []), ln := some 0 }),
  ("members shown other gifts", .slot 75, { ps := [⟨50, [9], []⟩, ⟨90, [11], [(30, 9, [(0, 9)]), (90, 9, [(0, 9)])]⟩], bind := 1, ed := fun _ i F => { F with q.conds := (F.q.conds.drop (i / 10)).take 1 } }),
  ("two lane owners (screen only)", .slot 44, { ps := [⟨20, [3], []⟩, ⟨10, [], [(30, 51, [(0, 3)])]⟩], sec := some (100, [7, 8], [50]), ln := some 1 }),
  ("gift to a note not in the cell", .dFor, { ps := [⟨10, [100], []⟩, ⟨90, [2], [(30, 1, [(0, 100)]), (90, 99, [])]⟩], ed := fun _ _ F => { F with q.conds := F.q.conds.map fun c => { c with nt.v := 100 } } }),
  ("gift listed twice", .dDup, { ps := [⟨10, [100], []⟩, ⟨90, [2], [(30, 50, [(0, 50)]), (90, 50, [])]⟩], ed := fun _ _ F => { F with q.conds := F.q.conds ++ F.q.conds } }),
  ("withdrawal of two open outputs (lane; screen only)", .slot 45, { ps := [⟨10, [50], []⟩, ⟨11, [52], []⟩], tf := [(0, 0, 50)], sec := some (0, [], [50, 50]) }),
  ("withdrawal with a surplus (lane; screen only)", .slot 45, { ps := [⟨10, [50], []⟩, ⟨11, [52], []⟩], tf := [(0, 0, 50)], sec := some (0, [], [50]) }),
  ("payee without input, no entry", .slot 90, { ps := [⟨90, [], [(30, 50, [(1, 50)])]⟩, ⟨10, [52], []⟩], drop := true })]
def t1 : Sc := { ps := [⟨10, [100], [(30, 50, [])]⟩, ⟨90, [1], [(90, 1, [])]⟩], cap := 50, tf := [(0, 50, 0)] }
def giftCases : List (String × Sc) := [
  ("withdrawal paid by the lane signer alone", { ps := [⟨10, [], [(30, 50, []), (30, 50, [])]⟩, ⟨90, [2], []⟩], tf := [(0, 0, 100)], sec := some (200, [7, 8], [100]), ln := some 0 }),
  ("hostile party without input, two gifts", { ps := [⟨90, [], [(30, 25, [(1, 25)]), (40, 25, [(1, 25)])]⟩, ⟨10, [52], []⟩] }),
  ("withdrawal to no open output", { ps := [⟨10, [50], []⟩, ⟨90, [2], []⟩], tf := [(0, 0, 50)], sec := some (0, [], []) }),
  ("gift to an inner note", { ps := [⟨10, [30], []⟩, ⟨11, [42], [(1011, 70, [(0, 30)])]⟩] }),
  ("lane signer gives to the cap", { ps := [⟨10, [], [(1010, 48, [])]⟩, ⟨20, [30], [(30, 30, [])]⟩], tf := [(0, 2, 50)], sec := some (50, [7], []), ln := some 0 }),
  ("zero giver", { ps := [⟨10, [5], [(1010, 5, [])]⟩, ⟨11, [12], [(30, 10, [(0, 0)])]⟩] })]
/-- random balanced parts, table by deal -/
def rnd (k : Nat) : Option Sc := do
  let g (i m : Nat) := Tr.o.H 1 [k, i] / 64 % m; let n := 2 + g 0 3; let cap := g 1 4; let ow := g 2 n
  let ps := (List.range n).map fun i => ((List.range (g (10 + i) 3)).map fun j => g (20 + 3 * i + j) 9, (List.range (g (40 + i) 3)).map fun j => g (50 + 3 * i + j) 9)
  let vb : Int := ((ps.map (·.1.sum)).sum : Nat) - ((ps.map (·.2.sum)).sum + cap : Nat)
  if !(ps.all (fun p => p.1 ++ p.2 != []) && (vb < 0 || (ps.getLast?.any (·.1 != []))) && ps.getLast?.any (·.1.sum + (if ow + 1 = n then (-vb).toNat else 0) ≥ cap)) then none else
  let t := (dealN (ps.zipIdx.map fun (p, i) => (.ofNat i, p.1.sum + (if i = ow then (-vb).toNat else 0) - (if i + 1 = n then cap else 0), p.2 ++ if i + 1 = n then [0, vb.toNat] else []))).map
    fun l => l.map fun y => (y.1.toNat, y.2)
  let m := (ps.map (·.2.length)).sum
  pure { ps := ps.zipIdx.map fun (p, i) => ⟨[10, 11, 20, 30].getD i 0, p.1, p.2.zipIdx.map fun (v, j) => (40 + j, v, t.getD (((ps.take i).map (·.2.length)).sum + j) [])⟩, cap
         tf := (t.getD m []).map (fun y => (y.1, y.2, 0)) ++ (t.getD (m + 1) []).map (fun y => (y.1, 0, y.2)) ++ if vb < 0 && ow + 1 < n then [(ow, 0, (-vb).toNat)] else []
         sec := if vb < 0 then some ((-vb).toNat, [7], []) else if vb > 0 then some (0, [], [vb.toNat]) else none, ln := if vb < 0 then some ow else none }
def nw : List (String × Sc) := [("thief's tail takes a cap share", t1), ("false index", { t1 with fj := 1 }),
  ("thief's range gets 900", { ps := [⟨90, [], [(90, 900, [(1, 900)])]⟩, ⟨10, [1002], [(30, 100, [])]⟩] }),
  ("cap 900", { ps := [⟨90, [1], [(90, 1, [])]⟩, ⟨10, [1000], [(30, 100, [])]⟩], cap := 900 }),
  ("lane owner gives the whole cap", { ps := [⟨10, [], [(30, 0, [])]⟩, ⟨90, [1], [(90, 1, [])]⟩], cap := 100, tf := [(0, 100, 100)], sec := some (100, [7], []), ln := some 0 }),
  ("members, two refund fps", { ps := [⟨50, [9], []⟩, ⟨90, [1], [(90, 1, [])]⟩], cap := 9, tf := [(0, 9, 0)], fj := 2 }),
  ("cap share with an honest-looking peer", { ps := [⟨50, [9], []⟩, ⟨20, [1], [(20, 1, [])]⟩], cap := 9, tf := [(0, 9, 0)] })]
def main : IO Unit := do
  let r V off s := run Tr.o (fun i => Tr.o.H 999 [i]) V off s; let go off s := s!"{(r (.inl XS) off s).1} | {(r (.inr XD) off s).1}"
  for (n, s) in flows ++ nw ++ giftCases do IO.println s!"{n} | {go [] s}"
  for (n, c, s) in atks do IO.println s!"atk {n} | {go [] s} || off {repr c} | {go [c] s}"
  let l := ((List.range 60).filterMap rnd).map (go []); IO.println s!"random parts: {l.eraseDups.map fun x => (x, l.count x)}"
  -- every part draws the same fresh word z; asks that differ in one payee, amount or share have no word in common
  let b (t v x : Nat) : Sc := { ps := [⟨10, [30], [(1010, 30 - x, [])]⟩, ⟨20, [40], [(t, v, [(0, x)]), (1020, 38 + x - v, [])]⟩] }
  for V in [.inl XS, .inr XD] do let u := (r V [] (b 30 50 20)).2; IO.println s!"one z: words {u.length}, distinct {u.eraseDups.length}, shared {[b 40 50 20, b 30 51 20, b 30 50 21].map fun s => ((r V [] s).2.filter u.contains).length}"
