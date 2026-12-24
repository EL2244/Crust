import LedgerRules.CoreGame
import LedgerRules.QuadHistorySlot
import LedgerRules.VirtualLockStep
import LedgerRules.NodeCore
import LedgerRules.GameSearch
import Std.Data.HashMap
/-! Hostile moves for the recursive design. Test harness, not part of the definitions.
    The generator does not read P.off: it offers every form, the machine keeps what R, apply and knowledge allow. -/
namespace LedgerRules.ChainCircuits
def oF : Ops FT := { ftOps with num := fun k => if k = 0 then .mk 0 0 [] else if k = 2 ^ 256 - 1 then .mk (0 - 1) 0 [] else if 0 ≤ k ∧ k < 1000000 then .mk (mix 4 k.toNat.toUInt64) 0 [] else ftOps.num k }
abbrev Memo := IO.Ref (List (List FT × Std.HashMap UInt64 Bool))
partial def kn : FT → StateM (Std.HashMap UInt64 Bool) Bool
  | .mk h k as => do
    if k == 0 then return true
    if let some b := (← get)[h]? then return b
    let b ← if k == 2 then as.allM kn else pure false
    modify (·.insert h b); return b
unsafe def knowsU (r : Memo) (K : List FT) (t : FT) : Bool := unsafeBaseIO <| r.modifyGet fun l =>
  let (m, l) := match l.partition (ptrEq ·.1 K) with
    | ((_, m) :: _, l) => (m, l) | (_, l) => (K.foldl (fun m x => m.insert x.h true) {}, l.take 2)
  let (b, m) := (kn t).run m
  (b, (K, m) :: l)
/-- FT.known with tables kept between calls -/
@[implemented_by knowsU] def knows (_ : Memo) (K : List FT) (t : FT) : Bool := FT.known K t
def adv (i : Nat) : FT := .atom 0 9 i 0
abbrev A0 := val oF
abbrev VW := VWit FT U Bool
abbrev Ws := List (VW × SWit FT U Bool)
structure Form where
  b : Body FT
  n : Nat
  anc : FT
  ws : Ws
  ls : List (LWit FT U Bool) := []
  hb : List (Bool × FT × U) → Option (List (Row FT U Bool)) := fun _ => none     -- history rows at the form's first anchor
abbrev Refs := Memo × IO.Ref (Std.HashMap USize (List (Blk FT) × NonScalar)) × Bool     -- true: change as its own output
structure Dial where (P : Par) (two : Bool) (K : Nat) (pt : Bool) (r : Refs)
variable (d : Dial)
abbrev Dial.H1 := hGap d.P d.two d.K
/-- pt: slot hQuad in place of hGap -/
def Dial.H : Hist := if d.pt then hQuad d.P d.two false 2 d.P.C d.K else d.H1
abbrev Dial.A := Arch FT (d.H.S FT)
@[noinline] def force (f : Unit → α) : BaseIO α := pure (f ())
unsafe def archU (ch : List (Blk FT)) : d.A := match ch with
  | [] => Arch.init oF d.P d.H
  | b :: r => unsafeBaseIO do
    if let some x ← d.r.2.1.modifyGet fun m => (m[ptrAddrUnsafe ch]?, m) then return unsafeCast x.2
    let a ← force fun _ => (archU r).push oF d.P d.H b
    d.r.2.1.modify fun m => (if m.size > 20000 then {} else m).insert (ptrAddrUnsafe ch) (ch, unsafeCast a); return a
/-- arch with a table kept between calls -/
@[implemented_by archU] def archM (ch : List (Blk FT)) : d.A := arch oF d.P d.H ch
/-- the node without the parts -/
abbrev Dial.c : Core FT := let s := coreV oF d.P true d.H (fun _ => 0) (archM d)
  { coreAt oF d.P d.H (fun _ => 0) (archM d) with
    docPack := s.docPack, docBlk := s.docBlk, agg := s.agg, mkBlk := s.mkBlk, apply := s.apply, claims := s.claims }
example : d.c = coreV oF d.P true d.H (fun _ => 0) (archM d) := rfl
def kX : PK FT := pak oF box (adv 0) 0
def setAt (l : List α) (i : Nat) (f : α → α) : List α := l.zipIdx.map fun (x, j) => if i == j then f x else x
/-- recompute pairs and cmF from the witnesses -/
def Form.fill (f : Form) : Form :=
  let ps := (f.ws.flatMap fun w => w.1.pos.map fun y => (y.g0 A0 d.P d.H w.1.rho w.1.e, y.g1 A0 d.P d.H w.1.rho w.1.e)).take f.b.n.toNat
  let cmF := match f.ws.getLast?, f.b.As.getLast? with
    | some w, some a => cmOf A0 w.1.kF (u A0 d.P .i_cmF_A a) (w.1.w - f.b.fee) | _, _ => zero oF
  { f with b := { f.b with pairs := ps, cmF } }
/-- recompute the cell words; lie changes the opening that a cell is given of the one before -/
def Form.seal (keepS : Bool) (lie : VW → Link FT U Bool → Link FT U Bool) (f : Form) : Form :=
  let f := f.fill d
  let r := f.ws.zipIdx.foldl (fun (a : Ws × List (Link FT U Bool)) (w, k) =>
    let v := { w.1 with prev := match a.2.getLast? with | some l => lie w.1 l | none => { w.1.prev with owed := false } }
    let l := v.link A0 d.P (f.b.vpub oF d.P f.anc k)
    (a.1 ++ [(v, { w.2 with rest := l.rest A0 d.P, al := v.al })], a.2 ++ [l])) ([], [])
  let ws := setAt r.1 0 fun w => match r.2.getLast? with
    | some l => ({ w.1 with prev := if keepS then { l with s := w.1.prev.s } else l }, w.2) | none => w
  { f with ws, b := { f.b with As := r.2.map (Link.cell A0 d.P) } : Form }.fill d
def Form.steps (f : Form) : List (Stp FT) := f.ws.zipIdx.flatMap fun (w, k) =>
  [.own (.v (f.b.vpub oF d.P f.anc k)) (.v f.ls w.1), .own (.s (f.b.spub oF d.P k)) (.s w.2)]
def Form.v (f : Form) (k : Nat) (g : VW → VW) : Form := { f with ws := setAt f.ws k fun w => (g w.1, w.2) }
def Form.p (f : Form) (j : Nat) (g : Pos FT U Bool → Pos FT U Bool) : Form := f.v (j / d.P.C) fun w => { w with pos := setAt w.pos (j % d.P.C) g }
def Form.all (f : Form) : List (Pos FT U Bool × Nat) := (f.ws.flatMap (·.1.pos)).zipIdx.take f.b.n.toNat
def kTo (pk : FT) : FT := kOf A0 (adv 7) pk
/-- history rows, true and false -/
def rows1 (a : d.A) (n : Nat) (ps : List (Bool × FT × U)) : List (List (Row FT U Bool)) :=
  let vs := a.views.take n; let P := d.P
  match d.H1.build oF vs ps with
  | some r => [r]
  | none =>
    let idle := (d.H1.build oF [] []).getD []
    let other := (d.H1.build oF vs (ps.map fun p => (p.1, adv 3, p.2.2))).getD idle
    let x := P.x n; let files := (List.range (x - d.two.toNat)).map (setOf P d.two vs)
    let mkOfRow (r : Row FT U Bool) := (((r.bs.drop 3).zip ps).find? (·.1)).map (·.2.2.1) |>.getD (zero oF)
    let near (s : Nat) (fl : Bool) := other.map fun r => let mk := mkOfRow r; let w := ofBits ((r.path.drop P.dF).map (·.1))
      if !(r.bs.drop 3).any id then r else
      let l := files.getD w []; let gs := gaps oF (sortW oF l); let nf := nfOf P A0 mk (.ofNat w)
      let j := (gs.findIdx? (inGap oF nf)).getD ((sortW oF l).idxOf nf + s); let g := gs.getD j (nf, nf)
      { r with ws := [g.1, g.2, mk], bs := [g.1 == zero oF || (fl && g.1 == nf), g.2 == zero oF || (fl && g.2 == nf)] ++ r.bs.drop 2
               path := pathOf oF DomainTagNumber.hn P.dF (gapLeaves oF l) j ++ r.path.drop P.dF }
    let late := (d.H1.build oF vs (ps.map fun p => (p.1, p.2.1, .ofNat (x - 1 - d.two.toNat)))).toList
    [idle, other, near 0 false, near 1 false, near 0 true, near 1 true,
     other.map fun r => { r with ws := [zero oF, zero oF, mkOfRow r], bs := [true, true] ++ r.bs.drop 2 }] ++ late ++
      late.map (·.map fun r => { r with bs := r.bs.set 2 true })
def rowsX (a : d.A) (n : Nat) (ps : List (Bool × FT × U)) : List (List (Row FT U Bool)) :=
  if !d.pt then rows1 d a n ps else match d.H.build oF (a.views.take n) ps with
  | some r => [r]
  | none => let b (f : Bool × FT × U → Bool × FT × U) := (d.H.build oF (a.views.take n) (ps.map f)).toList
    let ot := b fun p => (p.1, adv 3, p.2.2); let mk := ((ps.find? (·.1)).map (·.2.1)).getD (adv 3)
    let sw (k : Nat) := ot.map (·.zipIdx.map fun (r, i) => if i < k then { r with ws := r.ws.map fun y => if y == adv 3 then mk else y } else r)
    b (fun p => (false, p.2)) ++ ot ++ sw d.P.C ++ sw 99 ++ b fun p => (p.1, p.2.1, .ofNat (d.P.x n - 1 - d.two.toNat))
def forms (a : d.A) (nk : Nat → FT) (p : Plan FT) (fee n : Nat) : List Form :=
  match a.ancs[n]? with
  | none => []
  | some an => (List.range 9).filterMap fun i => do
    let ws ← p.wits oF d.P nk an (fun x => (a.find oF d.P n x).getD (noPath oF d.P)) (fun ps =>
      let r := rowsX d a n ps; if r.length == 1 then r[0]? else r[i]?) []
    guard (i == 0 || ws.any fun w => (rowsX d a n (w.1.pos.map fun y => (y.sp, y.mkk A0 d.P, y.b A0 d.P))).length > 1)
    pure ⟨p.body oF d.P d.H (d.P.x n) fee ws, n, an.word oF d.P, ws, [], d.H.build oF (a.views.take n)⟩
/-- changes of witnesses; stale = (rho, tr, gr, s, k, v) seen before -/
def mutW (stale : List (FT × FT × FT × FT × FT × U)) (f : Form) : List (String × Form) :=
  let L := f.ws.length - 1; let own := kTo (kX.pk oF d.P); let big : U := 0 - 1
  let outs := f.all.filter (!·.1.sp)
  [("", f), ("w+1", f.v L fun w => { w with w := w.w + 1 }), ("kF", f.v L fun w => { w with kF := own }),
   ("cap+1 fee", { f.v L (fun w => { w with cap := w.cap + 1 }) with b := { f.b with fee := f.b.fee + 1 } }),
   ("fee+1", { f with b := { f.b with fee := f.b.fee + 1 } }),
   ("fee>w", { f.v L (fun w => { w with cap := w.w + 1 }) with b := { f.b with fee := (f.ws.getLast?.map (·.1.w)).getD 0 + 1 } }),
   ("vbal+1", { f with b := { f.b with vbal := f.b.vbal + 1 } }),
   ("w=-1", { f.v L (fun w => { w with w := big }) with b := { f.b with vbal := f.b.vbal + (f.ws.getLast?.map (·.1.w)).getD 0 + 1 } }),
   ("e+2", { f with ws := f.ws.map fun w => ({ w.1 with e := w.1.e + 2 }, w.2) }),
   ("e,x+1", { f with b := { f.b with x := f.b.x + 1 }, ws := f.ws.map fun w => ({ w.1 with e := w.1.e + 1 }, w.2) }),
   ("e,x-1", { f with b := { f.b with x := f.b.x - 1 }, ws := f.ws.map fun w => ({ w.1 with e := w.1.e - 1 }, w.2) }),
   ("e-1", { f with ws := f.ws.map fun w => ({ w.1 with e := w.1.e - 1 }, w.2) }),
   ("x1", { f with ws := f.ws.map fun w => ({ w.1 with x1 := big, prev := { w.1.prev with x1 := big } }, w.2) }),
   ("w-1 vbal", { f.v L (fun w => { w with w := w.w - 1 }) with b := { f.b with vbal := f.b.vbal + 1 } }),
   ("rho on 0", { f with ws := f.ws.zipIdx.map fun (w, k) =>
      let pos := w.1.pos.map fun p => { p with r := false, x := if p.sp then p.x else adv 10 }
      ({ w.1 with rho := oF.H DomainTagNumber.r [adv 9, zero oF], tr := adv 9, gr := zero oF, cu := k == 0, pos }, w.2) }),
   ("own S", { f with ws := f.ws.map fun w => (w.1, { w.2 with au := kX.au }) }),
   ("own handles", { f with ws := f.ws.map fun w => ({ w.1 with pos := (w.1.pos.zip w.2.blinds).map fun y =>
      { y.1 with o := owOf A0 kX.au y.2 } }, { w.2 with au := kX.au }) })] ++
  (outs.flatMap fun (y, j) => [(s!"out{j}+1", f.p d j fun p => { p with v := p.v + 1 }), (s!"out{j} to X", f.p d j fun p => { p with f := own }),
    (s!"out{j}=-1", { f.p d j (fun p => { p with v := big }) with b := { f.b with vbal := f.b.vbal + y.v + 1 } }),
    (s!"w-1 out{j}+1", (f.p d j fun p => { p with v := p.v + 1 }).v L fun w => { w with w := w.w - 1 })] ++
    (outs.filter (·.2 < j)).map (fun (y', _) => (s!"out{j} same pad", f.p d j fun p => { p with x := y'.x })) ++
    stale.flatMap fun (rho, tr, gr, s, k, v) => [none, some k].flatMap fun k' =>
      let g := f.p d j fun p => match k' with | none => { p with x := s } | some k => { p with x := s, f := k, v }
      let g := if k'.isSome then g.v L fun w => { w with w := w.w + y.v - v } else g
      let c := j / d.P.C
      (s!"out{j} old s", g) :: [true, false].flatMap fun nw => (List.range 4).flatMap fun cl => [true, false].map fun nx =>
        (s!"out{j} old rho nw{nw} cl{cl} nx{nx}", (g.v c fun w =>
          { w with rho, nw, tr := if cl == 0 then w.tr else tr, gr := if cl == 0 then w.gr else gr, cu := if cl == 0 then w.cu else cl == 2
                   pos := w.pos.map fun p => { p with r := if cl == 0 then p.r else p.sp && cl == 3 } }).v (c + 1) fun w => { w with nw := nx })) ++
  (if !d.P.vt.on then [] else f.all.flatMap fun (y, j) =>      -- the slot: LOCK, ROOT, STEP over the position's own leaf
    let e := (f.ws.head?.map (·.1.e)).getD 0; let z := zero oF; let cm := y.cm A0 d.P z; let pt := [(false, z)]
    let lk (ka : FT) (n : U) : Rw FT := ⟨[adv 59, ka, cm, z], [n, 0, 0, 0], [true], pt⟩
    let st (x : U) (u : FT) : Rw FT := ⟨[adv 59, adv 57, u, A0.climb DomainTagNumber.vn (VirtSlotLock.lfOf A0 (VirtSlotLock.muOf A0 y.o (adv 57)) x 1) pt], [0, 1, 1, 0], [false], pt⟩
    [("lock", lk (adv (60 + f.n)) e), ("old lock", lk (adv 58) 0), ("root", st 0 z), ("step", st e cm)].flatMap fun (s, row) =>
      let g := f.p d j fun p => { p with vt := true, row }; let h := g.p d j fun p => { p with v := 0 }
      let coined (sp : Bool) : Form := let b := { h.b with coin := 200 + 2 * f.n, vbal := h.b.vbal - y.v }
        let gr := if sp then { y with v := 0 }.cm A0 d.P z else b.u oF
        { h with b, ws := h.ws.zipIdx.map fun (w, k) =>
          let pos := w.1.pos.map fun p => if p.vt then { p with sp, r := sp } else { p with r := false, x := if p.sp then p.x else adv 10 }
          let hist := (f.hb (pos.map (·.key A0 d.P e)) <|> f.hb (pos.map fun _ => (false, z, 0))).getD []
          ({ w.1 with rho := oF.H DomainTagNumber.r [adv 9, gr], tr := adv 9, gr, cu := !sp && k == 0, pos, hist }, w.2) }
      (if y.sp then [(s!"{s} coin", coined false), (s!"{s} ground", coined true)] else []) ++
      [(s!"{s}{j}", g), (s!"{s}{j} v0", h.v L fun w => { w with w := if y.sp then w.w - y.v else w.w + y.v })]) ++
  (f.all.filter (·.1.sp)).flatMap fun (y, j) =>
    let g := f.v (j / d.P.C) fun w => { w with rt := A0.climb DomainTagNumber.nd (y.cm A0 d.P w.rho) y.path }
    match f.ws[j / d.P.C]?, g.ws[j / d.P.C]? with
    | some w, some w' => if w.1.rt == w'.1.rt then [] else
      let low := ancOf A0 d.P w.1.e w'.1.rt w.1.hr w.1.sp; let pt := List.replicate (d.P.lgE + 2) (false, zero oF)
      [("fake rt", g), ("fake anchor", { g with anc := low }), ("fake lift", { g with ls := [⟨low, w.1.e, w.1.rt, w.1.hr, w.1.sp, pt⟩] }),
       ("fake sp", { g with ls := [⟨low, w.1.e, w.1.rt, w.1.hr, A0.climb DomainTagNumber.sp low pt, pt⟩] })]
    | _, _ => []
/-- true lifts from the form's anchor up to anchor n -/
partial def lifted (a : d.A) (n : Nat) (f : Form) : Option Form :=
  if n ≤ f.n then some f else do
    let m := min n (f.n + d.P.E); let l ← a.lift oF d.P f.n m
    lifted a n { f with n := m, anc := (← a.ancs[m]?).word oF d.P, ls := l :: f.ls }
/-- changes of the body alone -/
def mutB (words : List FT) (f : Form) : List (String × Form) :=
  let big := cmOf A0 (kTo (kX.pk oF d.P)) (adv 4) 9; let b := f.b
  ([("memo", { b with memo := [adv 5] }), ("till", { b with till := 9 }), ("coin", { b with coin := b.coin + 20 }),
    ("x+1", { b with x := b.x + 1 }), ("x-1", { b with x := b.x - 1 }), ("cmF", { b with cmF := big }), ("branch", { b with branch := 7 }), ("lane", { b with lane := adv 5 }),
    ("extra", { b with pairs := (b.pairs ++ (List.range d.P.C).map fun i => (adv (30 + i), adv (40 + i))).take (b.As.length * d.P.C) ++ [(big, adv 4)] })] ++
   (List.range b.pairs.length).flatMap fun j => (big :: adv 6 :: words).flatMap fun x =>
     [(s!"g0_{j}", { b with pairs := setAt b.pairs j fun g => (x, g.2) }), (s!"g1_{j}", { b with pairs := setAt b.pairs j fun g => (g.1, x) })]
  ).map fun (s, b) => (s, { f with b })
def lies : List (String × (VW → Link FT U Bool → Link FT U Bool)) :=
  [("", fun _ l => l), (" lie rho", fun w l => { l with rho := w.rho }), (" lie owed", fun _ l => { l with owed := false })]
def variants (mu : Bool) (stale : List (FT × FT × FT × FT × FT × U)) (words : List FT) (reseal : Bool) (f : Form) : List (String × Form) :=
  ("", f) :: if !mu then [] else List.map (fun y => ("*" ++ y.1, y.2)) <| mutB d words f ++ (mutW d stale f).flatMap fun (s, g) => if !reseal then [(s, g.fill d)] else
    (s ++ " keepS", g.seal d true fun _ l => l) :: (lies.take (if f.ws.length > 1 then 3 else 1)).map fun (t, l) => (s ++ t, g.seal d false l)
end LedgerRules.ChainCircuits
