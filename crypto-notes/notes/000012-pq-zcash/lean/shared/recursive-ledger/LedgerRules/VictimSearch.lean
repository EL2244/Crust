import LedgerRules.HostileMoves
namespace LedgerRules.ChainCircuits
variable (d : Dial) (E : Env FT) (S : Scn) (w : World d.c)
def pkV : FT := pkOf d.c E (0, 0)
def notesTo (pk : FT) (bs : List (Body FT)) : List (Note FT) :=
  let lv := bs.flatMap (·.leaves)
  (zero oF :: adv 4 :: bs.flatMap fun b => b.pairs.map (·.2) ++ b.As).eraseDups.flatMap fun psi =>
    ([0, 1, 2, 3, 9].map fun v => (⟨pk, psi, adv 7, v⟩ : Note FT)).filter fun m => lv.contains (m.cm oF)
def hplan (k : PK FT) (x : Nat) (ins : List (Note FT)) (outs : List (FT × Nat)) (cap coin : Nat) (chg : FT) (z : Nat) : Option (Plan FT) :=
  build oF { d.P with own := false } box (fun _ => 0) (fun _ => true) (fun _ => k) x ⟨ins.map ((0, 0), ·), outs.map fun y => (y.1, y.2, adv 7),
    sumV ins - (outs.map fun y => (y.2 : Int)).sum - cap, cap, chg, [], ⟨coin, 0⟩⟩ (adv z) |>.map fun p =>
  { p with q := { p.q with cells := p.q.cells.map fun c => { c with acts := c.acts.map fun y => if y.sp then y else { y with nt := { y.nt with rcm := adv 7 } } } } }
/-- offer forms above tip t after the moves pre; keep one form for each effect; pay the victim's notes in -/
def offer (t : Nat) (name : String) (pre : List (Move d.c)) (fs : List (String × List Form)) : List (Macro d.c) :=
  match run E w pre with
  | none => []
  | some w1 => (fs.foldl (fun (a : List (List FT) × List (Macro d.c)) (s, l) =>
      let b : Blk FT := [Pack.sort oF d.P (l.map fun f => (f.b, f.n, f.anc))]
      if ((w1.nodes[t]?).bind fun n => d.c.apply n.st b).isNone then a else
      let st := (l.flatMap (·.steps d)).filter fun x => (runSteps E w1 (some w1.K) w1.KS w1.KF [x]).isSome
      match (step E w1 (.forge t b st)).filter (·.nodes.length > w1.nodes.length) with
      | none => a
      | some w2 =>
        let key := (dPack b.flatten).words.filter (fun x => !l.any fun f => f.b.As.contains x || f.b.cmF == x) ++
          (((w2.nodes.getLast?.map fresh).getD []).flatMap fun x => oF.num x.head.pub :: oF.num x.head.fee :: oF.num x.head.ext.till ::
            x.mv.ins.map (Note.cm oF) ++ (x.mv.outs ++ x.mv.chg).map fun y => oF.num y.2) ++
          l.flatMap fun f => oF.num f.b.x.toNat :: (if (f.fill d).b.cmF == f.b.cmF then [] else [f.b.cmF]) ++ f.ws.map (·.1.kF)
        if a.1.contains key then a else
        let ns := (notesTo (pkV d E) (l.map (·.b))).filter (·.v != 0); let id := w1.nodes.length
        (key :: a.1, (s!"{name} {s} @{t}", pre ++ .forge t b st :: ns.zipIdx.flatMap fun (m, i) =>
          [.deliver (0, 0) m id, .credit (0, 0) (.got (w1.got.length + i)) 0 id]) :: a.2)) ([], [])).2
/-- a plan of the victim's au pressed over the ranges rs -/
def ranged (p : Plan FT) (rs : List (Nat × Nat)) (fit : Bool) (f : Form) : List (SReq FT) × Form :=
  let rg (k : Nat) := (rs.find? fun r => r.1 ≤ k ∧ k < r.2).getD (if fit then (k, k + 1) else rs.headD (0, 0))
  let ws : Ws := (f.ws.zip p.q.cells).zipIdx.map fun ((y, c), k) =>
    ({ y.1 with al := alOf oF d.P c.z (.ofNat (rg k).1) (.ofNat (rg k).2) }, { y.2 with lo := .ofNat (rg k).1, hi := .ofNat (rg k).2 })
  let f := Form.seal d false (fun _ l => l) { f with ws }
  (rs.map fun r => ⟨f.b.toHd, r.1, (p.q.cells.drop r.1).take (r.2 - r.1), [], none⟩, f)
def hostile (mu : Bool) : List (Macro d.c) := (tips S w).flatMap fun t => match w.nodes[t]? with
  | none => []
  | some n =>
    let P := d.P; let a := archM d n.chain; let len := n.chain.length; let x := P.x len
    let bs := (n.chain.flatMap (List.flatten ·)).map (·.1); let X := kX.pk oF P; let Vk := pkV d E; let kV : PK FT := { keys d.c E 0 (0, 0) with hk := adv 2 }
    let named : List (Note FT) := (w.names.filterMap (·.note)).filter fun m => can E w.K (dNote m)
    let own := ((notesTo X bs ++ named.filter (·.pk == X)).eraseDups.filter (·.v != 0)).take (if S.notes == 0 then 4 else 2) ++ [⟨X, adv 4, adv 7, 3⟩]
    let vic := if S.pak || S.host || S.job then (named.filter fun m => m.pk == Vk && m.v != 0).take 2 else []
    let ancs := [len, len - 1, len - P.E, len - 2 * P.E, len - 3 * P.E].eraseDups
    let tabs : Tab d.c := w.packL.flatMap (·.1.tab) ++ w.KF
    let stale := ((tabs.flatMap fun y => match y.2 with
      | Wit.v _ v => (v.pos.filter fun p => !p.sp && p.f != zero oF).map fun p => (v.rho, v.tr, v.gr, p.x, p.f, p.v)
      | _ => []).filter fun y => E.knows w.K y.1 && E.knows w.K y.2.2.2.1).eraseDups.take 2
    let words := ((w.packL.flatMap fun k => List.flatMap (fun (y : Body FT × Nat × FT) => y.1.pairs.flatMap fun g => [g.1, g.2]) k.1.pack) ++
      vic.flatMap fun m => [x, x + 1].map fun j => nfOf P A0 (PK.mkk oF P kV m) (.ofNat j)).eraseDups.take 4
    let nk (p : Plan FT) (_ : Nat) := if p.au == kV.au then kV.nk else kX.nk
    let up (m : Nat) (f : Form) := (s!"a{m}", f) :: if m == len || !mu then [] else (lifted d a len f).toList.map (s!"*lift a{m}", ·)
    let base (p : Plan FT) (chg : FT) (ns : List Nat) := ns.flatMap fun m => (forms d a (nk p) p 0 m).flatMap fun f =>
      up m ((f.v (f.ws.length - 1) fun v => { v with kF := kTo chg }).seal d false fun _ l => l)
    let go (nm : String) (p : Option (Plan FT)) (chg : FT) (ns : List Nat) := p.toList.flatMap fun p =>
      offer d E w t nm [] ((base p chg ns).flatMap fun (s, f) => (variants d mu stale words true f).map fun (s', g) => (s ++ " " ++ s', [g]))
    let c := 2 * w.t
    [(s!"epoch@{t}", (List.range P.E).map fun i => Move.mine (if i == 0 then t else w.nodes.length + i - 1) [])].filter (fun _ => P.E > 1) ++
    ([[(Vk, 1)], [(X, 2)], [(Vk, 1), (Vk, 2)]].zipIdx.flatMap fun (o, i) => go s!"deposit{i}" (hplan d kX x [] o 1 c X w.t) X [len]) ++
    go "deposit chg" (hplan d kX x [] [(X, 1)] (1 + w.t % 2) c Vk w.t) Vk [len] ++
    (own.zipIdx.flatMap fun (m, i) => go s!"cash own{i}" (hplan d kX x [m] [] 0 0 X 1) X ancs ++
      [1, 2].flatMap fun z => go s!"pay own{i} z{z}" (hplan d kX x [m] [(Vk, min z m.v.toNat)] (m.v.toNat - z) 0 X z) X [len]) ++
    (offer d E w t "two deposits" [] [("", [c, c + 2, c + 4].flatMap fun c => ((hplan d kX x [] [(X, 1), (X, 1), (Vk, 2)] 1 c Vk c).toList.flatMap
      fun p => (base p Vk [len]).map (·.2)))]) ++
    (vic.zipIdx.flatMap fun (m, i) => go s!"steal{i}" (hplan d kV x [m] [] 0 0 X 1) X [len]) ++
    (w.planL.flatMap fun (r, i) => if r.txid.isNone then [] else offer d E w t s!"reform r{i}" [] (ancs.flatMap fun m => [0, r.req.cap].eraseDups.flatMap fun fee =>
      (forms d a (fun j => (keys d.c E r.p (0, j)).nk) r.plan fee m).flatMap fun f => (variants d mu [] words false f ++ if S.job then variants d mu [] [] true f else []).map
        fun (s, g) => (s!"a{m} fee{fee} {s}", [g]))) ++
    ([(⟨Vk, adv 4, adv 7, 2⟩ : Note FT)].map fun m => ("deliver fake", [Move.deliver (0, 0) m t, .credit (0, 0) (.got w.got.length) 0 t])) ++
    ((own.take 1).map fun m => ("deliver own", [Move.deliver (0, 0) m t, .credit (0, 0) (.got w.got.length) 0 t])) ++
    if !S.host || !mu then [] else
    (vic.flatMap fun m => match hplan d kV x [m] [] 0 0 X 1, hplan d kV x [m] [(Vk, m.v.toNat)] 0 0 Vk 1 with
      | some p, some q =>
        offer d E w t "*false cells" [.pressX 0 { q.q with hd := p.q.hd }] ((forms d a (nk p) p 0 len).map fun f => ("", [f])) ++
        ((forms d a (nk p) p 0 len).flatMap fun f => let (qs, f) := ranged d p [(0, 1)] false f
          offer d E w t "*kind flip" (qs.map fun q => .pressX 0 { q with cells := q.cells.map fun c =>
            { c with acts := c.acts.map fun y => { y with sp := false } } }) [("", [f])])
      | _, _ => []) ++
    ((hplan d kV x vic [(Vk, 9)] 0 3 X 1).toList.flatMap fun p => (forms d a (nk p) p 0 len).flatMap fun f =>
      let (qs, g) := ranged d p [(0, p.q.cells.length)] false f
      offer d E w t "*two signers" (qs.flatMap fun q => [.pressX 0 q, .pressX 1 { q with tau := some p.au }]) [("", [g])] ++
      offer d E w t "*one signer" (qs.map fun q => .pressX 0 q) ((variants d mu [] [] false g).map fun (s, h) => (s, [h]))) ++
    [1, 2, 3, 4].flatMap fun z => (hplan d kV x vic [(Vk, if z == 4 then 1 else 3)] 1 0 X z).toList.flatMap fun p => (forms d a (nk p) p 1 len).flatMap fun f =>
      let c := p.q.cells.length
      let fe (q : SReq FT) (h : U × U → U × U) := { q with cells := q.cells.map fun c => { c with fee := c.fee.map fun y => (y.1, y.2.1, h y.2.2) } }
      let rs := (List.range c).flatMap fun lo => (List.range (c - lo)).map fun i => (lo, lo + i + 1)
      (rs.map ([·]) ++ rs.flatMap fun r => (rs.filter (·.1 > r.1)).map ([r, ·])).flatMap fun l => [true, false].flatMap fun fit =>
        let (qs, g) := ranged d p l fit f
        let conds := p.q.cells.zipIdx.flatMap fun (cl, j) => (cl.acts.zipIdx.filter (!·.1.sp)).filterMap fun (y, i) =>
          (g.ws[(j + 1) % c]?).map fun v => (⟨j, i, v.1.prev, cl.as oF P p.au, y.nt, y.th⟩ : Cond FT)
        let bad := conds.map fun y => { y with nt := { y.nt with v := 5 } }
        let out (q : SReq FT) (l : List (Cond FT)) := { q with conds := l.filter fun y => y.j < q.lo || q.hi ≤ y.j }
        ([("", id), (" cond", fun q => { q with conds }), (" cond1", (out · conds)), (" cond2", (out · (conds ++ conds))), (" badcond", (out · bad)),
          (" w", (fe · fun y => (y.1 + 1, y.2))), (" cap", (fe · fun y => (y.1, 0))), (" vbal", fun q => { q with hd.vbal := 0 }), (" vbal+1", fun q => { q with hd.vbal := q.hd.vbal + 1 }),
          (" n", fun q => { q with hd := { q.hd with n := 0 } })] : List (String × (SReq FT → SReq FT))).flatMap fun (s, h) =>
          offer d E w t s!"*press {l} fit{fit}{s}" (qs.map fun q => .pressX 0 (h q)) [("", [g])]
/-- short: integrity and spending only. The long list omits delegAll, order and syncList. HostCore.table proves that the design loses the first two, and the third unless it has a list service. -/
def gamesOf (short : Bool) := if short then [Game.balance, .oneSpend, .supply, .phantom, .authority, .once, .nm, .graft, .twin, .refee, .key,
  .spend, .burn, .receive, .roadblock] else ((Game.all.erase .delegAll).erase .syncList).erase .order
def gen (mu : Bool) : List (Macro d.c) := honestMoves E S (kX.pk oF d.P) w ++ hostile d E S w mu
/-- depth-first; at most mu moves marked * (changed forms, hostile presses) on a path; stop: first win on fresh coins -/
partial def walk (games : List Game) (stop : Bool) (i n : Nat) (mu dep : Nat) (w : World d.c) (p : List String) (f : Found) : Found :=
  if dep == 0 then f else (gen d E S w (mu > 0)).zipIdx.foldl (fun f ((s, ms), j) =>
    if j % n != i || (stop && f.hits.any (·.2.1 == .fresh)) then f else match run E w ms with
    | none => f
    | some w' => if (w'.ev.take (w'.t - w.t)).all (fun e => okEv e || match e with | .credit .. => ms.length > 1 | _ => false) then
        walk games stop 0 1 (if s.contains '*' then mu - 1 else mu) (dep - 1) w' (s :: p) (check E games w w' (s :: p) f)
      else check E [.pay, .faithful] w w' (s :: p) f) f
/-- opening: keys shown, then S.notes notes paid to (0,0) and one to the coalition -/
def opened0 : Option (World d.c) := do
  let w ← run E (World.start d.c) (opening S)
  let k := keys d.c E 0 (0, 0)
  let w := if S.host then { w with K := [k.au, k.bl, k.hk] ++ w.K } else w
  let p ← hplan d kX 0 [] ((kX.pk oF d.P, 2) :: (List.range S.notes).map fun i => (pkV d E, 2 + i)) 0 2 (kX.pk oF d.P) 0
  let m ← (offer d E w 0 "" [] [("", (forms d (archM d []) (fun _ => kX.nk) p 0 0).map (·.seal d false fun _ l => l))]).head?
  run E w m.2
def cks : List Ck := [.anc, .xe, .link, .cell, .new1, .newOk, .keep, .rho, .clrU, .hasU, .x1, .wmax, .capw, .fee, .cmF, .rng, .g0, .g1, .path, .clr, .kind, .vzero, .gapIn, .gapLo, .gapHi, .gapMk, .gapAt, .cover, .sOpen, .sLo, .sHi, .sSig, .liftAn, .liftIn, .count, .nodup, .vbal, .branch, .expiry, .idx, .known, .age, .p0, .p1, .room, .coverV, .coverS, .lnOnce, .lnFund, .lnPool, .mint, .one, .dCell, .dLen, .dTmp, .dNet, .dVirt, .dFor, .dDup, .dSome, .wPk, .wLeaf, .wSpent, .i_pk_o, .i_mk_nk, .i_mk_psi, .i_psi, .i_pad_rho, .i_a, .i_a_kind, .i_f_k, .i_f_w, .i_f_cap, .i_L_s, .i_L_rho, .i_L_owed, .i_L_x, .i_rk_o, .i_al_rng, .i_cmF_A, .i_m_memo, .i_m_vbal, .i_m_ctx, .i_m_lane, .i_m_n, .i_msg_rng, .i_an_e, .i_nf_j, .slot 5, .slot 1, .slot 77]
structure Case where
  S : Scn
  (C lgE L : Nat)
  win : U := 0
  mu : Nat := 1
  vt : Bool := false
  pt : Bool := false
  pre : List String := []   -- moves played first, by the start of their names
def Case.dial (s : Case) (r : Refs) (two : Bool) (off : Option Ck) : Dial :=
  ⟨{ C := s.C, lgE := s.lgE, L := s.L, lag := if two || s.lgE < 2 then 0 else s.L, dI := 3, room := 8, dH := 5, MAX := 9, maxN := 3, win := s.win, own := !r.2.2
     vt := if s.vt then virtLock 2 1 else .empty, off := fun c => off == some c }, two, if two then 8 else 16, s.pt, r⟩
def cases : List Case := let p (n : String) : Scn := { name := n, depth := 2, honest := false }
  [⟨p "payer", 2, 0, 0, 0, 1, false, false, []⟩, ⟨p "payer-C1", 1, 0, 0, 0, 1, false, false, []⟩,
   ⟨{ name := "pool", depth := 2, rich := true, fork := 2, merge := true }, 2, 1, 1, 0, 1, false, false, []⟩,
   ⟨{ name := "job", depth := 2, job := true, seeds := true }, 2, 0, 0, 0, 1, false, false, []⟩,
   ⟨{ name := "host", depth := 2, host := true, notes := 2 }, 2, 1, 1, 0, 1, false, false, []⟩,
   ⟨{ name := "host-C1", depth := 1, host := true, notes := 2 }, 1, 0, 0, 0, 1, false, false, []⟩,
   ⟨{ name := "window", depth := 2, host := true }, 2, 0, 0, 2, 1, false, false, ["pay n", "empty", "empty", "empty"]⟩,
   ⟨p "spent", 2, 0, 0, 0, 1, false, false, ["cash own0", "empty"]⟩, ⟨p "spent-long", 2, 0, 0, 0, 1, false, false, ["cash own0", "empty", "empty", "empty"]⟩,
   ⟨p "spent-E4", 2, 2, 1, 0, 1, false, false, ["epoch", "cash own0 a5"]⟩, ⟨p "spent-E4-early", 2, 2, 1, 0, 1, false, false, ["cash own0", "empty", "empty", "empty"]⟩,
   ⟨p "spent-E2", 2, 1, 0, 0, 1, false, false, ["cash own0", "epoch", "epoch"]⟩,
   ⟨{ name := "pending", depth := 2, host := true, job := true, rich := true }, 2, 1, 1, 0, 1, false, false, ["pay n"]⟩,
   ⟨p "early-index", 2, 2, 1, 0, 1, false, false, ["cash own0", "empty", "empty", "empty", "deposit1", "cash own0 a6 *e,x-1", "epoch", "epoch", "epoch"]⟩,
   ⟨p "quad-spent", 2, 0, 0, 0, 1, false, true, ["empty", "cash own0 a2", "empty"]⟩,
   ⟨{ p "zero-u" with notes := 0 }, 2, 0, 0, 0, 1, false, false, ["pay own0 z1 a1 *rho on 0", "deposit1"]⟩,
   ⟨p "twice", 2, 0, 0, 0, 2, false, false, []⟩, ⟨{ name := "virtual", depth := 2, host := true }, 2, 0, 0, 0, 2, true, false, []⟩,
   ⟨{ name := "quad-pool", depth := 2, rich := true, fork := 2, merge := true, job := true }, 2, 2, 2, 0, 1, false, true, ["cash own0", "epoch", "pay n", "empty", "empty"]⟩,
   ⟨{ name := "quad-aged", depth := 2, rich := true, notes := 2 }, 2, 2, 2, 0, 1, false, true, ["epoch", "cash own0", "epoch", "epoch", "empty"]⟩,
   ⟨{ name := "lag-pool", depth := 2, rich := true, fork := 2, merge := true, job := true }, 2, 2, 2, 0, 1, false, false, ["pay n", "epoch", "deposit B", "empty", "empty"]⟩,
   ⟨{ name := "all", depth := 1, rich := true, fork := 3, merge := true, job := true, host := true, notes := 2, seeds := true }, 2, 1, 0, 0, 1, false, false, []⟩,
   ⟨{ name := "all-quad", depth := 1, rich := true, fork := 3, merge := true, job := true, pak := true, notes := 2 }, 2, 2, 1, 0, 1, false, true, ["epoch"]⟩,
   ⟨{ name := "all-C1", depth := 1, rich := true, fork := 2, merge := true, host := true, notes := 2, tape := true }, 1, 1, 0, 0, 1, false, true, []⟩,
   ⟨p "ground", 2, 0, 0, 0, 1, true, false, ["pay own0 z1 a1 *lock ground", "empty"]⟩,
   ⟨p "root-again", 2, 0, 0, 0, 2, true, false, ["pay own0 z1 a1 *root coin", "empty"]⟩,
   ⟨p "root-again-quad", 2, 1, 0, 0, 2, true, true, ["pay own0 z1 a1 *root coin", "epoch", "pay own0 z1 a4 *old lock coin"]⟩,
   ⟨{ name := "window-lag", depth := 2, rich := true, job := true, merge := true }, 2, 2, 2, 2, 1, false, true, ["pay n", "epoch", "epoch", "empty"]⟩]
def Case.start (s : Case) (d : Dial) (E : Env FT) : Option (World d.c) := (opened0 d E s.S).bind fun w =>
  s.pre.foldlM (fun w p => ((gen d E s.S w (p.contains '*')).find? (·.1.startsWith p)).bind fun m => run E w m.2) w
/-- a random path: any number of changed forms; each step draws with equal chance from gen with changed forms, gen without them, or honest moves only -/
partial def stroll (d : Dial) (E : Env FT) (S : Scn) (g : StdGen) (dep : Nat) (w : World d.c) (p : List String) (f : Found) : Found :=
  if dep == 0 then f else
  let (b, g) := randNat g 0 2; let l := gen d E S w (b == 0); let l := if b == 2 then honestMoves E S (kX.pk oF d.P) w else l
  let (i, g) := randNat g 0 (l.length - 1)
  match l[i]?.bind fun m => (run E w m.2).map (m.1, ·) with
  | none => stroll d E S g (dep - 1) w p f
  | some (s, w') => if fair .any w' then stroll d E S g (dep - 1) w' (s :: p) (check E (gamesOf false) w w' (s :: p) f) else f
def env (r : Refs) : Env FT := { ftEnv accts3 [.chain, .pool, .prover 0] with knows := knows r.1 }
def runOne (r : Refs) (two : Bool) (off : Option Ck) (s : Case) (dep : Nat) (i : Nat := 0) (n : Nat := 1) (short := false) : Option Found :=
  let d := s.dial r two off; let E := env r; let games := gamesOf short
  (s.start d E).map fun w => walk d E s.S games off.isSome i n s.mu dep w [] (check E games (World.start d.c) w [] {})
end LedgerRules.ChainCircuits
