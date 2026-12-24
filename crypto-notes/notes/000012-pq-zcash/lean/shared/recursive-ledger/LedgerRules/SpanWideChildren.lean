import LedgerRules.SpanChildVerifier
/-! Ids imp, wr, wc, dn: wide children (front, ring) and wide nodes, in the manner of the narrow child-verifier text. -/
namespace LedgerRules.BackendDecider.WideChildrenModel
open LedgerRules.ChainCircuits CompiledCircuits
def parG (key : E) : Nat → Bool → List E → M E
  | h + 1, rt, l => if l.length ≤ 2 ^ h then parG key h rt l else do call 0 64 (20 + 8 * rt.toNat) false (key ++ (← parG key h false (l.take (2 ^ h))) ++ (← parG key h false (l.drop (2 ^ h))))
  | 0, _, l => pure (l.headD [])
/-- one level: t columns of W words, f on each (words, points); the cap must be root -/
def opn2 {α} (l d t g W m : Nat) (root : E) (f : E → E → M α) : N (List α × E) := do
  let n := (g + t * d + 63) / 64; let w ← sq (n + 3); let b := (← (w.take n).zipIdx.mapM fun (x, i) => bits x (if i = 0 then g else 0)).flatten
  let mk := (← get).km; let ks ← (List.range 32).mapM fun i => kx mk i; let mut R := []; let mut rt := []; let mut c := ks[31]!
  for (b, j) in ((cut d b).take t).zipIdx do
    let x ← news W; let mut u ← kh ks[0]! (x ++ [← lin (l * 2 ^ 40 + j * 2 ^ d) (b.zipIdx.map fun (y, i) => ((2 ^ i).toUInt64, y))])
    for (y, o) in b.zipIdx do u ← if o + 1 < d then node 0 27 ks[o + 1]! u y else node (j / 16) (lfk j (8 * t)).2 c u y
    if j % 16 = 15 ∨ j + 1 = t then rt := rt ++ [u]; c := ks[31]! else c := u
    R := R ++ [← f x (← (List.range m).mapM fun s => lin (om (j * 2 ^ d / 2 ^ s)).a.toNat ((b.drop s).zipIdx.map fun (y, i) => (cb[i]!, y)))]
  (← add (← parG ks[31]! 4 true rt) root).forM (zero ·); pure (R, (w.drop n).take 3)
def rv : Ws := #[0xa181e7d66f5ff795, 0xb973d466f5c9d0ca, 0x5eed70a1716ac784, 0x461f4311ebfce0da]
def theta : Ws := #[0xb78381df676d4d1b, 0xfd6b7ae67ee16d1b, 0xb91a0f2e9713ec10, 0xb91a0f2e9713ec11]
def scF (c : U) (a : E) : M E := a.mapM (sc c)
def xp (s j : Nat) : U := (frob j (kf (2 ^ s).toUInt64)).a
/-- the child-verifier text at a wide shape (front, ring switch; plain): big = wr, wc (17 block bits, three levels), else dn (14, two) -/
def verW (big : Bool) (xs : E) (ids : List E) : N (List Cl) := do
  let n := fun (a b : Nat) => if big then b else a; let lt := n 3 6
  ab xs false; let m ← rd 4; let th ← iter 19 (fun p => mad p p) (← ch); let p := (← more false).take 3; let ks := (← more false) ++ (← more false)
  let ps ← iter (lt + 13) (fun p => mad p p) p; let r := (← [3, 4, 5].mapM fun b => do pure (k (← cst (fr b).toNat))) ++ ps.dropLast; let mu ← pows (ps.getLastD Z) 2; let mut tg := Z; let mut xz := []
  for a in r do let q ← els 2; let x ← ch; let w := [← add a x, ← mad x x a]; tg ← dot (w.zip q) tg; xz := xz ++ [x]
  let y ← els 7; let y := y ++ [← y.foldlM (fun s e => do let s ← add s e; mad s s) Z]; let g ← pows (← ch) 7; let h0 ← dot (y.tail.zip g.tail) y[0]!; let h ← els 765
  let s ← iter 9 (fun p => mad p p p) (← ch); discard (div O s[8]!)
  let h ← (cut 3 s).foldlM (fun h x => do let e := (← tens (mad · ·) x).flatten; (cut e.length h).mapM fun q => dot (q.tail.zip e.tail) q[0]!) (h.take 255 ++ h0 :: h.drop 255)
  let lag ← (List.range 256).mapM fun d => do div s[8]! (← add s[0]! (k (← cst (om d).a.toNat)))
  let mut t := h.getLastD Z; let mut x := []
  for _ in [0:lt + 15] do let q ← els 3; let c ← ch; t ← mad c (← mad c (← mad c q[2]! q[1]!) (← add t (← add q[1]! q[2]!))) q[0]!; x := x ++ [c]
  let gq := (x.drop (lt + 1)).reverse; let ub := x[lt]! :: x.take lt; let pt ← (gq[6]! :: x[lt]! :: gq.drop 10 ++ x.take lt).mapM (nt ·)
  let kq ← ks.mapM fun a => iter (lt + 12) (fun v => do pure (k (← mulk v[0]! v[0]!))) (k a); let ej ← eqT ((gq.drop 7).take 3) 6; let mut o := Z
  for j in (List.range 8).reverse do
    let u ← eqT ((th.drop j).take 3) 8; let ta ← eqT ((th.drop (j + 3)).take 2) 4
    let f ← (kq.zip u).mapM fun (a, b) => do prod ((← (pt.zip (a.drop j)).mapM fun (c, d) => add c d) ++ [b])
    let q ← (List.range 6).mapM fun b => do add (← add f[b]! f[6]!) (← scF (xp (5 - b) j) f[7]!)
    let v ← prod ((← dot (ej.zip q)) :: (← mle lag ((th.drop (j + 5)).take 8)) :: (← (List.range 6).mapM fun i => do nt (← scF (1 ^^^ xp (2 ^ i) j) gq[i]!)))
    o ← dot [(v, ← ta.zipIdx.foldlM (fun a (b, i) => do add a (← scF theta[i]! b)) Z), (o, g[1]!)]
  let v ← els 7; is [(o, ← mad v[0]! v[1]! v[2]!)] t; let ap ← pows (← ch) 9; let mu := [ap[9]!, ← mad mu[1]! ap[9]!, ← mad mu[2]! ap[9]!]
  t ← dot [(v[0]!, ap[1]!), (v[1]!, ap[2]!), (tg, mu[0]!)] v[2]!
  for q in [1, 2] do t ← dot [(v[2 * q + 1]!, ← mad mu[q]! v[2 * q + 2]! ap[3 * q]!), (v[2 * q + 2]!, ap[3 * q + 1]!)] t
  xz := xz.take 3 ++ xz
  t ← mad (← fold (xs.map k) (xz.take 3)) ap[8]! t
  let e ← eqT ((xz.drop 3).take 3) 8; let dw := (eq #[kf (fr 3), kf (fr 4), kf (fr 5)]).map (inv · |>.a); let dc ← (← mad mu[2]! e[0]!).mapM (sc dw[0]! ·)
  let d ← e.zipIdx.mapM fun (y, i) => do pure (← (← mad ap[6]! y).mapM (sc dw[i]! ·), ← mad ap[7]! y)
  let cf := [ap[3]!, ap[4]!, mu[1]!, ap[5]!, Z, Z, Z, Z, dc].rightpad 16 Z ++ d.map (·.1) ++ d.map (·.2)
  let (rl, t1) ← rounds 8 t; t := t1; let s0 ← prod rl; let s ← els 64; let sg := [← ch, (← more false).take 3]; let v1 ← elem
  t ← add (← add t v1) (← (List.range 64).reverse.foldlM (fun a j => do dot [(sg[j / 32]!, ← [0, 1, 2].mapM fun l => lin 0 (s.zipIdx.map fun (y, i) => ((dual[j]!)[i]!.a, y[l]!))), (a, a)]) Z)
  let (rr, t1) ← rounds 7 t; t := t1; let mut c ← eqT rr 106; let mut ru := m; let mut r0 := []; let mut Q := []
  if big then
    let nr ← rd 4; let p ← iter 17 (fun p => mad p p p) (← ch); let v := (← rd 4).take 3; let c' := c
    let (A, g) ← opn2 0 11 237 16 106 18 ru fun x s => do pure (← dot (c'.zip (x.map k)), s.map k)
    let g := (← pows g 238).tail; let (r, t1) ← rounds 4 (← dot ((v :: A.map (·.1)).zip g) t); t := t1; r0 := r; c ← eqT r 16; ru := nr; Q := (p :: A.map (·.2)).zip g
  let (c', r') := (c, ru); let rt ← rd 4; let sd := (← sq (n 198 196)).take (n 198 196); let gg := (← rd (n 739 1058)).dropLast
  let (A, g) ← opn2 (n 0 1) (n 12 10) (n 63 91) (n 17 14) (n 106 48) (n 15 14) r' fun x s => do pure (← dot (c'.zip (if big then cut 3 x else x.map k)), s)
  let g0 := (← pows g A.length).tail; let (r1, t1) ← rounds (n 5 4) (← dot ((A.map (·.1)).zip g0) t); let c1 ← eqT r1 (n 32 16)
  let (rb, t1) ← rounds 5 t1; let fin ← els (n 20 30); let z0 ← ch; hint 2 [k z0[2]!]; is [(k z0[2]!, k (← word))] O; let ze ← iter (n 4 5) (fun p => mad p p p) z0; let g2 := (← rd (n 736 1056)).dropLast
  let tb ← tens (mad · ·) ze; let a ← tfold ((step 32 31 g2).map k) tb; let b ← tfold fin tb; let io ← rb.mapM (nt ·); is [(a, ← prod io)] b; let io ← io.mapM (div O ·); let z1 ← add ze[1]! z0
  let (D, g) ← opn2 (n 1 2) (n 11 9) (n 21 32) (n 16 14) (n 96 48) (n 10 11) rt fun x s => do
    let v ← dot (c1.zip (cut 3 x)); let u ← prod (← (io.zip s).mapM fun (a, b) => add a (k b)); hint 3 [u, v, z0, z1]; let e ← elem; is [(u, v), (k e[1]!, z0), (k e[2]!, z1)] (k e[0]!)
    pure ([0, ← xr (← mulk s[5]! (← xr (← mulk s[5]! e[2]!) e[1]!)) e[0]!, 0], x, s)
  let g1 := (← pows g D.length).tail; let (ri, t1) ← rounds (n 7 6) (← dot ((D.map (·.1)).zip g1) t1); let (ra, t1) ← rounds (n 5 6) t1
  let rp := r0 ++ r1 ++ rb ++ ra.take 5; let rw := rp.take 1 ++ rr ++ rp.drop 1; let v2 ← elem
  let u ← prod (← eqPad (rw.take 3) (xz.take 3)); let mut wt ← mad (← mad (← mad u (← eqAt (rw.drop 3) 21)) ap[8]! v2) s0
  let mut z ← rw.mapM fun _ => elem; let mut a := Z
  for j in (List.range 64).reverse do
    if j = 0 then (z.zip rw).forM (fun (x, y) => is [(x, x)] y); z := rw else if j < 63 then z ← z.mapM fun x => mad x x
    let w ← [0, 2].mapM fun i => do add (k (← cst rv[i]!.toNat)) (← scF (rv[i]! ^^^ rv[i + 1]!) z[10]!)
    let f ← prod ((← eqPad (rl ++ ub) (z.take 9 ++ z.drop 19)) ++ [← mad z[11]! (← add w[0]! w[1]!) w[0]!, ← mle lag (z[9]! :: (z.drop 12).take 7)]); a ← dot [(f, sg[j / 32]!), (a, a)]
  wt ← add wt a
  let kp ← kap rp; let a0 ← prod ((← dot (← Q.mapM fun (p, g) => do pure (← prod (← (p.zip kp).mapM fun (a, b) => add a b), g))) :: r0)
  let e ← A.mapM fun x => do prod (← (x.2.zip (kp.drop r0.length)).mapM fun (a, b) => add (k a) b)
  wt ← add wt (← prod ((← dot (e.zip g0) a0) :: rp.drop r0.length)); let fe ← mle fin ra; if big then wt ← mad wt ra[5]! wt
  let ki ← kap ri; let ka ← kap ra; let ei ← eqT ri (n 96 48); let ea ← eqT ra (n 24 34)
  let cj ← (cut 2 sd).mapM fun s => do pure (← ki.zipIdx.foldlM (fun (u, a) (y, b) => do let a ← (if 0 < b then mulk a a else pure a); pure (← mad u (← add y (k a)), a)) (k s[0]!, s[1]!)).1
  let h := fun (v : List E) => (List.range 32).mapM fun i => dot ((step 32 i v).zip ea)
  let cj ← h cj; let gp ← h (gg.zipIdx.map fun (x, i) => [x, g2.getD i 0, 0])
  let e ← (D.zip g1).mapM fun ((_, x, s), g) => do
    let tb ← tens (fun a b => do pure (k (← mulk a[0]! b[0]!))) ((s.take 5).map k); let u ← dot ((x.map k).zip ei); let a ← tfold cj tb; let b ← tfold gp tb
    pure (← mad u a b, ← prod ((← ((s.drop 5).zip ka).mapM fun (a, b) => add b (k a)) ++ [g]))
  let e ← dot e; let pa ← prod ra; let pi ← prod ri; is [(← dot [(e, pa), (fe, wt)], pi)] t1
  pure [⟨gq.drop 6 ++ gq.take 6, [Z, Z, Z, ap[1]!, ap[2]!, O], [], s, rl, [], [], v1⟩, ⟨xz.drop 6, cf, ids, rw.drop 8, rw.take 8, [], [], v2⟩]
/-- y <= x < 2^16 without an adder -/
def ge (x y : Nat) : M Unit := do
  let f := fun w => do let r ← op .bits [w]; note (.e r 0 16); let b ← outs r 64; (b.drop 16).forM zero; pure (b.take 16)
  let a ← f x; zero (← (a.zip (← f y)).foldlM (fun l (a, b) => do xr (← mulk (← xr a b) (← xr l b)) l) 0)
/-- kind 0 imp (narrow, over dn), 1 wr (over pool objects), 2 wc, dn (over wr, wc); wide nodes test ranks here (band 2..2). The node: each child's proof on its header, then the fold of all claims into the accumulator of the own header; zk = pads -/
def textW (kind : Nat) (g : Nd) : M Unit := do
  let ⟨ids, nb, ib, nc, ic, zk⟩ := g; let ng := nb + 2; let pt := 2 * nb + 15 + ib
  [2, 3, 4, 5, 1, 0].forM (note <| .w ·); let own ← (List.range (13 + 3 * pt)).mapM var; let key := (own.drop 2).take 4; let mut C := []; let mut bind := []; let mut v2 := []
  if 0 < kind then ge own[1]! (← cst 2); ge (← cst 2) own[1]!
  for (pk, j) in ids.zipIdx do
    let o := 1000 * j + 1000; note (.s j); ((if kind = 0 then [] else List.range' (o + 500) pk.length) ++ [o + 1]).forM (note <| .w ·); let s ← if kind = 0 then pure [1] else (List.range' (o + 500) pk.length).mapM var
    let mix := fun (f : Nat → Nat) => lin 0 ((pk.zip s).map fun (i, b) => ((f i).toUInt64, b)); let id ← mix id; let w ← (List.range' o (58 + 6 * nc + 3 * ic)).mapM var; eqk w[0]! id
    eqk 1 (← s.tail.foldlM (fun r b => do is [(k r, k b)] Z; xr r b) s[0]!); (← add (w.drop 2) key).forM zero
    if 0 < kind then ge own[1]! w[1]!
    let h ← kh (← csts ka) w; let p := cut 3 (w.drop 10)
    let (c, t) ← ((if kind = 1 then ver else verW (kind = 2)) (1 :: h ++ [id, w[1]!, 0]) (← (List.range ib).mapM fun b => do pure (k (← mix (· / 2 ^ b % 2))))).run (← start key (2 ^ 54 + 2 ^ 40 + [4, 1, 2][kind]! * 2 ^ 32) w[1]!); note (.s j)
    C := C ++ ((⟨p.take (nc + 2), [], (p.drop (2 * nc + 10)).dropLast, (p.drop (nc + 2)).take nc, (p.drop (2 * nc + 2)).take 8, [], [], p.getLastD Z⟩ : Cl) :: c).map (·, j)
    bind := bind ++ t.st ++ (← xr id (← sc 256 w[1]!)) :: (c.take 1).flatMap (·.v); v2 := v2 ++ (c.drop 1).flatMap (·.v)
  let tr ← start key (6 * 2 ^ 54 + 2 ^ 40) (← xr own[1]! (← sc (2 ^ 20) own[0]!)); let mut pw := []; bind := bind ++ v2
  if zk then
    pw ← news (3 * pt); let a ← kh (← csts (dk "pq shielded testfp" #[])) pw; let t ← (List.range 15).mapM fun _ => word; let w ← news 12; bind := bind ++ t ++ (← kh (← csts (dk "pq shielded testfc" #[])) w)
    for q in [0:4] do is (((t.drop q).map k).zip ((w.drop 4).map k)) (k (← op .xor [w[q]!, a[q]!, t[11 + q]!]))
  let (bind', C', pw') := (bind, C, pw)
  let ((mu, r, t), _) ← (do ab bind' false; let mu ← pows (← ch) (C'.length - 1); pure (mu, ← rounds pt (← dot ((C'.map (·.1.v)).zip mu)) (cut 3 pw')) : N _).run tr
  let br := (r.drop ng).take nb; let sr := r.drop (ng + nb + 8); let e64 ← eqT ((r.drop 8).take 6) 64; let e32 ← eqT (sr.take 5) 32; let b64 ← eqT (br.take 6) 64
  let us ← C.mapM fun (x, j) => do
    note (.s j)
    let a ← if x.z = [] then eqPad x.row (r.take ng) else do
      let l ← (List.range 64).mapM fun i => do div x.s6 (← add x.z (k (← cst (om i).a.toNat)))
      pure ((← eqPad x.row (r.take 8)) ++ (← dot (l.zip e64)) :: (← eqPad [] ((r.take ng).drop 14)))
    let b ← if x.sel = [] then eqPad x.ids sr else do pure ((← dot (x.sel.zip e32)) :: (← eqPad x.ids (sr.drop 5)))
    let c ← if x.blk.length < 64 then eqPad x.blk br else do pure ((← dot (x.blk.zip b64)) :: (← eqPad [] (br.drop 6)))
    let u ← prod (a ++ b ++ c ++ (← eqPad x.wd ((r.drop (ng + nb)).take 8))); note (.s j); pure u
  let s ← dot (us.zip mu); let v ← elem; is [(s, v)] t; (← add (own.drop 10) (r.flatten ++ v)).forM zero
  let h ← kh (← csts ka) own; modify ({ · with pub := h ++ own.take 2 })
def buildW (kind : Nat) (g : Nd) : B := ((textW kind g).run { nv := 99000 }).2
def stmW (kind : Nat) (g : Nd) : Stm := let p := (buildW kind g).prog; p.stm (p.run ⟨fun _ => [], fun _ => 0, fun _ _ => []⟩ 0 (fun _ _ => ()) ()).regs
/-- a wide file read as a narrow one: in the blocks xb that give a second output half, words 190..193 move to 180..183, those to 240..243, and bit 63 of the control word is set -/
def ren (xb : Nat → Bool) (r : RowChecker.Row) : RowChecker.Row :=
  let g := fun (e : Nat × TowerField.T) => if e.1 % 256 = 167 then [e, (168, TowerField.fmul e.2 (RowChecker.kT (2 ^ 63)))] else [(if 180 ≤ e.1 % 256 ∧ e.1 % 256 < 184 then e.1 + 60 else if 190 ≤ e.1 % 256 ∧ e.1 % 256 < 194 then e.1 - 10 else e.1, e.2)]
  let f := fun (l : List (Nat × TowerField.T)) => l.flatMap fun e => if xb (e.1 / 256) then g e else [e]
  RowChecker.normR ⟨r.ps.map fun p => (f p.1, f p.2), f r.c⟩
def checkW (kind : Nat) (g : Nd) (xb : Nat → Bool) (b : ByteArray) (cap : Nat) (L : Lay) : Bool := let T := (tableC b).map (ren xb); CompiledCircuits.check T cap (stmW kind g) (index T).find (buildW kind g).prog L
end LedgerRules.BackendDecider.WideChildrenModel
