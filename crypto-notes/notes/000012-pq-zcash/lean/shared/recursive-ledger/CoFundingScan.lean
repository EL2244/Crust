import LedgerRules.CoFundingDisplay
/-! Random bundles of 4 cells (C = 1), any cut, owners 1, 2 honest and 9 thief, a lying host; all approved press sets. -/
open LedgerRules LedgerRules.ChainCircuits
def mx (a x : UInt64) : UInt64 := let y := (a ^^^ x) * 0x9E3779B97F4A7C15; let y := (y ^^^ (y >>> 29)) * 0xBF58476D1CE4E5B9; (y ^^^ (y >>> 32)) + a * 0x94D049BB133111EB
def o : Ops Nat := { H := fun t xs => (xs.foldl (fun a x => mx (mx (mx (mx a x.toUInt64) (x >>> 64).toUInt64) (x >>> 128).toUInt64) (x >>> 192).toUInt64) (mx 7 t.toUInt64) >>> 3).toNat + 2 ^ 61, num := Int.toNat, lt := (· < ·) }
def au0 : Auth := { box with au := fun _ sd => sd }
def prod : List (List α) → List (List α) | [] => [[]] | l :: r => l.flatMap fun a => (prod r).map (a :: ·)
def sbs : List α → List (List α) | [] => [[]] | a :: r => sbs r ++ (sbs r).map (a :: ·)
def cuts : List (List (Nat × Nat)) := (sbs [1, 2, 3]).map fun l => (0 :: l).zip (l ++ [4])
def isum (l : List Int) : Int := l.sum
/-- bundles, approved sets, with gifts, with two givers to one target, SINKS (honest value in > all targets shown, once each), OVER (a target attributed
    above its value, fee gifts above the cap, a false target, or a press that puts in more than it shows) -/
def scan (P : Par) (coin : Bool) (N s0 : Nat) (pre : Bool) : List Nat := Id.run do
  let mut r := #[0, 0, 0, 0, 0, 0, 0, 0]
  for k in [s0:s0 + N] do
    let g (i m : Nat) : Nat := (mx (mx 3 k.toUInt64) i.toUInt64).toNat / 64 % m
    let rs := cuts.getD (g 400 8) []; let ow := rs.map fun c => [1, 2, 9, 1].getD (g (401 + c.1) 4) 1
    let lst (b : Nat) (y : Bool) : Sh := (List.range ([0, 1, 1, 2].getD (g b 4) 0)).map fun i => (.ofNat (rs.getD (g (b + 1 + 3 * i) rs.length) (0, 0)).1, .ofNat (g (b + 2 + 3 * i) 3), .ofNat (if y then g (b + 3 + 3 * i) 3 else 0))
    let ops : List (Nat × Sh) := (List.range 5).map fun j => (100 + j, lst (20 * j + 20) (j == 4))
    let wd (j : Nat) := if g (200 + j) 8 = 0 then 50 + j else shW o P (ops.getD j (0, []))
    let as : List (Act Nat) := (List.range 4).map fun j => let sp := g j 2 == 0; ⟨sp, ⟨if sp then 5 else 6, j, 0, .ofNat (1 + g (4 + j) 2)⟩, if sp then 1 else wd j, none⟩
    let w := g 8 3; let cap := g 9 (w + 1)
    let vb : Int := isum (as.map fun a => if a.sp then (a.nt.v.toNat : Int) else -a.nt.v.toNat) - w
    let fit := (rs.zip ow).all fun (c, u) => u == 9 ||      -- pre: keep bundles whose true table can balance each honest range
      let t (j : Nat) := (ops.getD j (0, [])).2; let ou (j : Nat) := j == 4 || (as[j]?.any (!·.sp)); let mi (j : Nat) := c.1 ≤ min j 3 && min j 3 < c.2
      let nd := isum ((as.zipIdx.filter (mi ·.2)).map fun y => if y.1.sp then (y.1.nt.v.toNat : Int) else (t y.2).x - y.1.nt.v.toNat) + if mi 4 then (t 4).x + sgn vb (t 4).y - w - vb else 0
      min vb 0 ≤ nd && nd ≤ isum (((List.range 5).filter fun j => ou j && !mi j).map fun j => ((t j).of c.1).x + ((t j).of c.1).y)
    if (!pre || fit && ow.count 9 + 1 < rs.length) && (if coin then -2 ≤ vb && vb ≤ 1 else 0 ≤ vb && vb ≤ 3) then
      let fe : Nat × Nat × U × U := (7, wd 4, .ofNat w, .ofNat cap)
      let cells : List (Cell Nat) := as.zipIdx.map fun (a, j) => ⟨[a], [j], j, 0, 0, 0, false, if j = 3 then some fe else none⟩
      let lks := (rs.zip ow).flatMap fun (c, u) => ((cells.drop c.1).take (c.2 - c.1)).map fun x => (x.link o P u (.ofNat c.1) (.ofNat c.2), x.as o P u)
      let hd : Hd Nat := ⟨4, lks.map (·.1.cell (val o) P), ofInt vb, 1, 0, coin.toNat, 0, []⟩
      let opts := (rs.zip ow).filterMap fun (c, u) => let cs := (cells.drop c.1).take (c.2 - c.1); let lo : U := .ofNat c.1
        if u = 9 then none else some <|
          let fake : Nat × Sh := (999, [(lo, 1, 1)]); let fk : Nat × Sh := (998, [(lo, 1, 0)])
          let cds := ((as.zip lks).zipIdx.filter (!·.1.1.sp)).map fun ((a, l), j) => (⟨j, 0, l.1, l.2, a.nt, a.th⟩ : Cond Nat)
          let cdl := (sbs cds).flatMap fun cd => [cd, cd ++ cd.take 1, cd.map ({ · with th := shW o P fk })].eraseDups
          let tls := none :: (lks.getLast?.toList.flatMap fun l => [some (l.1, l.2, fe), some (l.1, l.2, 7, shW o P fake, 2, 2), some (l.1, l.2, 7, shW o P fk, 2, 2)])
          let own (j : Nat) := c.1 ≤ min j 3 && min j 3 < c.2
          let opl := [ops, (ops.zipIdx.filter (!own ·.2)).map (·.1), ops.map (fun e => (e.1, e.2.map fun y => (lo, y.2))),
            ops.zipIdx.map fun e => (e.1.1, e.1.2.map fun y => if own e.2 || y.1 != lo then (y.1, 0, 0) else (y.1, 1, y.2.2))].eraseDups
          (cdl.flatMap fun cd => tls.flatMap fun tl => opl.flatMap fun op => (if coin && u = 1 then [false, true] else [false]).filterMap fun ln =>
            let F : FReq Nat := ⟨⟨hd, c.1, cs, cd, none⟩, fake :: fk :: op, tl, ln⟩
            if !P.off .dNet && sumV (F.q.acts true) != F.paid o P then none else
            (signF o P au0 (fun _ _ => true) u F).map fun d => ((sumV d.1.ins, F.pays o P, F.tail o P, F.q.fee.isSome, tl.map (·.2.2), ln), F, u)).eraseDupsBy (·.1 == ·.1)
      r := r.modify 0 (· + 1)
      if !opts.isEmpty then for ds in prod opts do
        let fs := ds.map (·.2); let ds := ds.map (·.1)
        if !coin || ds.any (·.2.2.2.2.2) then
          let see := ds.any fun d => d.2.2.2.1 || d.2.2.2.2.1.isSome
          let inn := isum (ds.map (·.1)) + max (-vb) 0
          let out := sumV ((ds.flatMap (·.2.1.map (·.1))).eraseDups) + if see then w + max vb 0 else 0
          let pay := ds.flatMap (·.2.1)
          let over := pay.any (fun y => isum ((pay.filter (·.1 == y.1)).map (max 0 ·.2)) > y.1.v.toNat) || isum (ds.map (max 0 ·.2.2.1.1)) > w ||
            isum ((ds.filter (!·.2.2.2.1)).map (·.2.2.1.1)) > cap || isum (ds.map (·.2.2.1.2)) > vb || ds.any (·.2.2.2.2.1.any (· != fe)) ||
            ds.any fun d => d.1 > isum (d.2.1.map (·.2)) + d.2.2.1.1 + d.2.2.1.2
          r := r.modify 1 (· + 1)
          if pay.any (fun y => 0 < y.2 && y.2 < y.1.v.toNat) || ds.any (fun d => !d.2.2.2.1 && d.2.2.1 != (0, 0)) then r := r.modify 2 (· + 1)
          if pay.any (fun y => (pay.filter fun z => z.1 == y.1 && z.2 > 0).length > 1) || (ds.filter (·.2.2.1.1 > 0)).length > 1 || (ds.filter (·.2.2.1.2 > 0)).length > 1 then r := r.modify 3 (· + 1)
          if inn > out then r := r.modify 4 (· + 1)
          if over then r := r.modify 5 (· + 1)
          let wn (j : Nat) := ((rs.zip ow).find? fun y => y.1.1 ≤ j && j < y.1.2).map (·.2)
          let z := [0, cap].all fun f => let cg : Note Nat := ⟨7, hd.As.getLastD 0, wd 4, .ofNat (w - f)⟩
            JointAuthority.okJoint ⟨(as.zipIdx.filter (·.1.sp)).map fun y => (y.1.nt.cm o, y.1.nt.v.toNat, (wn y.2).filter (· != 9)), (as.filter (!·.sp)).map (svF o ·.nt), [svF o cg], f, vb, if coin then some 1 else none, true⟩
              (fs.map fun y => y.1.disp o P y.2 f)
          if !z then r := r.modify 6 (· + 1)
          if !z && fs.all fun y => sumV (y.1.q.acts true) == y.1.paid o P then r := r.modify 7 (· + 1)
  return r.toList
-- arguments: trials, row of the list, first seed
def main (a : List String) : IO Unit := do
  let l : List (String × List Ck) := ("all on", []) :: ([46, 47, 48, 49, 50, 51, 52, 53, 54].map fun i => (s!"off {i}", [.slot i])) ++
    [("off dNet", [.dNet]), ("off dFor", [.dFor]), ("off dDup", [.dDup])]
  let n := (a.headD "100").toNat!
  for ((nm, off), i) in l.zipIdx do if a.getD 1 (toString i) == toString i then for coin in [false, true] do
    IO.println s!"{nm}, lane input {coin}: bundles, approved, gifts, two payers, SINK, OVER, okJoint lost, okJoint lost with exact presses = {scan { C := 1, off := off.contains } coin n (a.getD 2 "0").toNat! (a.length > 3)}"; (← IO.getStdout).flush
