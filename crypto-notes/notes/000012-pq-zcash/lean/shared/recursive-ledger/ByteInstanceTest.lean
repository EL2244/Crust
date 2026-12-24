import LedgerRules.WireForms
import LedgerRules.CoreGame
/-! Compiled test of the byte instance: vectors, a chain over five epochs through checkBytes, sizes, refusals, undo. -/
open LedgerRules LedgerRules.ChainCircuits
def pat (n : Nat) : Bytes := (List.range n).map fun i => .ofNat (i % 251)
def must (s : String) (b : Bool) : IO Unit := if b then pure () else throw (IO.userError s!"FAIL {s}")
def vec : IO Unit := do
  for (n, h) in [(0, "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"), (64, "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98"),
      (1024, "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7"), (2048, "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a"),
      (5120, "9cadc15fed8b5d854562b26a9536d9707cadeda9b143978f319ab34230535833"), (8192, "aae792484c8efe4f19e2ca7d371d8c467ffb10748d8a5a1ae579948f718a2a63")] do
    must s!"blake3 {n}" (hex (w4.enc (ByteBridge.hash (toWords (pat n)).tail)) == h)
  IO.println "vectors ok (BLAKE3 6)"
def chainTest (two : Bool) (C := 3) (own := true) : IO Unit := do
  let P : Par := { C, own, lgE := 2, L := 1, lag := if two then 0 else 1, one := false }; let o := opsB 1 (P.chid 1); let Hs := hGap P two 12; let c := core o P Hs low
  let sd (p : Nat) := o.H 99 [o.num p]; let ks (p : Nat) : Acct → PK W4 := fun a => c.pak (sd p) a.2
  let pk (p j : Nat) : W4 := c.pk (ks p (p, j))
  let Ln := lane0 P; let ar ← IO.mkRef (Arch.init o P Hs)
  let st ← IO.mkRef ((genesis o P Hs, ([], 0)) : St W4 (Win W4) × List Nat × Int); let ch ← IO.mkRef ([] : List (Blk W4)); let good ← IO.mkRef ([] : List W4); let ct ← IO.mkRef 0
  let pay (p : Nat) (q : Req (Note W4) W4) (fee : Nat) (lane := W4.z) : IO (Option (Pack W4 × List (Note W4))) := do
    ct.modify (· + 1); let i ← ct.get; let co := fun j : Nat => o.H 98 [o.num i, o.num j]
    let a ← ar.get; let c := coreAt o P Hs low fun _ => a
    let some (pl, _, _) := c.part (ks p) () (← ch.get) q co | return none
    let some pl := c.join pl [] (Draft.shuffle o pl.dr) | return none
    let pl := Plan.withMemo pl q.memo lane
    let some (_, ss) := c.sign (sd p) (c.sreq pl p) | return none
    let ss := (box.au o pl.tmp, pl.q.msg o P) :: ss      -- the host signs for its one-plan account
    let some (k, steps, _) := c.prove (ks p) () (← ch.get) pl ss [] fee 0 co | return none
    if steps.all fun | .own f w => (c.R f w).any (·.all ss.contains) | _ => false then
      good.modify (Pack.stmt o P { two } k ++ ·); return some (k, (c.made pl fee).1 ++ (c.made pl fee).2)
    else return none
  let chk (x : Bytes) : IO (Except Rej ((St W4 (Win W4) × List Nat × Int) × Blk W4 × List Mint)) := do
    let g ← good.get; return checkBytes P o Hs { two } Ln (fun is ev => ev == [1, 2, 3] && is.all g.contains) (← st.get) x
  let no (s : String) (k : Ck) (ks : List (Pack W4)) (ms : List Mint := []) : IO Unit := do
    must s (match ← chk (printBlk P (ks.map (·, [1, 2, 3])) ms) with | .error e => e == .rule k | _ => false)
  let mine (ks : List (Pack W4)) (ms : List Mint := []) : IO Unit := do
    let s0 ← st.get; let s := s0.1; let l := ks.map (·, [1, 2, 3])
    match ← chk (printBlk P l ms) with
    | .error e => throw (IO.userError s!"FAIL block {s.n} {repr e}")
    | .ok ((s', ln), b, ms) =>
      let e := (stC winC).enc; let ws := wtxids P o l; let cs := blkRest P o l ms; let hd := header P o s' l ms; let r := hd.2
      let cb (h : W4 × W4) (x : Bytes) := (checkBlock P o Hs { two } Ln (fun _ _ => true) s0 h x).toBool
      must "header" (cb hd (printBlk P l ms) && !cb (r, r) (printBlk P l ms) && (l.isEmpty || !cb hd (printBlk P (ks.map (·, [1, 2])) ms)))
      must "undo" (e (undo Hs s' (mark P Hs s)) == e s); must "state codec" (((stC winC).parse (e s')).map e == some (e s'))
      must "wtxid path" ((ws ++ cs).zipIdx.all fun (y, i) => let p := blkPath o ws cs i
        blkHas o r ws.length cs.length (b.leaves.length + ms.length) y p == (i < ws.length) && !blkHas o r ws.length cs.length (b.leaves.length + ms.length) r p)
      st.set (s', ln); ch.modify (b :: ·); ar.modify (·.push o P Hs b (ms.map (mintCm o)))
  let w (i : Nat) := o.H 97 [o.num i]
  let some (k0, ns) ← pay 1 ⟨[], [(pk 0 0, 60, w 0), (pk 0 1, 40, w 1), (pk 0 0, 7, w 2), (pk 0 0, 5, w 3)], -113, 1, pk 1 0, [w 9], {coin := 2 ^ 255 + 1}⟩ 1 (w 10) | must "deposit" false
  let mt : Mint := (2 ^ 200, kOf (val o) (w 11) (pk 0 0), 9); let mn : Note W4 := ⟨pk 0 0, mintPsi o mt.1, w 11, 9⟩
  mine [k0] [mt]
  let some (kc, _) ← pay 1 ⟨[], [(pk 0 0, 1, w 12)], -1, 0, pk 1 0, [], {coin := 2 ^ 255 + 1}⟩ 0 | must "coin again" false
  let some (ku, _) ← pay 0 ⟨[((0, 0), mn)], [(pk 1 0, 9, w 13)], -5, 5, pk 0 0, [], {}⟩ 5 | must "unfunded" false
  let some (km, _) ← pay 0 ⟨[((0, 0), mn)], [(pk 1 0, 8, w 14)], 0, 1, pk 0 0, [], {}⟩ 1 | must "spend of a mint" false
  no "coin used twice" .lnOnce [kc]; no "vbal not funded" .lnFund [ku]; no "mint id twice" .lnOnce [] [mt]
  no "mint over MAX" .mint [] [(5, w 15, P.MAX + 1)]
  let nt (v : U) := ns.find? (·.v == v)
  let (some a, some b, some d, some e) := (nt 60, nt 40, nt 7, nt 5) | must "notes" false
  let some (ke, _) ← pay 0 ⟨[((0, 0), e)], [], 5, 0, pk 0 0, [], {}⟩ 0 | must "cash" false
  mine (sortBy o P id [ke, km])
  must "pool counter" ((← st.get).2.2 == 113 - 1 + 9 - 5 - 1)
  for _ in [0:19] do mine []
  must "spent note re-proved" (← pay 0 ⟨[((0, 0), e)], [], 5, 0, pk 0 0, [], {}⟩ 0).isNone
  must "scan" (accept o P Hs (← ar.get) (ks 0 (0, 0)) d && !accept o P Hs (← ar.get) (ks 0 (0, 0)) e && !accept o P Hs (← ar.get) (ks 0 (0, 0)) mn)
  let some (k1, _) ← pay 0 ⟨[((0, 0), d)], [(pk 1 0, 3, w 4), (pk 0 0, 2, w 5)], 0, 2, pk 0 0, [], {}⟩ 1 | must "one in" false
  let some (kd, _) ← pay 0 ⟨[((0, 0), d)], [], 7, 0, pk 0 0, [], {}⟩ 0 | must "one in again" false
  mine []
  let some (k2, _) ← pay 0 ⟨[((0, 0), a), ((0, 1), b)], [(pk 1 0, 90, w 6), (pk 0 0, 8, w 7)], 0, 2, pk 0 0, [], {}⟩ 2 | must "two in" false
  let sz (k : Pack W4) := k.map fun y => ((bodyC P).enc y.1).length
  let kk := Pack.sort o P (k1 ++ k2); let un (b : Blk W4) := do pure (match ← chk (printBlk P (b.map (·, [1, 2, 3]))) with | .error .sorted => true | _ => false)
  must "sorted" ((← un [kk.reverse]) && (← un (sortBy o P id [k1, k2]).reverse) && (← chk (printBlk P ((sortBy o P id [k1, k2]).map (·, [1, 2, 3])))).toBool)
  let x := printBlk P [(kk, [1, 2, 3])]
  let mut bad := 0
  for i in [0:x.length] do for m in [1, 128] do
    if (← chk (x.modify i (· ^^^ m))).toBool then bad := bad + 1
  let big (L : Lim) : IO Bool := do pure (match checkBytes P o Hs L Ln (fun _ _ => true) (← st.get) x with | .error .size => true | _ => false)
  must "size" ((← big { body := x.length - 4 }) && (← big { ev := 2 }) && !(← big { body := x.length - 3, ev := 3 }))
  must "flips" (bad == 0); must "cut or long" (!(← chk x.dropLast).toBool && !(← chk (x ++ [0])).toBool)
  mine [kk]
  let r ← chk (printBlk P [(kd, [1, 2, 3])])
  must "double spend" (!r.toBool)
  IO.println s!"two={two} C={C} folded={own}: 23 blocks; body bytes 1-in {sz k1}, 2-in {sz k2}, deposit of 4 with coin, lane word and 32 B memo {sz k0}; block of both {x.length}; {2 * x.length} flips refused; reused coin, unfunded vbal, reused mint id refused, mint spent; respend {repr (r.toOption.map (·.1.1.n), match r with | .error e => some e | _ => none)}; state {((stC winC).enc (← st.get).1).length} B, hash {hex (stHash o winC (← st.get).1).bytes}"
#print axioms checkBytes_sound
#print axioms checkBytes_print
#print axioms packC_ok
#print axioms blkC_ok
#print axioms wtxid_bind
#print axioms wtree_bind
#print axioms stC_ok
#print axioms wordsB_inj
#print axioms input_inj
#print axioms size_body
#print axioms opsB_fast
#print axioms num_inj
#print axioms lt_tot
#print axioms u64_fast
def main : IO Unit := do
  vec; chainTest false 4 false; chainTest false; chainTest true
