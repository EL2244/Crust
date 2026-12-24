import RecursiveVerifier.CappedNodeText
/-! The verifier's text over any hash layer. -/
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField Leaf List
open CompiledCircuits.FrameRows (xr)
/-- state; first state from the key; absorb wires or n fresh words (flag: they start with a root); the state and n output blocks (hi: whole blocks, else low halves); the state words; the queries to tree l -/
structure Hl where
  Ts : Type
  start : D Tm → M Ts
  ab : Ts → List Tm → Bool → M Ts
  rd : Ts → Nat → Bool → M (List Tm × Ts)
  sq : Ts → Nat → Bool → M (List Tm)
  st : Ts → D Tm
  opn : {α : Type} → Ts → (l d t gr W m : Nat) → D Tm → (List Tm → List Tm → M α) → M (List α × E)
variable (H : Hl)
def Hl.ch (t : H.Ts) : E := ⟨(H.st t).a, (H.st t).b, (H.st t).c⟩
/-- rounds S; pads p on the coins; with pd the weights of the mask -/
def sr (pd : Bool) : List E → H.Ts → E → M (List E × E × Pd × H.Ts)
  | [], t, c => pure ([], c, [], t)
  | p :: l, t, c => do
    let m ← H.rd t 6 false; let r := p + (H.ch m.2); let u ← mad r (el m.1 3) (c + el m.1 3); let c ← mad r u (el m.1 0); let y ← (if pd then mad r r r else pure Z)
    let o ← sr pd l m.2 c; pure (r :: o.1, o.2.1, (true, r) :: (false, O) :: (false, y) :: o.2.2.1, o.2.2.2)
def er : List E → H.Ts → E → M (List E × E × Pd × H.Ts)
  | [], t, c => pure ([], c, [], t)
  | a :: l, t, c => do
    let m ← H.rd t 6 false; let x := (H.ch m.2); let u ← mad x x a; let c ← dot [(a + x, el m.1 0), (u, el m.1 3)] c
    let o ← er l m.2 c; pure (x :: o.1, o.2.1, (false, a + x) :: (false, u) :: o.2.2.1, o.2.2.2)
variable (s : Sp)
/-- a round of the hiding shape alone -/
def zr (n : Nat) (t : H.Ts) : M (List Tm × H.Ts) := if s.zk then H.rd t n false else pure ([], t)
/-- the front rounds; t has absorbed the first root; Fo.t keeps its state words -/
def front (xs : List Tm) (t : H.Ts) : M (Fo × H.Ts) := do
  let ps ← iter (fun p => mad p p) (s.nb + 2) (H.ch t); let mu ← pows (g ps (s.nb + 2)) 2
  let m ← H.rd t 189 false; let z := (H.ch m.2); let zp ← iter (fun p => mad p p) 6 z; let s6 := g zp 6 + g zp 4 + (g zp 2 + z); let _ ← div O s6; let c ← horner z (els m.1 63); let c ← mad c s6
  let x ← er H (R 6 (fun b => k (cs (frK b))) ++ ps.take (s.nb + 2)) m.2 c
  let q ← zr H s 6 x.2.2.2; let l1 := if s.zk then (H.ch q.2) else Z; let c ← mad l1 (el q.1 3) (el q.1 0); let c ← mad l1 c x.2.1; let l11 ← mad l1 l1
  let v ← H.rd q.2 18 false; let ap ← pows (H.ch v.2) 8; let e := fun i => el v.1 (3 * i)
  let c ← dot [(e 0, e 1 + g ap 1), (e 1, g ap 2)] c; let p1 ← mad l1 (g ap 1); let p2 ← mad l1 (g ap 2)
  let u ← mad (g mu 1) (e 3) (g ap 3); let c ← dot [(e 2, u), (e 3, g ap 4)] c; let p3 ← mad l1 (g ap 3); let p4 ← mad l1 (g ap 4)
  let u ← mad (g mu 2) (e 5) (g ap 6); let c ← dot [(e 4, u), (e 5, g ap 7)] c; let p5 ← mad l1 (g ap 6); let p6 ← mad l1 (g ap 7)
  let u ← foM (xs.map k) (x.1.take 3); let c ← mad u (g ap 8) c
  let e ← eqM ((x.1.drop 3).take 3) 8; let dc ← mad (g mu 2) (g e 0); let d ← mp (fun i => do let a ← mad (g ap 6) (g e i); let b ← mad (g ap 7) (g e i); pure (a.sc (dwK i), b)) (range 8)
  let r ← sr H true (ZS 8) v.2 c; let s0 ← prod r.1; let q ← zr H s 3 r.2.2.2; let l2 := if s.zk then (H.ch q.2) else Z; let c ← mad l2 (el q.1 0) r.2.1
  let m ← H.rd q.2 192 false; let y := els m.1 64; let u ← H.sq m.2 1 false; let sel := [g ap 1, g ap 2, O]; let v1 ← elem (hint 4 3 ((z :: sel ++ x.1.take 8 ++ r.1 ++ y).flatMap E.l))
  let a ← fl (fun a j => let f := fun (h : E → Tm) => lin 0 (R 64 fun i => ((dual.getD j #[]).getD i 0, h (g y i))); dot [(el u (4 * (j / 32)), ⟨f E.a, f E.b, f E.c⟩), (a, a)]) Z (range 64).reverse
  pure (⟨g mu 1, z, s6, g ap 1, g ap 8, s0, l2, v1, el u 0, el u 4, c + v1 + a, x.1, [g ap 3, g ap 4, g mu 1, g ap 5, Z, Z, Z, Z, dc.sc (dwK 0)] ++ ZS 7 ++ d.map (·.1) ++ d.map (·.2), r.1, y, sel,
    x.2.2.1 ++ [l1, l11, p1, p2, p3, p4, p5, p6].map (false, ·) ++ r.2.2.1 ++ [(false, l2)], start [] (H.st t)⟩, m.2)
/-- the rounds from the opening to the last; m = root and the words sent with it -/
def opening (m : List Tm) (t : H.Ts) (c : E) : M (Op × H.Ts) := do
  let r ← sr H true (ZS s.k0) t c; let c0 ← eqM r.1 s.R; let q ← zr H s 6 r.2.2.2; let l3 := if s.zk then (H.ch q.2) else O; let c ← mad l3 (el q.1 3) r.2.1; let c ← mad l3 c (el q.1 0)
  let us ← mp (fun i => dot ((c0 ++ [l3, l3.y, l3.y.y]).zip ((m.drop (4 + i)).map k))) (range s.ns)
  let rt ← H.rd q.2 4 true; let sd ← H.sq rt.2 ((2 * s.r + 5) / 8) true; let gg ← H.rd rt.2 (s.k1 + 1) false
  let A ← H.opn gg.2 0 s.d0 s.t0 s.g0 s.w0 (8 - s.k0 + s.nb) (q4 m 0) fun x p => do let y ← dot ((us ++ c0 ++ [l3]).zip (R (s.ns + s.R) (fun i => k (gk x i)) ++ [el x (s.ns + s.R)])); pure (y, p)
  let g0 ← pows A.2 s.t0; let c ← dot ((A.1.map (·.1)).zip g0.tail) c; let r1 ← sr H false (ZS s.kk) gg.2 c; let c1 ← eqM r1.1 (2 ^ s.kk)
  let rb ← sr H false (ZS s.mm) r1.2.2.2 r1.2.1; let h ← H.rd rb.2.2.2 (3 * s.H) false; let z0 := (H.ch h.2); let u ← vars true (hint 1 1 (O.l ++ (k z0.c).l)); is [(k z0.c, k (gk u 0))] O
  let ze ← iter (fun p => mad p p p) (s.mq - 1) z0; let g2 ← H.rd h.2 (s.k2 + 1) false; let fin := els h.1 s.H; need (2 ≤ s.mq ∧ s.H + 2 ≤ 2 ^ s.mq)
  let tb ← tens (mad · ·) ze; let a ← tfold (R (s.H + 2) fun a => k (gk g2.1 (2 ^ s.mm * a + 2 ^ s.mm - 1))) tb; let b ← tfold fin tb; let u ← prod (rb.1.map (· + O)); is [(a, u)] b
  let io ← mp (fun x => div O (x + O)) rb.1; let z1 := g ze 1 + z0
  let D ← H.opn g2.2 1 s.d1 s.t1 s.g1 (3 * 2 ^ s.kk) (s.mm + s.mq) (q4 rt.1 0) fun x p => do
    let v ← dot (c1.zip (els x (2 ^ s.kk))); let u ← prod (zipWith (· + k ·) io p); let e ← elem (hint 3 3 ([u, v, z0, z1].flatMap E.l)); is [(u, v), (k e.b, z0), (k e.c, z1)] (k e.a)
    let y ← mulk (gk p s.mm) e.c; let y ← mulk (gk p s.mm) (xr y e.b); pure ((⟨cs 0, xr y e.a, cs 0⟩ : E), x, p)
  let g1 ← pows D.2 s.t1; let c ← dot ((D.1.map (·.1)).zip g1.tail) rb.2.1; let ri ← sr H false (ZS s.li) g2.2 c; let ra ← sr H false (ZS s.mq) ri.2.2.2 ri.2.1
  pure (⟨l3, ra.2.1, r.1, c0, r1.1 ++ rb.1, fin, ri.1, ra.1, g0.tail, g1.tail, sd, gg.1.take s.k1, g2.1.take s.k2, A.1, D.1, r.2.2.1⟩, ra.2.2.2)
/-- the inner verifier; leaves the front's data, the end point, v2 and the last state -/
def ver (ky : D Tm) (xs : List Tm) : M (Fo × List E × E × H.Ts) := do
  need (xs.length = 8); let t ← H.start ky; let t ← H.ab t xs false; let m ← H.rd t (4 + s.nk) true; let f ← front H s xs m.2; let o ← opening H s m.1 f.2 f.1.c
  let rp := o.1.r1 ++ o.1.ra.take s.mh; let rw := rp.take (8 - s.k0) ++ o.1.rr ++ rp.drop (8 - s.k0); let v2 ← elem (hint 5 3 ((f.1.xz.drop 6 ++ rw ++ f.1.cf).flatMap E.l))
  let a ← weight s f.1 o.1 rp rw v2; closing s o.1 rp a; pure (f.1, rw, v2, o.2)
/-- the tagged hash layer, role ro, segments sg -/
def tagged (w : Ow) (ro : Nat) (sg : List (Nat × Bool)) : Hl := ⟨Ts, fun ky => do note [.k]; pure (start (calls 1 sg) ky), @ab w ro, @rd w ro, @sq w ro, (·.st), opn w⟩
end RecursiveVerifier.NodeText.WideChildren
