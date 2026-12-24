import LedgerRules.SpanBlake3Field
import LedgerRules.NodeStampCheck
/-! The back end: the verifier and the decider as total functions of the circuit files (read by matC, as the row checkers read them), and the registry key of those files. Every weight is taken at the final point. Definitions only; no soundness theorem. -/
namespace LedgerRules.BackendDecider
open LedgerRules.ChainCircuits CompiledCircuits
def cb : Ws := #[0x1, 0x19c9369f278adc02, 0xa181e7d66f5ff794, 0x5db84357ce785d08, 0xb973d466f5c9d0ca, 0x521ac889831a075e, 0x33ce8beddc8a656, 0xb5846c4e07b91010, 0x4087b8cbb37a32ec, 0xd0d3888c0ae17c, 0xafd5ac70237f2222, 0xe3f5af99cc3aaaf8, 0x5a1db3b16a0b58b8, 0x9947c54fe7ee248, 0xe8eaf0e0068f544, 0xa2a113500b4b4f5a, 0xe96f9805d6ce0bb0, 0x53496f8b5c9edd4c, 0xad325cb6f4ac2a9e, 0x4a8dcf8bd7ede826, 0xa3e9c552b6434210, 0x5fa92ad9c9bc7ed0, 0xa389f910cd7734de, 0xe916f3dfca4609d8]
#guard (List.range 23).all fun i => km cb[i + 1]! cb[i + 1]! ^^^ cb[i + 1]! = cb[i]!
def om (x : Nat) : F := kf (Nat.fold 24 (fun i _ r => if x.testBit i then r ^^^ cb[i]! else r) 0)
/-- a row of the registry: id, ranks, children, id bits, shape words; the circuit file -/
structure Sp where
  (id r0 r1 ch ib : Nat)
  e : Array Nat
  b : ByteArray
def Sp.zb (s : Sp) : Nat := s.e[3]! % 2 * 256 / 2 ^ (8 - s.e[8]!)
/-- blocks under the commitment -/
def Sp.cap (s : Sp) : Nat := s.e[6]! % 2 ^ 32 * 2 ^ s.e[12]! / 2 ^ (8 - s.e[8]!)
structure En where
  col : Nat
  c : F
abbrev Mat := Array (Array En)
def en (zb : Nat) (x : Nat × TowerField.T) : En := ⟨x.1 + 256 * zb, ⟨⟨x.2.c0⟩, ⟨x.2.c1⟩, ⟨x.2.c2⟩⟩⟩
def Sp.rows (s : Sp) (q : Nat) : Nat := let O := offs s.b; wd s.b O[q]! * 2 ^ min (wd s.b 4) 13 + wd s.b O[32 + q]!
def Sp.mats (s : Sp) : Array Mat := let M := matC s.b (offs s.b) (2 ^ min (wd s.b 4) 13)
  (Array.range 32).map fun q => (Array.range (min (s.rows q) 16384)).map fun r => ((M q r).map (en s.zb)).toArray
/-- sum over q of es_q, er at the row, c and G at the column -/
def ev (M : Array Mat) (es : Nat → F) (er G : Fs) : F := sum 32 fun q => let m := M[q]!; (sum m.size fun r => if m[r]!.isEmpty then 0 else er[r]! * m[r]!.foldl (fun (s : F) (x : En) => let y : F := G[x.col]!; s + if x.c = 1 then y else y * x.c) (0 : F)) * es q
/-- eb at the block times ew at the word, on the words 166..207 -/
def grid (eb ew : Fs) : Fs := (Array.range (256 * eb.size)).map fun y => if 166 ≤ y % 256 ∧ y % 256 < 208 then eb[y / 256]! * ew[y % 256]! else 0
variable (k : ByteArray)
/-- block matrices (3 narrow, 3 wide): 16,385 pointers, then entries word + 256 bit -/
def kw (i : Nat) : Nat := (w64 k k.size (8 * i)).toNat
def ko : Array Nat := ((List.range 6).scanl (fun o _ => o + 16385 + kw k (o + 16384)) 0).toArray
@[inline] def kc (i : Nat) : Nat := (k.get! (8 * i)).toNat + 256 * (k.get! (8 * i + 1)).toNat
def xs (T : Fs) : Nat → Nat → U → U → U → F
  | 0, _, a, b, c => ⟨a, b, c⟩
  | n + 1, i, a, b, c => let x := T[kc k i]!; xs T n (i + 1) (a ^^^ x.a) (b ^^^ x.b) (c ^^^ x.c)
def krow (T : Fs) (o r : Nat) : F := let a := kw k (o + r); xs k T (min (kw k (o + r + 1) - a) 16384) (o + 16385 + a) 0 0 0
def bits (eb ew : Fs) : Fs := (Array.range 16384).map fun y => eb[y / 256]! * ew[y % 256]!
def el (m : Ws) (o : Nat) : F := ⟨m[o]!, m[o + 1]!, m[o + 2]!⟩
def cls (x : W4) (i : Nat) : W4 := let c := dk "pq shielded test proof class" #[i.toUInt64]; ⟨x.a ^^^ c[0]!, x.b ^^^ c[1]!, x.c ^^^ c[2]!, x.d ^^^ c[3]!⟩
def ka : Ws := dk "pq shielded testagg" #[]
def dual : Array Fs := (Array.range 64).map fun j => (Array.range 64).map fun b => frob ((64 - j) % 64) (kf (2 ^ b).toUInt64)
structure Tr where
  (pf st lm : Ws)
  (kt lk : W4)
  (i step pp : Nat)
  c : F
  B : Fs
  ok : Bool
abbrev V := StateM Tr
def need (b : Bool) : V Unit := modify fun t => { t with ok := t.ok && b }
def rd (n : Nat) : V Ws := modifyGet fun t => ((Array.range n).map fun j => t.pf.getD (t.i + j) 0, { t with i := t.i + n })
def ab (m : Ws) : V Ws := do
  for o in [0:m.size:124] do modify fun t => let lk := cls t.kt (t.step + 1); let lm := t.st ++ m.extract o (o + 124); { t with step := t.step + 1, lk, lm, st := kh lk lm }
  return m
def sq (n : Nat) : V Ws := do let t ← get; let x := kh t.lk t.lm (n + 12); return x.extract 0 4 ++ x.extract 8
def els (n : Nat) : V Fs := do let m ← ab (← rd (3 * n)); return (Array.range n).map fun j => el m (3 * j)
def ch : V F := do return el (← get).st 0
def add (x : F) : V Unit := modify fun t => { t with c := t.c + x }
def pad (x : F) : V Unit := modify fun t => let p := if t.pp = 127 then 191 else t.pp + 1; { t with pp := p, B := t.B.modify p (· + x), ok := t.ok && p < 256 }
def rnd (pd : Bool) : V F := do
  let q ← els 2; let y ← ch; modify fun t => { t with c := q[0]! + y * (t.c + q[1]!) + y * y * q[1]! }
  if pd then modify fun t => { t with B := t.B.map (· * y) }; pad 1; pad (y + y * y) else need (y ≠ 0)
  return y
def rnds (n : Nat) (pd : Bool) : V Fs := (Array.range n).mapM fun _ => rnd pd
/-- grinding, t stratified columns of W words, paths of d steps, the cap -/
def opn (km : W4) (l d t g W : Nat) (rt : Ws) : V (F × Array (Nat × Ws)) := do
  let n := (g + t * d + 63) / 64; let b ← sq (n + 3); let N := b.foldr (fun x a => a * 2 ^ 64 + x.toNat) 0; need (N % 2 ^ g = 0)
  let K := (Array.range 32).map (cls km); let mut top := #[]; let mut R := #[]
  for j in [0:t] do
    let y := N >>> (g + j * d) % 2 ^ d; let X := j * 2 ^ d + y; let lf ← rd W; let mut cur := kh K[0]! (lf.push (l * 2 ^ 40 + X).toUInt64)
    for e in [0:d] do
      let sb ← rd 4; let pr := if y.testBit e then sb ++ cur else cur ++ sb
      if e + 1 < d then cur := kh K[e + 1]! pr else top := top ++ pr
    R := R.push (X, lf)
  need (kh K[31]! top = rt); return (el b n, R)
def run (s : Sp) (M : Array Mat) (km_ : W4) (x8 : Ws) : V Unit := do
  let e := fun i => s.e[i]!; let nb := e 0; let R := e 1; let ln := e 2; let zk := e 3 % 2; let z := zk = 1; let ns := e 4; let nfin := e 6 % 2 ^ 32; let k0 := e 8; let kk := e 12; let rho := e 16; let mm := e 18
  let lo := 8 - k0; let m0 := nb + lo; let m1 := m0 - kk; let nv := nb + 8; let W0 := R + 3 * zk; let mu_ := 2 ^ mm; let pw := 3 * 2 ^ kk; let k1 := nfin + rho - 1; let k2 := nfin + 3 * mu_ - 1; let mp := max (lg (max k1 k2)) m1
  discard (ab x8); let m ← ab (← rd (4 + zk * (W0 + ns - 1))); let p ← ch
  let r := (Array.range nv).map fun b => if b < 6 then (let x := kf (2 ^ 2 ^ b).toUInt64; x * inv (1 + x)) else frob (b - 6) p; let mu := pows (frob (nv - 6) p) (ln + 1)
  let rc ← els 63; let zz ← ch; let s6 := prod 64 fun j => zz + om j; need (s6 ≠ 0); let zp := (pows zz 62).map (· * s6)
  add (sum 63 fun j => zp[j]! * rc[j]!); modify fun t => { t with B := t.B.mapIdx fun j x => if 128 ≤ j ∧ j < 191 then zp[j - 128]! else x }
  let x ← r.mapM fun a => do let q ← els 2; let y ← ch; add ((a + y) * q[0]! + (a + y * y) * q[1]!); pad (a + y); pad (a + y * y); return y
  let l1 ← if z then do let q ← els 2; let y ← ch; add (y * q[0]! + y * y * q[1]!); pad y; pad (y * y); pure y else pure 0
  let v ← els (4 + 2 * ln); let al := pows (← ch) (3 * ln + 5)
  for l in [0:ln + 2] do
    let ca := al[if l = 0 then 1 else 3 * l]!; let cb := al[if l = 0 then 2 else 3 * l + 1]!
    add (mu[l]! * v[2 * l]! * v[2 * l + 1]! + ca * v[2 * l]! + cb * v[2 * l + 1]!); pad (l1 * ca); pad (l1 * cb)
  let e3 := (eq (x.extract 0 3)).map (· * al[3 * ln + 5]!); let ed := eq (x.extract 3 6); let o := (eq (r.extract 3 6)).map inv; add (sum 8 fun j => e3[j]! * kf x8[j]!)
  let cf := fun q => if q < 4 * ln then #[al[3 * (q / 4) + 3]!, al[3 * (q / 4) + 4]!, mu[q / 4 + 1]!, al[3 * (q / 4) + 5]!][q % 4]! else if q = 8 then mu[ln + 1]! * ed[0]! * o[0]! else
    if q < 16 then 0 else if q < 24 then al[3 * ln + 3]! * ed[q - 16]! * o[q - 16]! else al[3 * ln + 4]! * ed[q - 24]!
  let u8 ← rnds 8 true; let sc := prod 8 (u8[·]!); let uu := u8 ++ x.extract 8
  let l2 ← if z then do let q ← els 1; let y ← ch; add (y * q[0]!); pad y; pure y else pure 0
  let sb ← els 64; let sg := #[← ch, el (← sq 8) 4]; let ew := eq (x.extract 0 8); let T := bits sb (eq u8); let O := ko k
  add (sum 64 fun b => (prod 64 fun j => if j = b then 1 else zz + om j) * inv (prod 64 fun j => if j = b then 1 else om j + om b) *
    sum 3 fun q => (sum 256 fun j => ew[j]! * krow k T O[q]! (256 * b + j)) * if q = 2 then 1 else al[q + 1]!)
  add (sum 64 fun j => frob j ((sum 64 fun b => sb[b]! * dual[j]![b]!) * sg[j / 32]!))
  let rr ← rnds k0 true; let c0 := eq rr
  let l3 ← if z then do let q ← els 2; let y ← ch; modify (fun t => { t with c := q[0]! + y * t.c + y * y * q[1]! }); pure y else pure 1
  let rt1 ← ab (← rd 4); let sd ← sq (2 * rho); let gg ← ab (← rd (k1 + 1)); let (ga, C0) ← opn km_ 0 (e 9) (e 10) (e 11) (ns + W0) (m.extract 0 4); let g0 := pows ga C0.size
  add (sum C0.size fun j => let c := C0[j]!.2; let y := (Array.range W0).map fun a => ns.fold (fun i _ w => w ^^^ km m[4 + a + i]! c[i]!) c[ns + a]!
    g0[j + 1]! * ((if z then l3 * el y R else 0) + sum R fun a => c0[a]! * kf y[a]!))
  let r1 ← rnds kk false; let c1 := eq r1; let rb ← rnds mm false; let pr := prod mm fun b => 1 + rb[b]!; need (pr ≠ 0)
  let hh ← els (nfin / mu_); let ze ← ch; need (ze.c ≠ 0); let g2 ← ab (← rd (k2 + 1)); let tz := ten ze (mp - mm)
  need ((sum (k2 / mu_) fun j => tz[j]! * kf g2[j * mu_ + mu_ - 1]!) * pr = sum hh.size fun j => tz[j]! * hh[j]!)
  let (gb, C1) ← opn km_ 1 (e 13) (e 14) (e 15) pw rt1; let g1 := pows gb C1.size; let z2 := ze * ze; let ib := rb.map fun y => inv (1 + y); let dt := (inv (kf (km ze.b z2.c ^^^ km ze.c z2.b))).a
  add (sum C1.size fun j => let (v, w) := ib.foldl (fun (v, w) y => (v * (y + w), w * w + w)) (sum (pw / 3) fun a => c1[a]! * el C1[j]!.2 (3 * a), om C1[j]!.1)
    let e1 := kf (km dt (km v.b z2.c ^^^ km v.c z2.b)); let e2 := kf (km dt (km ze.b v.c ^^^ km ze.c v.b)); g1[j + 1]! * ⟨0, 1, 0⟩ * (kf (v + ze * e1 + z2 * e2).a + e1 * w + e2 * w * w))
  let ri ← rnds (lg pw) false; let pi := prod ri.size (ri[·]!); let ra ← rnds (mp - mm) false; let t ← get; need (t.i = t.pf.size); if !(← get).ok then return
  let ei := eq ri; let ea := eq ra; let C := (Array.range rho).map fun y => (ei.foldl (fun (a, w) f => (a + f * kf w, km w sd[2 * y + 1]!)) ((0 : F), sd[2 * y]!)).1
  let P := r1 ++ rb ++ ra.extract 0 (m1 - mm); let Q := P.extract 0 lo ++ rr ++ P.extract lo; let G := grid (eq (Q.extract 8)) (eq (Q.extract 0 8))
  let t2 := (Nat.fold 64 (fun j _ (a, u, l) => let f := fun n => prod n fun b => 1 + u[b]! + Q[b]!; let n := k0 + 5
    (a + frob j sg[j / 32]! * (f nv + if z then f (n + 3) * (prod (nv - n - 3) fun b => (1 + u[n + 3 + b]!) * (1 + Q[n + 3 + b]!)) + l * f n * prod (nv - n) fun b => if b = 1 then Q[n + 1]! else 1 + Q[n + b]! else 0),
      u.map fun y => y * y, l * l)) ((0 : F), uu, l2)).1
  let fa := (prod (mp - m1) fun b => 1 + ra[m1 - mm + b]!) * (l3 * (sc * (ev M cf (eq (x.extract 6)) G + sum 8 fun j => e3[j]! * G[256 * s.zb + 168 + j]!) + t2 + l2 * G[96 / 2 ^ lo * 256 + (166 / 2 ^ lo + 1) * 2 ^ lo]!) +
    (if z then let q := eq (P.extract 0 8); (sum 256 fun y => q[y]! * t.B[y]!) * prod (m0 - 8) fun b => 1 + P[8 + b]! else 0) +
    sum C0.size fun j => (P.foldl (fun ((a, w) : F × F) y => (a * (1 + y + y * w), w * w + w)) (g0[j + 1]!, om C0[j]!.1)).1)
  let H := (Array.range (2 ^ mp)).map fun y => pi * ⟨if y < k1 then gg[y]! else 0, if y < k2 then g2[y]! else 0, 0⟩
  need (t.c = pi * (sum hh.size fun j => ea[j]! * hh[j]!) * fa + sum C1.size fun j => let tn := ten (om C1[j]!.1) mp; let u := sum pw fun q => ei[q]! * kf C1[j]!.2[q]!
    g1[j + 1]! * (sum ea.size fun a => ea[a]! * sum mu_ fun b => let y := a * mu_ + b; (H[y]! + if y < rho then u * C[y]! else 0) * tn[b]!) * sum ea.size fun a => ea[a]! * tn[a * mu_]!)
def verify (reg : Ws) (s : Sp) (M : Array Mat) (rank : Nat) (h pf : Ws) : Bool :=
  let kk := dk "pq shielded test proof keys" (#[(2 ^ 54 + 2 ^ 40 + s.e[6]! / 2 ^ 32 * 2 ^ 32 + rank * 2 ^ 12).toUInt64] ++ reg) 8
  ((run k s M (of4 kk) (#[1] ++ h ++ #[s.id.toUInt64, rank.toUInt64, 0])).run ⟨pf, reg, #[], of4 kk 4, .z, 0, 0, 96, 0, .replicate 256 0, true⟩).2.ok
/-- the accumulator A (point, value) is true of the block matrices and of all circuits with id below 2^ib -/
def decider (S : Array (Sp × Array Mat)) (ib : Nat) (A : Fs) : Bool := let er := eq (A.extract 0 14); let eb := eq (A.extract 14 26); let ew := eq (A.extract 26 34); let es := eq (A.extract 34 (39 + ib))
  let T := bits eb ew; let G := grid eb ew; let O := ko k
  A[39 + ib]! = (sum 6 fun q => es[q]! * sum 16384 fun r => er[if q < 3 then r else r % 64 * 256 + r / 64]! * krow k T O[q]! r) + S.foldl (fun a y => if y.1.id < 2 ^ ib then a + ev y.2 (es[32 * y.1.id + ·]!) er G else a) 0
def wide : Array ByteArray := Id.run do
  let O := ko k; let mut v := Array.replicate 200 (⟨.replicate 393216 0⟩ : ByteArray)
  for q in [0:3] do for r in [0:16384] do
    let o := O[q + 3]!; let a := kw k (o + r)
    for i in [a:a + min (kw k (o + r + 1) - a) 16384] do
      let c := kc k (o + 16385 + i); let p := 8 * (16384 * q + r) + c / 2048; v := v.modify (c % 256) fun b => b.set! p (b.get! p ^^^ 1 <<< (c / 256 % 8).toUInt8)
  return v
def Sp.dig (s : Sp) : Ws := let O := offs s.b; let x := fun a b => s.b.extract (8 * a) (8 * b)
  hsh ((List.range 64).foldl (fun v q => v ++ x O[q]! (O[q]! + 1) ++ x (O[q]! + 2) O[q + 1]!) (bytes (s.e.map (·.toUInt64)) ++ x 4 6) ++ k.extract 0 (8 * (ko k)[3]!))
def par {α β} (f : α → β) (l : Array α) : Array β := (l.map fun x => Task.spawn fun _ => f x).map (·.get)
def regKey (S : Array Sp) : Ws := b2 0x6765727170 ((#[1] : Ws) ++ ka ++ (par hsh (wide k)).flatten ++ words (k.extract (8 * (ko k)[6]!) k.size) ++
  (par (fun s => #[s.id, s.r0, s.r1, s.ch, s.ib].map (·.toUInt64) ++ s.dig k) S).flatten)
/-- every byte is read; the words outside the key follow from the shape; all rows and columns are in range; no unread matrix -/
def Sp.ok (s : Sp) : Bool := let b := s.b; let O := offs b; let y := 2 ^ wd b 4 - 1
  [wd b 0, wd b 1, wd b 2, wd b 3, wd b 6, wd b 7, 8 * O[64]!, s.e.size, s.e[1]!, s.e[2]!, s.e[7]!, s.e[8]!] = [s.id, s.zb, s.cap, 42, 1, s.cap, b.size, 19, 52, 1, 2, 6] && wd b 4 ≤ 1 && s.e[0]! ≤ 12 && s.cap ≤ 2 ^ s.e[0]! && 0 < s.id &&
  s.e.all (· < 2 ^ 64) && (List.range 32).all (fun q => s.rows q ≤ if q < 4 ∨ q = 8 ∨ 16 ≤ q then 2 ^ (s.e[0]! + 2) else 0) && (List.range 64).all fun q => let o := O[q]!; let n := wd b o
    (List.range n).all (fun r => r = 0 ∨ wd b (o + 1 + r) ≤ wd b (o + 2 + r)) && wd b (o + 1) = (if n = 0 then 0 else wd b (o + 1 + n)) &&
    (List.range (wd b (o + 1))).all fun i => let x := wd b (o + 2 + n + 4 * i); s.zb ≤ x / 256 ∧ x / 256 + (if q < 32 ∧ wd b 5 ≤ x / 256 then y else 0) < s.cap ∧ 166 ≤ x % 256 ∧ x % 256 < 208
def blkOk : Bool := let O := ko k; 8 * (O[6]! + 8) = k.size && (List.range 6).all fun q => let o := O[q]!
  kw k o = 0 && (Nat.all 16384 fun r _ => kw k (o + r) ≤ kw k (o + r + 1) ∧ kw k (o + r + 1) ≤ kw k (o + r) + 16384) && Nat.all (kw k (o + 16384)) fun i _ => let c := kw k (o + 16385 + i); c < 16384 ∧ c % 256 < 200
/-- Vf of nodeR -/
def Vf (reg : Ws) (S : Array (Sp × Array Mat)) (id rank : Nat) (d : Leaf.Dg) (x : Bytes) : Bool := (S.find? (·.1.id = id)).any fun (s, M) => let w := words ⟨x.toArray⟩; let n := 40 + s.ib
  x.length % 8 = 0 && 3 * n ≤ w.size && s.r0 ≤ rank && rank ≤ s.r1 && verify k reg s M rank (ws4 (decW d)) (w.extract (3 * n)) && decider k S s.ib ((Array.range n).map fun j => el w (3 * j))
/-- bytes of an object of this shape -/
def Sp.len (s : Sp) : Nat := let e := fun i => s.e[i]!; let zk := e 3 % 2; let nf := e 6 % 2 ^ 32; let mu := 2 ^ e 18; let k1 := nf + e 16 - 1; let k2 := nf + 3 * mu - 1; let pw := 3 * 2 ^ e 12
  8 * (3 * (40 + s.ib) + 10 + zk * (e 1 + 17 + e 4) + 3 * (131 + 2 * e 2 + nf / mu) + 6 * (e 0 + 16 + e 8 + e 12 + lg pw + max (lg (max k1 k2)) (e 0 + 8 - e 8 - e 12)) + k1 + k2 + e 10 * (e 4 + e 1 + 3 * zk + 4 * e 9) + e 14 * (pw + 4 * e 13))
/-- the node's registry record, from the key and the rows: the seal is the id above the id bits -/
def rgy (reg : Ws) (S : Array Sp) : Option RecursiveRows.Rgy := do
  let t ← S.find? fun s => 2 ^ s.ib ≤ s.id; let m ← S.find? (·.id = 6); pure ⟨encW (of4 reg), encW (of4 ka), 130 + 3 * t.ib, t.r0 - 2, m.len, t.len, t.id⟩
end LedgerRules.BackendDecider
