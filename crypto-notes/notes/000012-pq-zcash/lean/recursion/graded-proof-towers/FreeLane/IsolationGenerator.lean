import TowerProofs.KeyVerifierSpec
/-! The reference tree behind a lane, as a generator: the draw of (rc, nu) is replaced. All of Lnx is advice. -/
namespace TowerProofs.ReferenceVerifier
class Al (V : Type) where
  con : Q → V
  sum : List V → V
  view : Array Q → V → V
  frb : V → Nat → V
  dot : List (V × V) → V → V
instance : Al Tm := ⟨.con, sum, .view, fr, fun p c => dot p c⟩
inductive Sop | con (c : Q) | sum (l : List Nat) | view (m : Array Q) (a : Nat) | frb (a j : Nat) | dot (p : List (Nat × Nat)) (c : Nat)
/-- a draw: words read before it, ground bits, the place in rc that its first coin takes -/
structure Dr where
  (nw G : Nat)
  t : Option Nat
/-- draws before th, th's draw, draws after it; o = any program on the words and coins so far; l = sums of (value of l) x (value of o), from la; v = the first claim; w io = (lane, weight); z = weights of the 64 bits -/
structure Lnx where
  a : List Dr
  d : Dr
  b : List Dr
  o : List Sop
  l : List (List (Nat × Nat))
  v : Nat
  w : Nat → List (Nat × Nat)
  z : List Nat
section
variable {V : Type} [Al V]
def gt (A : Array V) (i : Nat) : V := A.getD i (Al.con 0)
def ex1 (p : List Sop) (A : Array V) : Array V := p.foldl (fun A o => A.push (match o with
  | .con c => Al.con c | .sum l => Al.sum (l.map (gt A)) | .view m a => Al.view m (gt A a) | .frb a j => Al.frb (gt A a) j | .dot p c => Al.dot (p.map fun x => (gt A x.1, gt A x.2)) (gt A c))) A
def ex2 (O : Array V) (p : List (List (Nat × Nat))) (L : Array V) : Array V := p.foldl (fun L o => L.push (Al.dot (o.map fun x => (gt L x.1, gt O x.2)) (Al.con 0))) L
def upd (d : Dr) (m : List V) (c : V) (s : Array V × (Nat → V)) : Array V × (Nat → V) := ((s.1 ++ m).push c, fun i => if d.t = some i then c else s.2 i)
/-- reduction mod X^127 + X + 1, and the bits -/
def canM : Array Q := mat fun i => if i < 127 then Q.of (2 ^ i) else Q.of 3
def bitM : Array (Array Q) := (Array.range 128).map fun j => mat fun i => if i = j then 1 else 0
def ph (t : List V) (a : V) : V := let b := Al.dot [] (Al.view canM a); Al.dot ((t.take 127).zipIdx.map fun x => (Al.view (bitM.getD x.2 #[]) b, x.1)) (Al.con 0)
/-- rc, first claim, weights of lanes, weights of bits; t = powers of th, c = coins of rc, A = all words and coins, n = the last draw -/
def sw (J : Lnx) (ln nr : Nat) (t : List V) (c : Nat → V) (A : Array V) (n : List V) : List V × V × (Nat → List (Nat × V)) × List V :=
  let rc := (List.range ln).map fun i => ph t (c i); let O := ex1 J.o (A ++ (t ++ rc)); let L := ex2 O J.l #[n.getD nr (Al.con 0)]
  (rc ++ n.take nr, gt L J.v, fun io => (J.w io).map fun x => (x.1, gt L x.2), J.z.map (gt O))
end
def segG : List Dr → Array Tm × (Nat → Tm) → G (Array Tm × (Nat → Tm))
  | [], s => pure s
  | d :: l, s => rcv d.nw >>= fun m => raw d.G 1 >>= fun c => segG l (upd d m (g c 0) s)
namespace Vk
open Fmt
variable (k : Vk) (J : Lnx)
def swG : G (LV × Tm × (Nat → List (Nat × Tm)) × LV) := segG J.a (#[], fun _ => 0) >>= fun s => rcv J.d.nw >>= fun m => raw J.d.G 1 >>= fun c => segG J.b (upd J.d m (g c 0) s) >>= fun u =>
  k.f.coins 5 (k.NRB + 1) >>= fun n => pure (sw J (k.f.gg + 3) k.NRB (pw (g c 0) 128) s.2 u.1 n)
def mle (w : List (Nat × Tm)) (e : Array Tm) (l : Nat) : Tm := dot (w.filterMap fun x => if x.1 / 2 % 25 = l ∧ x.1 / 50 < 64 * k.f.nU then some (x.2, e[x.1 / 50]!) else none)
def runI : G LV := do
  let f := k.f; let gg := f.gg; let no := 2 ^ 32 - 1; let P ← f.pins 0 0 (f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩); let S ← new f.ns (.stm 1 · f.ns); say (.lag 128); let na := k.P.az.length
  let z ← k.swG J; let rc := z.1; let nu := (List.range' 1 (na + k.fx.size - 1)).foldl (fun (n : Array Tm) i => n.push (n[i - 2 ^ i.log2]! * g rc (gg + 3 + i.log2))) #[1]
  let x ← rep (fun i => k.stage (k.DM - i)) k.DM 0 (rc.take (gg + 3), z.2.1, k.P.az.zipIdx.foldl (fun a (w, i) => a.modify w (nu[i]! :: ·)) (k.P.w.map fun _ => []), k.P.w.map fun _ => [])
  let rc := x.1; let (v, s) := k.pull 0 x.2.1 x.2.2; let hf := fun h => mat fun i => if i / 64 = h then Q.of (2 ^ (i % 64)) else 0; let (lo, hi) := (hf 0, hf 1)
  let PB := ({ f with nm := 0, np := 4 * k.ni }.pubs (S.flatMap fun x => [.view lo x, .view hi x]) rc).tail
  let r ← f.rounds (k.LC + 6) (dot (k.ord.filterMap fun i => match k.P.w[i]? with | some (KeccakPrograms.Wire.pub j) => some ((fin s i).1, g PB j) | _ => none) (sum (v :: k.P.fx.zipIdx.map fun (x, i) => .sc x.2.2 nu[na + i]!)))
  let rb := r.1.reverse; let e := (eqt rb (64 * f.nU)).toArray
  let lw := grp (k.fx.toList.zipIdx.flatMap fun (x, i) => x.zipIdx.filterMap fun (l, j) => if l = no then none else some ([l], if j = 2 ∨ j = 3 ∨ j = 5 then Tm.sc (Q.of (2 ^ 64)) nu[na + i]! else nu[na + i]!))
  let gr := grp ((k.ord.flatMap fun i => match k.key[i]! with
      | m :: ln => let o := (fin s i).1; ((ln.filter (· ≠ no)).map (· / 50)).eraseDups.map fun t => (m :: ln.map fun l => if l ≠ no ∧ l / 50 = t then l % 50 else no, (o, e[t]!))
      | _ => []) ++ lw.map fun q => ([0, q.1.head! % 50, no, no, no], (sum q.2, e[q.1.head! / 50]!)))
  let A := grp (gr.flatMap fun q => let x := dot q.2; q.1.tail.zipIdx.filterMap fun (l, u) => if l = no then none else some ([l, q.1.head!, u / 2], x))
  let lanes := fun io (wz : LV) => let y := cm (ip z.2.2.2 wz); (R 25).map fun l => dot ((k.mle (z.2.2.1 io) e l, y) :: A.filterMap fun q => if q.1.head! = 2 * l + io then some (sum q.2, cm (sum (wz.zipIdx.map fun (w, z) => .sc (k.P.mp[q.1[1]!]!)[64 * q.1[2]! + z]! w))) else none)
  let v1 ← rcv 1; let (v, th, ti) ← k.laur (r.2 + g v1 0); let q := sl rb k.LC 6 ++ [g rc gg]; let T0 := eqt (rb.take k.LC) f.nU
  let (v, y) ← k.klay 24 v th (kaps ti (lanes 1 (pw ti 64))) (eqt (rc.drop (gg + 1))) (eqt q) (rc.take gg ++ rb.take k.LC) (T0.take f.neu)
  let m ← f.ch 0; let xi ← f.rounds 11 (dot [(m, v)] (g v1 0)); let a ← rcv 2; let e5 := eqt (xi.1.take 5) 25; let e6 := eqt (xi.1.drop 5)
  ck [(ip e5 (lanes 0 e6), g a 0), (m * ip e5 (lt y[0]! ((R 64).map fun i => ip (y[1]!.rotateLeft i) e6)), g a 1)] xi.2
  let n ← f.ch 0; let s ← rcv 32; ck [(n, g a 1)] (ip (eqt ([3, 4, 8, 9, 10].map (g xi.1))) s + g a 0)
  f.pcs P ([], [], s) fun sg GV => let RS := GV.drop 6; let ic := [1, 2, 3, 0, 4, 5, 6, 7, 8].map (g RS); let wl := eql (ic.take 2); let e := eql (ic.drop 2); let es := eql (sl RS (9 + gg) 2)
    let U := eql (sl RS (11 + gg) (f.LN - 1 - gg)) ((f.nU + 3) / 4); let ET := (R f.nU).map fun u => g U (u / 4) * g es (u % 4)
    dot ((R 32).map fun j => let m := fun (x : Tm) (a b : LV) => prod x ((a.reverse.zip b).map fun y => fr y.1 j + y.2 + 1)
      (m (g sg j) ([0, 1, 2, 5, 6, 7].map (g xi.1)) GV, dot [(m (m 1 (rc.take gg) (RS.drop 9)) (q ++ rc.drop (gg + 1)) ic, ip T0 ET 0 j),
        (m (fr n j) (y[3]!.take gg) (RS.drop 9) * ip y[4]! ET 0 j * ip y[2]! e 0 j, sum ((R 4).map fun i => .sc (sq j (f.v i)) (g wl i)))]))
  pure S
def refI : List Ins := (k.runI J 0).2.2
/-- each place of rc is taken by one draw before th's; ground bits -/
def lnOk : Bool := let r := J.a.filterMap (·.t); decide (r.Nodup ∧ (∀ i < k.f.gg + 3, i ∈ r) ∧ (∀ d ∈ J.a, d.t ≠ none → 1 + k.f.X ≤ d.G ∧ d.G ≤ 64) ∧ k.f.X ≤ J.d.G ∧ J.d.G ≤ 64 ∧ 126 * (k.f.gg + 3) ≤ 2 ^ (J.d.G - k.f.X) ∧ k.NRB < 32)
end Vk
end TowerProofs.ReferenceVerifier
