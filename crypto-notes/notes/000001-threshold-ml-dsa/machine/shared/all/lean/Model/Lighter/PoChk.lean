import Model.Lighter.Def
import Model.Reject.NumD
import Model.Reject.NumS
import Model.Reject.Test1
/-! Checkers for the polynomial side: definitions only. Coefficients have the scale 2^200, norms 2^300, thresholds 2^100, masses 2^420. -/
namespace Lighter.Po
open Sig Sig.Exp Rej Rej.Num Rej.Num.NumSAux

/-! Moments of an entry. -/
noncomputable def addPow (y : Nat) (acc : List Nat) : Nat → List Nat :=
  List.rec (fun _ => []) (fun a _ ih p => force (Nat.add a p) fun s => force (Nat.mul p y) fun p' => s :: ih p') acc
noncomputable def forceI {α : Type} (x : Int) (k : Int → α) : α :=
  Int.rec (fun n => force n fun m => k (Int.ofNat m)) (fun n => force n fun m => k (Int.negSucc m)) x
noncomputable def normI (l : List Int) : (List Int → List Int) → List Int :=
  List.rec (fun k => k []) (fun x _ ih k => forceI x fun x' => ih fun t => k (x' :: t)) l
/-- All sums of x and the weights w with signs: the powers of the squares of sum / den are added to acc. -/
noncomputable def inner (den : Nat) (w : List Int) : Int → List Nat → List Nat :=
  List.rec (fun x acc => force (x / den).natAbs fun z => force (Nat.mul z z) fun y => normL (addPow y acc 1))
    (fun a _ ih x acc => forceI (x + a) fun u => forceI (x - a) fun v => ih u (ih v acc)) w
noncomputable def outer (den : Nat) (rows : List (List Int)) : List Int → List Nat → List Nat :=
  List.rec (fun w acc => inner den w 0 acc)
    (fun r _ ih w acc => ih (normI (List.zipWith (· + ·) w r) id) (ih (normI (List.zipWith (· - ·) w r) id) acc)) rows
/-- 2^signs times the moments of order 0, 2, …, 2 (H − 1). -/
noncomputable def mom (p : Part) (H : Nat) : List Nat := outer p.den p.rows p.a (List.replicate H 0)

/-- The same moments as the digits of one number in the base B. -/
def pack (B : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => a + B * pack B l
noncomputable def innerP (den B H : Nat) (w : List Int) : Int → Nat → Nat :=
  List.rec (fun x acc => force (x / den).natAbs fun z => if z = 0 then acc + 1 else
      force (Nat.mul (Nat.mul z z) B) fun u => Nat.add acc (Nat.div (Nat.pred (Nat.pow u H)) (Nat.pred u)))
    (fun a _ ih x acc => forceI (x + a) fun u => forceI (x - a) fun v => force (ih v acc) fun acc' => ih u acc') w
noncomputable def outerP (den B H : Nat) (rows : List (List Int)) : List Int → Nat → Nat :=
  List.rec (fun w acc => innerP den B H w 0 acc)
    (fun r _ ih w acc => force (ih (normI (List.zipWith (· - ·) w r) id) acc) fun acc' => ih (normI (List.zipWith (· + ·) w r) id) acc') rows
/-! Hermite coefficients. -/
def spread (s : Nat) : List Nat → Nat → List Int
  | [], _ => []
  | m :: l, c => ((m * c : Nat) : Int) :: 0 :: spread s l (c * s)
noncomputable def rowStep (c : Int) (lo : List Int) : List Int → List Int :=
  List.rec (fun _ => []) (fun x _ ih hi => List.casesOn hi [] fun y hi' => (y - c * x) :: ih hi') lo
/-- The first entries of the rows d, d + 2, …, where the row d holds the means of y^i He_d(y) at the variance v. -/
noncomputable def heads (v : Int) (f : Nat) : Nat → List Int → List Int → List Int :=
  Nat.rec (fun _ _ _ => []) (fun _ ih d r0 r1 =>
    (fun r2 => (fun r3 => r0.headD 0 :: ih (d + 2) r2 r3) (normI (rowStep (((d : Int) + 2) * v) r1 r2.tail) id))
      (normI (rowStep (((d : Int) + 1) * v) r0 r1.tail) id)) f
def var (p : Part) (L : Rat) : Rat := p.G * L / p.n
noncomputable def coefOk (p : Part) (L : Rat) (m e : List Nat) : Bool :=
  let vn := (var p L).num.toNat; let vd := (var p L).den; let an := (1 + p.al).num.toNat; let ad := (1 + p.al).den
  let r0 := normI (spread (vd * vd) m 1) id
  let b := normI (heads ((vn * vd : Nat) : Int) e.length 0 r0 r0.tail) id
  Nat.ble e.length m.length && (List.range e.length).all fun j => j == 0 ||
    Nat.ble ((b.getD j 0).natAbs ^ 2 * (vd * ad) ^ (2 * j) * 2 ^ 200) (e.getD j 0 * (vn * an) ^ (2 * j) * 4 ^ p.signs * vd ^ (4 * j) * fact (2 * j))
/-- The tail at the variance tn / td, with X, C and a bound u on the exponential. -/
structure Tail where
  (tl tn td X C u : Nat)
def tailOk (p : Part) (L : Rat) (zb H : Nat) (t : Tail) : Bool :=
  let an := (1 + p.al).num.toNat; let ad := (1 + p.al).den
  Nat.ble (ad * t.td) (t.tn * an) && Nat.blt t.tn t.td && Nat.ble (zb * zb * (var p L).den) (t.X * (var p L).num.toNat) &&
  Nat.blt (2 * t.X * t.tn) ((t.td + t.tn) * 2 ^ 40) && Nat.ble (Sm.posHi (2 ^ 400) 40 (2 * t.X * t.tn) (t.td + t.tn)) (t.u * 2 ^ 400) &&
  Nat.ble (t.u * (t.td * t.td)) (t.C * t.C * (t.td * t.td - t.tn * t.tn)) &&
  Nat.ble (t.C * (ad * t.td) ^ (2 * H) * 2 ^ 200) (t.tl * (an * t.tn) ^ (2 * H))

/-! Terms and norms. -/
noncomputable def cpN (l : List Nat) (k : Nat) : List Nat := Nat.rec (1 :: List.replicate 79 0) (fun _ ih => CoefAux.convD l ih) k
/-- S / den bounds the square of a norm before the factor choose n k; b / 2^300 bounds the norm. -/
def sqOk (n k X den b : Nat) : Bool := Nat.ble (n ^ (2 * k) * X * 2 ^ 600) (b * b * (fact k * fact k) * den)
def okP (n k r x : Nat) (p : Ent) : Bool :=
  Nat.ble 1 p.1 && Nat.ble 1 p.2.1 && Nat.ble 1 p.2.2.2 &&
  Nat.ble ((dfact r * dfact r * x) ^ p.1 * muN k n (2 * p.1 * r) * (2 ^ p.2.2.1 * n ^ k) ^ (2 * p.1))
    (((p.2.1 - 1) * fact k) ^ (2 * p.1) * ((fact (2 * r) * 2 ^ (200 * k)) ^ p.1 * n ^ (2 * p.1 * r)))
def TN (p : Ent) : Nat := (p.2.1 * 2 ^ 100) ^ (2 * p.1) * 2 ^ 420 / (p.2.2.2 * 2 ^ p.2.2.1) ^ (2 * p.1) + 1
/-- The terms (k, r) with r below the length of the row, at both levels, and the norm b of their sum. -/
noncomputable def rowOk (n k : Nat) (cp : List Nat) (row : List (Ent × Ent)) (b : Nat) : Bool :=
  Nat.ble row.length 80 && (row.zipIdx.all fun x => force (cp.getD x.2 0) fun c => okP n k x.2 c x.1.1 && okP n k x.2 c x.1.2) &&
  sqOk n k (sumTo row.length fun r => dfact r * (n / k) ^ (row.length - r) * cp.getD r 0) ((n / k) ^ row.length * 2 ^ (200 * k)) b
/-- The degrees 2 j with j ≥ R of the sets of size k, by the weight z = u / v up to J and by the total mass beyond. -/
noncomputable def chernOk (n k R : Nat) (e : List Nat) (tl : Nat) (c : Nat × Nat × Nat × Nat) : Bool :=
  let u := c.1; let v := c.2.1; let J := c.2.2.1; let ν := n / k; let R' := max R (2 * k)
  Nat.ble 1 u && Nat.ble u v && Nat.ble R' J && Nat.ble (dfact J * v ^ (J - R')) (dfact R' * (ν * u) ^ (J - R')) &&
  sqOk n k (dfact R' * v ^ R' * ν ^ (J - R') * horner u v (e ++ [tl]) ^ k + dfact J * u ^ R' * (e.sum + tl) ^ k)
    (ν ^ J * u ^ R' * 2 ^ (200 * k)) c.2.2.2
def manyOk (n k0 chi b : Nat) : Bool :=
  Nat.ble 1 k0 && Nat.ble (2 * (n * chi)) (2 ^ 200) && Nat.ble (2 * (n * chi) ^ k0 * 2 ^ 600) (b * b * fact k0 * 2 ^ (200 * k0))

/-! The shift of the main polynomial, degree by degree. -/
noncomputable def gam (n R : Nat) (a f c : List Nat) (d : Nat) : List Nat :=
  force (csq (f.getD d 0 * dfact ((d + 1) / 2) * n ^ (d / 2) * 2 ^ 40) 1) fun b =>
    normL ((List.range (R - (d / 2 + 1))).map fun i => let r := d / 2 + 1 + i
      b * (n * a.getD r 0 * n ^ (R - r)) * (f.getD (2 * r) 0 / (f.getD d 0 * f.getD (2 * r - d) 0)) * c.getD (2 * r - d) 0)
noncomputable def gams (n R : Nat) (e : List Nat) : List (List Nat) :=
  let a := normL ((List.range R).map fun r => csq (e.getD r 0 * 2 ^ 600) (fact (2 * r)))
  let f := normL ((List.range (2 * R)).map fact)
  let c := normL ((List.range (2 * R)).map fun t => csq (dfact t * 2 ^ 40) 1)
  (List.range (2 * R)).map (gam n R a f c)
/-- At the squared norm u / v of the shift: the norm is at most s and the mean at most z. -/
noncomputable def shiftOk (n R : Nat) (g : List (List Nat)) (u v : Nat) (s z : Rat) : Bool :=
  let h := fun d => horner u v (g.getD d [])
  Nat.ble (sumTo (2 * R) (fun d => force (h d) fun x => (if d % 2 = 0 then u * u else u * v) * (x * x)) * s.den ^ 2)
    (s.num.toNat ^ 2 * (v * (2 ^ 440 * n ^ R)) ^ 2) && Nat.ble (u * h 0 * z.den) (z.num.toNat * (v * (2 ^ 440 * n ^ R)))

structure Cert where
  e : List Nat
  tail : Tail
  rows : List (List (Ent × Ent))
  low : List Nat
  chern : List (Nat × Nat × Nat × Nat)
  many : Nat
  (t0 t1 : Nat)
def dflt : Ent := (1, 2, 400, 1)
def q4 (a b c d : Nat) : Nat × Nat × Nat × Nat := (a, b, c, d)
def en (a b c d a' b' c' d' : Nat) : Ent × Ent := ((a, b, c, d), (a', b', c', d'))
namespace Cert
variable (c : Cert)
def R (k : Nat) : Nat := (c.rows.getD (k - 1) []).length
/-- The norm of the last term, times 2^300. -/
def hb : Nat := 1 + c.many + sumTo c.chern.length fun k => (c.chern.getD k (0, 0, 0, 0)).2.2.2
def J : Nat := 80 * c.rows.length + 1
def ent (l : Bool) (j : Nat) : Ent := if j < 80 * c.rows.length then
    (fun x : Ent × Ent => if l then x.2 else x.1) ((c.rows.getD (j / 80) []).getD (j % 80) (dflt, dflt))
  else (1, c.hb + 1, 300, if l then c.t1 else c.t0)
noncomputable def rowsOk (n : Nat) (k : Nat) : Bool := rowOk n (k + 1) (cpN (c.e.take 80) (k + 1)) (c.rows.getD k []) (c.low.getD k 0)
noncomputable def restOk (n : Nat) : Bool :=
  c.e.getD 0 1 == 0 && c.e.getD 1 1 == 0 && Nat.ble 1 c.rows.length && Nat.ble c.rows.length c.chern.length && Nat.ble c.chern.length n &&
  Nat.ble 1 c.t0 && Nat.ble 1 c.t1 && (c.rows.all fun r => Nat.ble r.length c.e.length) &&
  (c.chern.zipIdx.all fun x => chernOk n (x.2 + 1) (c.R (x.2 + 1)) c.e c.tail.tl x.1) && manyOk n (c.chern.length + 1) (c.e.sum + c.tail.tl) c.many
def le (a s : Nat) (x : Rat) : Bool := Nat.ble (a * x.den) (x.num.toNat * 2 ^ s)
def sumsOk (κ τ : Bool → Rat) (f r : Rat) : Bool :=
  ([false, true].all fun l => le (sumTo c.J fun j => (c.ent l j).2.2.2) 100 (κ l) && le (sumTo c.J fun j => TN (c.ent l j)) 420 (τ l)) &&
  le (c.low.getD 0 0) 300 f && le (c.hb + sumTo (c.rows.length - 1) fun k => c.low.getD (k + 1) 0) 300 r
noncomputable def shiftsOk (n : Nat) (Bt z : Rat) (s : Nat → Rat) : Bool :=
  (fun g => (List.range 33).all fun k => shiftOk n (c.R 1) g (k * Bt.num.toNat) Bt.den (s k) z) (gams n (c.R 1) c.e)
end Cert
end Lighter.Po
