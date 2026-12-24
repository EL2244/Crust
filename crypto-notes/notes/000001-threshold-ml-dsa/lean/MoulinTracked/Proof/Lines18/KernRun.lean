namespace MoulinTracked.Proof.Lines18.Kern

noncomputable section

structure Lev where
  (ua da ub db J r0 : Nat)

structure Sett where
  (an ad kn kd f eu lo low c1 c2 c3 pd : Nat)

structure Typ where
  (w1 n1 w2 n2 w3 n3 w4 n4 N : Nat)

def force {α : Type} (n : Nat) (k : Nat → α) : α := Nat.casesOn (motive := fun _ => α) (Nat.add n 1) (k n) fun m => k m
def sumTo (f : Nat → Nat) (n : Nat) : Nat := Nat.rec 0 (fun k acc => Nat.add acc (f k)) n
def mu (x y : Nat) : Nat := Nat.add (Nat.shiftRight (Nat.mul x y) 320) 1
def pw (x fuel : Nat) : Nat → Nat :=
  Nat.rec (fun _ => Nat.pow 2 320) (fun _ ih n => force (Nat.div n 2) fun h =>
    cond (Nat.beq (Nat.mod n 2) 1) (mu (mu (ih h) (ih h)) x) (mu (ih h) (ih h))) fuel
def ex (L : Lev) (m n : Int) : Nat :=
  mu (pw (cond (decide (0 ≤ m)) L.ua L.da) 40 m.natAbs) (pw (cond (decide (0 ≤ n)) L.db L.ub) 40 n.natAbs)
def geo (x c i : Nat) : Nat := Nat.rec x (fun _ ih => mu ih c) i
def quad (v s c i : Nat) : Nat := Nat.rec v (fun k ih => mu ih (geo s c k)) i
def cst (L : Lev) (a bb e n : Nat) : Nat :=
  let A : Int := a
  let B : Int := (bb : Int) - 4
  let m : Int := (A + B) * e
  match n with
  | 0 => ex L (m ^ 2) (m ^ 2)
  | 1 => ex L (4 * A * m + 4 * A ^ 2) (4 * B * m + 4 * B ^ 2)
  | 2 => ex L (8 * A ^ 2) (8 * B ^ 2)
  | 3 => ex L (4 * B * m + 4 * B ^ 2) (4 * A * m + 4 * A ^ 2)
  | 4 => ex L (8 * A * B) (8 * A * B)
  | 5 => ex L (8 * B ^ 2) (8 * A ^ 2)
  | 6 => ex L ((A * e) ^ 2) 0
  | 7 => ex L (4 * A * (A * e) + 4 * A ^ 2) 0
  | _ => ex L (8 * A ^ 2) 0
def peak (L : Lev) (a e i : Nat) : Nat := quad (cst L a 4 e 6) (cst L a 4 e 7) (cst L a 4 e 8) i
def cut (x : Nat) : Nat := cond (Nat.ble x (Nat.pow 2 404)) (Nat.add (Nat.shiftRight x 284) 1) (Nat.pow 2 120)
def go (c : Nat) (fin : Nat → Nat) (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun v _ => fin v) (fun _ ih v r =>
    Nat.rec (motive := fun _ => Nat) 0 (fun v' _ => Nat.rec (motive := fun _ => Nat) 0 (fun r' _ =>
      Nat.add (cut v) (Nat.shiftLeft (ih v' r') 224))
      (Nat.add (Nat.shiftRight (Nat.mul r c) 320) 2)) (Nat.add (Nat.shiftRight (Nat.mul v r) 320) 2)) n
def row (L : Lev) (a bb e i : Nat) : Nat :=
  force (quad (cst L a bb e 0) (cst L a bb e 1) (cst L a bb e 2) i) fun v =>
    force (geo (cst L a bb e 3) (cst L a bb e 4) i) fun r => force (cst L a bb e 5) fun c =>
      go c (cond (Nat.ble (Nat.add L.r0 (Nat.mul 4 (Nat.add (Nat.mul 2 i) e)))
        (Nat.add (Nat.mul a (Nat.add (Nat.mul 2 L.J) e)) (Nat.mul bb (Nat.add (Nat.mul 2 i) e)))) cut
        fun _ => cut (peak L a e i)) L.J v r
def pairs : Nat → List (Nat × Nat × Nat)
  | 0 => [(1, 40, 0), (4, 40, 2), (6, 40, 4), (4, 40, 6), (1, 40, 8)]
  | 1 => [(1, 39, 1), (3, 39, 3), (3, 39, 5), (1, 39, 7), (1, 41, 1), (3, 41, 3), (3, 41, 5), (1, 41, 7)]
  | 2 => [(1, 38, 2), (2, 38, 4), (1, 38, 6), (2, 40, 2), (4, 40, 4), (2, 40, 6), (1, 42, 2), (2, 42, 4), (1, 42, 6)]
  | 3 => [(1, 37, 3), (1, 37, 5), (3, 39, 3), (3, 39, 5), (3, 41, 3), (3, 41, 5), (1, 43, 3), (1, 43, 5)]
  | _ => [(1, 36, 4), (4, 38, 4), (6, 40, 4), (4, 42, 4), (1, 44, 4)]
def seg (L : Lev) (e i : Nat) (l : List (Nat × Nat × Nat)) : Nat :=
  List.rec 0 (fun x _ acc => Prod.rec (fun c y => Prod.rec (fun a bb => Nat.add acc (Nat.mul c (row L a bb e i))) y) x) l
def ent (tb : List (List Nat)) (p : Nat) : Nat := (tb.getD (Nat.div p 32) []).getD (Nat.mod p 32) 0
def md (x n : Nat) : Nat := Nat.shiftLeft (Nat.mod (Nat.shiftRight x (Nat.add 7 (Nat.mul 40 n))) (Nat.pow 2 40)) (Nat.mod x 128)
def allTo (f : Nat → Bool) (n : Nat) : Bool := Nat.rec true (fun k acc => Bool.and acc (f k)) n
def okAt (L : Lev) (tb : List (List Nat)) (p : Nat) : Bool :=
  force (Nat.div p 2) fun i => force (Nat.mod p 2) fun e => Bool.and (Nat.ble (Nat.mod (ent tb p) 128) 81)
    (allTo (fun k => allTo (fun j => Nat.ble (Nat.mod (Nat.shiftRight (seg L e i (pairs k)) (Nat.mul 224 j)) (Nat.pow 2 224))
      (md (ent tb p) (Nat.add (Nat.mul 24 k) j))) 24) 5)
def okFrom (L : Lev) (tb : List (List Nat)) (lo n : Nat) : Bool := allTo (fun i => force (Nat.add lo i) (okAt L tb)) n
/-- `d + a * 2 ^ 224`, through numbers whose lowest bits differ. -/
def stacked (d a : Nat) : Nat := Nat.sub (Nat.add (Nat.mul a (Nat.add (Nat.pow 2 224) 1)) d) a
def unp (n : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 0) (fun _ ih x => Nat.rec (motive := fun _ => Nat) 0 (fun y _ =>
    stacked (Nat.mod x (Nat.pow 2 40)) (ih y)) (Nat.add (Nat.shiftRight x 40) 1)) n
def blk (tb : List (List Nat)) (p : Nat) : Nat := Nat.shiftLeft (unp 120 (Nat.shiftRight (ent tb p) 7)) (Nat.mod (ent tb p) 128)
def hist (p : Nat) : Nat := Nat.shiftLeft 1 (Nat.mul 224 (Nat.sub 23 (Nat.div p 2)))
def dist (p w : Nat) : Nat := Nat.add (Nat.sub p w) (Nat.sub w p)
def tr (f : Nat → Nat) (w k : Nat) : Nat → Nat :=
  Nat.rec f (fun _ ih p => Nat.rec (motive := fun _ => Nat) 0 (fun p1 _ => Nat.rec (motive := fun _ => Nat) 0
    (fun p2 _ => Nat.add (ih p1) (ih p2)) (Nat.add (Nat.add (Nat.sub p w) (Nat.sub w p)) 1)) (Nat.add p (Nat.succ w))) k
def tr4 (T : Typ) (f : Nat → Nat) (k1 k2 k3 k4 : Nat) : Nat → Nat := tr (tr (tr (tr f T.w1 k1) T.w2 k2) T.w3 k3) T.w4 k4
def comp {α : Type} (T : Typ) (k1 k2 k3 k4 : Nat) (g : Nat → Nat → Nat → Nat → α) : α :=
  force (Nat.sub T.n1 k1) fun m1 => force (Nat.sub T.n2 k2) fun m2 => force (Nat.sub T.n3 k3) fun m3 =>
    force (Nat.sub T.n4 k4) fun m4 => g m1 m2 m3 m4
def prod (tb : List (List Nat)) (T : Typ) (k1 k2 k3 k4 : Nat) : Nat := comp T k1 k2 k3 k4 fun m1 m2 m3 m4 =>
  Nat.add (Nat.mul (tr4 T (blk tb) k1 k2 k3 k4 22) (tr4 T hist m1 m2 m3 m4 0))
    (Nat.mul (tr4 T (blk tb) k1 k2 k3 k4 0) (tr4 T hist m1 m2 m3 m4 22))
def dig (y k : Nat) : Nat := Nat.mod (Nat.shiftRight y (Nat.mul 224 (Nat.add (Nat.mul 24 k) 23))) (Nat.pow 2 224)
def khi (tb : List (List Nat)) (cn : Nat) (T : Typ) (k1 k2 k3 k4 k0 : Nat) : Nat := comp T k1 k2 k3 k4 fun m1 m2 m3 m4 =>
  Nat.add (Nat.shiftRight (Nat.mul cn (Nat.add (dig (prod tb T k1 k2 k3 k4) k0)
    (dig (prod tb T m1 m2 m3 m4) (Nat.sub 4 k0)))) (Nat.add 42 T.N)) 1
/-- `a * 2 ^ 64 / p` in two steps of 32 bits. -/
def scaled (a p : Nat) : Nat := force (Nat.shiftLeft a 32) fun b =>
  Nat.add (Nat.shiftLeft (Nat.div b p) 32) (Nat.div (Nat.shiftLeft (Nat.mod b p) 32) p)
def tay (y n : Nat) : Nat :=
  Nat.rec (Nat.pow 2 64) (fun k ih => Nat.add (Nat.pow 2 64) (Nat.div (Nat.shiftRight (Nat.mul y ih) 64) (Nat.sub 9 k))) n
def agr (T : Typ) (j k1 k2 k3 k4 : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul k1 (Nat.pow T.w1 j)) (Nat.mul k2 (Nat.pow T.w2 j)))
    (Nat.add (Nat.mul k3 (Nat.pow T.w3 j)) (Nat.mul k4 (Nat.pow T.w4 j)))
def tilt (S : Sett) (r : Nat) : Nat :=
  Nat.add (Nat.div (Nat.shiftLeft S.eu 64)
    (tay (scaled (Nat.mul S.kn (Nat.mul r r)) (Nat.mul S.kd 43797924)) 9)) 1
def m22 (V W R : Int) : Int := V * V + 2 * (R * R) - 2 * W
def m31 (V R R4 : Int) : Int := 3 * V * R - 2 * R4
def m33 (V W R R4 R6 : Int) : Int := 9 * (V * V) * R + 6 * (R * R * R) - 12 * V * R4 - 18 * R * W + 16 * R6
def rl (k0 : Nat) : Int := 2 * (k0 : Int) - 4
def pc (S : Sett) (k0 n : Nat) : Int :=
  match n with
  | 0 => S.c1 * rl k0 + S.c3 * (9 * 11391608 ^ 2 * rl k0)
  | 1 => S.c2 * m22 1604 4 (rl k0)
  | 2 => S.c3 * m33 1604 4 (rl k0) (rl k0) (rl k0)
  | 3 => -(S.c3 * (6 * 11391608 * m31 1604 (rl k0) (rl k0)))
  | _ => -(S.c2 * 11391608 ^ 2)
def uc (S : Sett) (W4 : Int) (k0 n : Nat) : Int :=
  match n with
  | 0 => pc S k0 1 * (7102 * 7102 - 2 * W4) + pc S k0 4 + S.pd
  | 1 => pc S k0 0 + pc S k0 2 * (9 * (7102 * 7102) - 18 * W4) + 3 * 7102 * pc S k0 3
  | 2 => 2 * pc S k0 1
  | 3 => 6 * pc S k0 2
  | 4 => -(12 * 7102 * pc S k0 2) - 2 * pc S k0 3
  | _ => 16 * pc S k0 2
def qc (T : Typ) (S : Sett) (k0 n : Nat) : Int :=
  let W4 : Int := agr T 4 T.n1 T.n2 T.n3 T.n4
  let W6 : Int := agr T 6 T.n1 T.n2 T.n3 T.n4
  let u := uc S W4 k0
  match n with
  | 0 => u 0 - 6618 * u 1 + 6618 * 6618 * u 2 - 6618 * 6618 * 6618 * u 3 - W4 * u 4 - W6 * u 5
  | 1 => 2 * u 1 - 4 * 6618 * u 2 + 6 * (6618 * 6618) * u 3
  | 2 => 4 * u 2 - 12 * 6618 * u 3
  | 3 => 8 * u 3
  | 4 => 2 * u 4
  | _ => 2 * u 5
def qp (T : Typ) (S : Sett) (k0 n : Nat) : Nat := (qc T S k0 n).toNat
def qn (T : Typ) (S : Sett) (k0 n : Nat) : Nat := (-qc T S k0 n).toNat
def hor (g : Nat → Nat) (a2 a4 a6 : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (g 3) a2) (g 2)) a2) (g 1)) a2) (g 0))
    (Nat.add (Nat.mul (g 4) a4) (Nat.mul (g 5) a6))
def pf (T : Typ) (S : Sett) (a2 a4 a6 k0 : Nat) : Nat :=
  cond (Nat.beq S.pd 0) (Nat.pow 2 64) (force (hor (qp T S k0) a2 a4 a6) fun x => force (hor (qn T S k0) a2 a4 a6) fun y =>
    cond (Nat.ble y x) (scaled (Nat.sub x y) S.pd)
      (Nat.add (scaled (Nat.sub y x) S.pd) (Nat.add S.low S.lo)))
def mx (a b : Nat) : Nat := Nat.add a (Nat.sub b a)
def one (S : Sett) (h k p : Nat) : Nat :=
  Nat.pow (Nat.lor (Nat.add (Nat.shiftRight (Nat.mul h (mx (Nat.sub (Nat.add (Nat.add (Nat.div (Nat.mul S.an k) S.ad) p) 2) S.lo)
    S.low)) 64) 1) 1) S.f
def fact (n : Nat) : Nat := Nat.rec 1 (fun k ih => Nat.mul (Nat.add k 1) ih) n
def bin (n k : Nat) : Nat := Nat.div (fact n) (Nat.mul (fact k) (fact (Nat.sub n k)))
def term (tb : List (List Nat)) (cn : Nat) (T : Typ) (S : Sett) (k1 k2 k3 k4 : Nat) : Nat :=
  force (agr T 2 k1 k2 k3 k4) fun a2 => force (agr T 4 k1 k2 k3 k4) fun a4 => force (agr T 6 k1 k2 k3 k4) fun a6 =>
    force (dist (Nat.mul 2 a2) 6618) fun r =>
      sumTo (fun k0 => Nat.mul (bin 4 k0) (one S (tilt S r) (khi tb cn T k1 k2 k3 k4 k0) (pf T S a2 a4 a6 k0))) 5
def part (tb : List (List Nat)) (cn : Nat) (T : Typ) (S : Sett) (k1 : Nat) : Nat :=
  Nat.mul (bin T.n1 k1) (sumTo (fun k2 => Nat.mul (bin T.n2 k2) (sumTo (fun k3 => Nat.mul (bin T.n3 k3)
    (sumTo (fun k4 => Nat.mul (bin T.n4 k4) (term tb cn T S k1 k2 k3 k4)) (Nat.add T.n4 1))) (Nat.add T.n3 1))) (Nat.add T.n2 1))
def chk (tb : List (List Nat)) (cn : Nat) (T : Typ) (S : Sett) (lo n m : Nat) : Bool :=
  Nat.blt (Nat.shiftRight (sumTo (fun i => force (Nat.add lo i) (part tb cn T S)) n)
    (Nat.sub (Nat.add (Nat.mul 64 S.f) (Nat.add T.N 4)) 60)) m

def t0 : Typ := ⟨8, 80, 12, 3, 7, 2, 11, 8, 93⟩
def t1 : Typ := ⟨9, 70, 8, 11, 6, 5, 4, 4, 90⟩
def t2 : Typ := ⟨8, 60, 10, 26, 7, 2, 4, 5, 93⟩

end

end MoulinTracked.Proof.Lines18.Kern
