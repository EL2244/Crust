import Rime.Proof.Lemmas.Sampler.SDefs

namespace Rime.Lemmas.Sampler.S.K
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

def sumTo (f : ℕ → ℕ) (k : ℕ) : ℕ := Nat.rec 0 (fun n acc => Nat.add acc (f n)) k

def maxTo (f : ℕ → ℕ) (k : ℕ) : ℕ := Nat.rec 0 (fun n acc => Nat.add acc (Nat.sub (f n) acc)) k

def allTo (f : ℕ → Bool) (k : ℕ) : Bool := Nat.rec true (fun n acc => Bool.rec false acc (f n)) k

def pack (w : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ := sumTo (fun n => Nat.shiftLeft (f n) (Nat.mul w n)) k

def msk (e : ℕ) : ℕ := Nat.sub (Nat.pow 2 e) 1

def dig (w x n : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul w n)) (msk w)

def adiff (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)

def fct (n : ℕ) : ℕ := Nat.rec 1 (fun k acc => Nat.mul acc (Nat.succ k)) n

def cdiv (a b : ℕ) : ℕ := Nat.div (Nat.add a (Nat.pred b)) b

def pmul (w k x y : ℕ) : ℕ := Nat.land (Nat.mul x y) (msk (Nat.mul w k))

def psub (w k x y : ℕ) : ℕ := Nat.add x (Nat.sub (Nat.pow 2 (Nat.mul w k)) (Nat.land y (msk (Nat.mul w k))))

def off (w k x : ℕ) : ℕ :=
  Nat.land (Nat.add x (pack w (fun _ => Nat.pow 2 (Nat.pred w)) k)) (msk (Nat.mul w k))

def adig (w xo n : ℕ) : ℕ := adiff (dig w xo n) (Nat.pow 2 (Nat.pred w))

/-- k n, with n as a numeral. -/
def force (n : ℕ) (k : ℕ → ℕ) : ℕ := Nat.rec 0 (fun m _ => k m) (Nat.succ n)
def orTo (x : ℕ → ℕ) (k : ℕ) : ℕ := Nat.rec 0 (fun i acc => Nat.lor acc (x i)) k
/-- An exponent t of at most v such that 2 ^ t divides digit n of each of the first k numbers. -/
def twos (w v : ℕ) (x : ℕ → ℕ) (k n : ℕ) : ℕ :=
  Nat.rec 0 (fun j t => force (Nat.add t (Nat.shiftRight 1536 j)) fun c =>
    Bool.rec t c (Bool.and (Nat.ble c v) (Nat.beq (Nat.land (Nat.succ (dig w (orTo x k) n)) (msk c)) 1))) 6
/-- Digit n without its lowest t bits. -/
def digFrom (w t y n : ℕ) : ℕ := Nat.land (Nat.shiftRight y (Nat.add (Nat.mul w n) t)) (msk (Nat.sub w t))
def sqSum (w : ℕ) (x : ℕ → ℕ) (k n : ℕ) : ℕ := force (twos w w x k n) fun t =>
  Nat.shiftLeft (sumTo (fun i => Nat.pow (digFrom w t (x i) n) 2) k) (Nat.mul t 2)
def most (w : ℕ) (x : ℕ → ℕ) (k n : ℕ) : ℕ := force (twos w w x k n) fun t =>
  Nat.shiftLeft (maxTo (fun i => digFrom w t (x i) n) k) t
def gap (a b : ℕ) : ℕ := Bool.rec (Nat.sub b a) (Nat.sub a b) (Nat.ble b a)
/-- pack w (adig w (x i)) len, for i below k. -/
def absP (w : ℕ) (x : ℕ → ℕ) (k i len : ℕ) : ℕ :=
  sumTo (fun n => force (twos w (Nat.pred w) x k n) fun t =>
    Nat.shiftLeft (gap (digFrom w t (x i) n) (Nat.pow 2 (Nat.sub (Nat.pred w) t))) (Nat.add (Nat.mul w n) t)) len

def par (e u v n : ℕ) : ℕ := Nat.mod (Nat.add e (Bool.rec n 0 (Nat.ble v u))) 2

/-- A common divisor of the first k values. -/
def common (f : ℕ → ℕ) (k : ℕ) : ℕ := Nat.rec 0 (fun n acc => Nat.gcd acc (f n)) k

def sesD (N K : ℕ) (c u e : ℕ → ℕ) (v s n : ℕ) : ℕ :=
  Nat.mul (Nat.div (fct N) (fct n)) (sumTo (fun i =>
    Bool.rec 0 (Nat.mul (c i) (Nat.pow (adiff (u i) v) n)) (Nat.beq (par (e i) (u i) v n) s)) K)

def odd (x : ℕ) : Bool := Nat.beq (Nat.mod x 2) 1
def alike (a b : Bool) : Bool := Bool.rec (Bool.not b) b a
/-- The sum of f n times (g * 2 ^ w) ^ n below k, from the top down: by products for short sums, by shifts for long ones. -/
def horner (g w : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => a) (fun n r a => r (Bool.rec (Nat.add (Nat.shiftLeft (Nat.mul a g) w) (f n))
    (Nat.sub (Nat.add (Nat.mul a (Nat.succ (Nat.shiftLeft g w))) (f n)) a) (Nat.ble k 27))) k 0
/-- sesD without the n-th power of the common divisor of the distances. -/
def sesV (N K : ℕ) (c u e : ℕ → ℕ) (v : ℕ) (s : Bool) (n : ℕ) : ℕ :=
  Nat.mul (Nat.div (fct N) (fct n)) (sumTo (fun i =>
    Bool.rec 0 (Nat.mul (c i) (Nat.pow (Nat.div (adiff (u i) v) (common (fun i => adiff (u i) v) K)) n))
      (Bool.rec (alike (alike (odd n) (odd (e i))) (Bool.not s)) (alike (odd (e i)) s) (Nat.ble v (u i)))) K)

def ses (w N K : ℕ) (c u e : ℕ → ℕ) (v : ℕ) : ℕ :=
  psub w (Nat.succ N) (horner (common (fun i => adiff (u i) v) K) w (sesV N K c u e v false) (Nat.succ N))
    (horner (common (fun i => adiff (u i) v) K) w (sesV N K c u e v true) (Nat.succ N))

def sesT (N K : ℕ) (c u e : ℕ → ℕ) (v : ℕ) : ℕ :=
  Nat.add (horner (common (fun i => adiff (u i) v) K) 0 (sesV N K c u e v false) (Nat.succ N))
    (horner (common (fun i => adiff (u i) v) K) 0 (sesV N K c u e v true) (Nat.succ N))

def ml (m : List ℕ) (l : ℕ) : ℕ := m.getD l 0

def muK (m : List ℕ) (b D : ℕ) : ℕ := sumTo (fun i => Nat.mul (ml m (Nat.add b i)) (Nat.pow 2 i)) D

def nbK (m : List ℕ) (b D : ℕ) : ℕ := sumTo (fun i => ml m (Nat.add b i)) D

def cntP (m : List ℕ) (b D : ℕ) : ℕ :=
  Nat.rec 1 (fun i acc => Nat.mul acc (Nat.pow (Nat.succ (Nat.pow 2 (Nat.mul 80 (Nat.pow 2 i)))) (ml m (Nat.add b i)))) D

def lvC (m : List ℕ) (l : ℕ) : ℕ → ℕ := fun k => dig 80 (cntP m l 1) k
def lvU (l : ℕ) : ℕ → ℕ := fun k => Nat.mul (Nat.pow 2 (Nat.succ l)) k
def lvE (s : ℕ) : ℕ → ℕ := fun k => Nat.mul s k
def lvV (m : List ℕ) (l : ℕ) : ℕ := Nat.mul (Nat.pow 2 l) (ml m l)
def lvP (w N : ℕ) (m : List ℕ) (l s : ℕ) : ℕ := ses w N (Nat.succ (ml m l)) (lvC m l) (lvU l) (lvE s) (lvV m l)
def lvT (N : ℕ) (m : List ℕ) (l s : ℕ) : ℕ := sesT N (Nat.succ (ml m l)) (lvC m l) (lvU l) (lvE s) (lvV m l)

def osM (D σ : ℕ) (q : ℕ) : ℕ := Nat.add σ (Nat.mul (Nat.pow 2 D) q)
def osC (m : List ℕ) (b D σ : ℕ) : ℕ → ℕ := fun q => dig 80 (cntP m b D) (osM D σ q)
def osU (b D σ : ℕ) : ℕ → ℕ := fun q => Nat.mul (Nat.pow 2 (Nat.succ b)) (osM D σ q)
def osK (m : List ℕ) (b D : ℕ) : ℕ := Nat.succ (Nat.div (muK m b D) (Nat.pow 2 D))
def osV (m : List ℕ) (b D : ℕ) : ℕ := Nat.mul (Nat.pow 2 b) (muK m b D)
def osP (w N : ℕ) (m : List ℕ) (b D σ : ℕ) : ℕ := ses w N (osK m b D) (osC m b D σ) (osU b D σ) (fun q => q) (osV m b D)
def osT (N : ℕ) (m : List ℕ) (b D σ : ℕ) : ℕ := sesT N (osK m b D) (osC m b D σ) (osU b D σ) (fun q => q) (osV m b D)

def exD (N a n : ℕ) : ℕ := Nat.mul (Nat.div (fct N) (fct n)) (Nat.pow a n)
def exP (w N a : ℕ) : ℕ := pack w (exD N a) (Nat.succ N)
def exT (N a : ℕ) : ℕ := sumTo (exD N a) (Nat.succ N)

def evD (g : ℕ → ℕ) (s n : ℕ) : ℕ :=
  Bool.rec 0 (g (Nat.div n 2)) (Nat.beq (Nat.mod n 4) (Nat.mul 2 s))
def evP (w N : ℕ) (g : ℕ → ℕ) : ℕ :=
  psub w (Nat.succ N) (pack w (evD g 0) (Nat.succ N)) (pack w (evD g 1) (Nat.succ N))
def evT (N : ℕ) (g : ℕ → ℕ) : ℕ := Nat.add (sumTo (evD g 0) (Nat.succ N)) (sumTo (evD g 1) (Nat.succ N))

def gG (N A : ℕ) (r : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.pow A r) (Nat.pow 2 (Nat.sub N r))) (Nat.div (fct N) (fct r))

def dI (m : List ℕ) : List ℕ := (dQ m).map fun q => (q * 2432902008176640000).num.toNat
def dOK (m : List ℕ) : Bool := decide ((dI m).map (fun x => (x : ℚ)) = (dQ m).map fun q => q * 2432902008176640000)
def dG (d : List ℕ) (r : ℕ) : ℕ := d.getD r 0

def chP (w N : ℕ) (m d : List ℕ) (A j k : ℕ) : ℕ :=
  Nat.rec (pmul w (Nat.succ N) (evP w N (dG d)) (evP w N (gG N A)))
    (fun i acc => pmul w (Nat.succ N) acc (lvP w N m (Nat.sub j (Nat.succ i)) 0)) k
def chT (N : ℕ) (m d : List ℕ) (A j k : ℕ) : ℕ :=
  Nat.rec (Nat.mul (evT N (dG d)) (evT N (gG N A)))
    (fun i acc => Nat.mul acc (lvT N m (Nat.sub j (Nat.succ i)) 0)) k
def chS (N : ℕ) (m : List ℕ) (j k : ℕ) : ℕ :=
  Nat.rec (Nat.mul 2432902008176640000 (Nat.mul (Nat.pow 2 N) (fct N)))
    (fun i acc => Nat.mul acc (Nat.mul (Nat.pow 2 (ml m (Nat.sub j (Nat.succ i)))) (fct N))) k

def ksP (w N : ℕ) (m d : List ℕ) (A j l : ℕ) : ℕ :=
  pmul w (Nat.succ N) (chP w N m d A j (Nat.sub j (Nat.succ l))) (lvP w N m l 1)
def ksT (N : ℕ) (m d : List ℕ) (A j l : ℕ) : ℕ := Nat.mul (chT N m d A j (Nat.sub j (Nat.succ l))) (lvT N m l 1)

def foP (w N : ℕ) (m d : List ℕ) (A j l b D σ : ℕ) : ℕ :=
  off w (Nat.succ N) (pmul w (Nat.succ N) (ksP w N m d A j l) (osP w N m b D σ))
def zP (w N : ℕ) (m d : List ℕ) (A j l b D σ : ℕ) : ℕ :=
  pmul w (Nat.succ N) (exP w N (muK m 0 b)) (absP w (foP w N m d A j l b D) (Nat.pow 2 D) σ (Nat.succ N))
def zOK (w N : ℕ) (m d : List ℕ) (A j l b D σ : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.mul 4 (exT N (muK m 0 b))) (Nat.mul (ksT N m d A j l) (osT N m b D σ))) (Nat.pow 2 w)
def zS (N : ℕ) (m : List ℕ) (j l b D : ℕ) : ℕ :=
  Nat.mul (Nat.mul (chS N m j (Nat.sub j l)) (Nat.pow 2 (nbK m b D))) (Nat.mul (fct N) (fct N))

def l2K (w N : ℕ) (m d : List ℕ) (A j l b D n : ℕ) : ℕ :=
  cdiv (Nat.shiftLeft (sqSum w (zP w N m d A j l b D) (Nat.pow 2 D) n) (Nat.add 64 D))
    (Nat.pow (zS N m j l b D) 2)
def lsK (w N : ℕ) (m d : List ℕ) (A j l b D n : ℕ) : ℕ :=
  cdiv (Nat.shiftLeft (most w (zP w N m d A j l b D) (Nat.pow 2 D) n) (Nat.add 64 D))
    (zS N m j l b D)

def rhoP (w N : ℕ) (m d : List ℕ) (A j : ℕ) : ℕ :=
  off w (Nat.succ N) (psub w (Nat.succ N) (chP w N m d A j j) (chS N m j j))
def rhoOK (w N : ℕ) (m d : List ℕ) (A j : ℕ) : Bool :=
  Nat.ble (Nat.mul 4 (Nat.add (chT N m d A j j) (chS N m j j))) (Nat.pow 2 w)

def dp (l : ℕ) : ℕ := Nat.sub l (Nat.sub l 5)

def sK (w1 w2 : ℕ) (m d : List ℕ) (A j n : ℕ) : ℕ :=
  Nat.add (cdiv (Nat.shiftLeft (Nat.pow (adig w2 (rhoP w2 96 m d A j) n) 2) 64) (Nat.pow (chS 96 m j j) 2))
    (sumTo (fun l => Bool.rec (l2K w2 96 m d A j l l 0 n) (l2K w1 26 m d A j l (Nat.sub l 5) (dp l) n)
      (Nat.ble n 26)) j)
def mK (w1 w2 : ℕ) (m d : List ℕ) (A j n : ℕ) : ℕ :=
  Nat.add (cdiv (Nat.shiftLeft (adig w2 (rhoP w2 96 m d A j) n) 64) (chS 96 m j j))
    (sumTo (fun l => Bool.rec (lsK w2 96 m d A j l l 0 n) (lsK w1 26 m d A j l (Nat.sub l 5) (dp l) n)
      (Nat.ble n 26)) j)

def okK (w1 w2 : ℕ) (m d : List ℕ) (A j : ℕ) : Bool :=
  Bool.rec false (allTo (fun l => Bool.rec false
      (allTo (fun σ => zOK w1 26 m d A j l (Nat.sub l 5) (dp l) σ) (Nat.pow 2 (dp l)))
      (zOK w2 96 m d A j l l 0 0)) j) (rhoOK w2 96 m d A j)

def w1 (j : ℕ) : ℕ := 1200 + 560 * j
def w2 (j : ℕ) : ℕ := 4000 + 1900 * j

def heavy (m : List ℕ) : Bool × List ℕ × List ℕ :=
  let j := m.length
  let d := dI m
  let A := (Asum m 1).toNat
  (dOK m && m.all (fun x => Nat.ble x 14) && okK (w1 j) (w2 j) m d A j,
    (List.range 97).map (sK (w1 j) (w2 j) m d A j), (List.range 97).map (mK (w1 j) (w2 j) m d A j))

end Rime.Lemmas.Sampler.S.K
