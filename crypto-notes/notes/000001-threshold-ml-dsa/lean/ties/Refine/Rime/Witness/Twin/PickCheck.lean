import Refine.Rime.Witness.Twin.Base
/-! # The pick of an attempt, in a form that the kernel evaluates fast -/
namespace RimeTwin.Pick
open Common Fips204.Twin ShortLived.Packed
open Fips204 (integerToBytes)

/-- N with the value v in the place of digit j of w bits. -/
def put (w N j v : ℕ) : ℕ := Nat.xor N (Nat.shiftLeft (Nat.xor (dig w N j) v) (Nat.mul w j))

/-! ## The challenge -/
noncomputable def shuffle (y l : Bytes) : ℕ → ℕ → ℕ := l.rec (fun C _ => C) fun b _ r C i => now b.val fun j =>
  cond (Nat.blt i 256 && Nat.ble j i) (now (put 2 (put 2 C i (dig 2 C j)) j
    (cond ((y.getD ((i - 207) / 8) 0).val.testBit ((i - 207) % 8)) 0 2)) fun C => now (Nat.succ i) (r C)) (r C i)
/-- The challenge of a commitment hash, at 2 bits a value, each plus 1. -/
noncomputable def ballN (ct : Bytes) : ℕ := hash ct 256 fun y => shuffle y (y.drop 8) (mk 2 (fun _ => 1) 256) 207
/-- The challenge and its conjugate mod 2^16. -/
noncomputable def straight (C : ℕ) : ℕ := poly 65536 fun x => Nat.add (dig 2 C x) 65535
noncomputable def mirrored (C : ℕ) : ℕ := poly 65536 fun x =>
  cond (Nat.beq x 0) (Nat.add (dig 2 C 0) 65535) (Nat.sub 65537 (dig 2 C (Nat.sub 256 x)))
def squareN (x : ℕ) : ℕ := now (cond (Nat.blt x 32768) x (Nat.sub 65536 x)) fun a => Nat.mul a a
noncomputable def passes (C : ℕ) : Bool := allN 256 (fun k => Nat.ble (dig 2 C k) 2) &&
  Nat.beq (sumN 256 fun k => cond (Nat.beq (dig 2 C k) 1) 0 1) 49 &&
  now (fold 65536 (straight C * mirrored C)) fun g => Nat.ble (sumN 127 fun k => squareN (dig 64 g (Nat.succ k))) 2048

/-! ## The candidates -/
def turnN (a e p : ℕ) : ℕ := now (Nat.mod p 256) fun k => now (dig 16 a (p - k + (k + 256 - e % 256) % 256)) fun x =>
  cond (Nat.blt k (e % 256) != Nat.ble 256 e) (Nat.sub 65536 x) x
def placeN (w a0 a1 κ p : ℕ) : ℕ := (dig 16 w p + turnN a1 (κ / 512) p + turnN a0 (κ % 512) p + 2048) % 65536
/-- The order of places by their distance to an edge, then by their number. -/
def rankN (V p : ℕ) : ℕ := now (Nat.mod (dig 16 V p) 4096) fun r => Nat.add (Nat.mul (cond (Nat.ble 2048 r) (Nat.sub 4096 r) r) 2048) p
noncomputable def nearN (V a b c : ℕ) : Bool := now (rankN V c) fun x => Nat.blt (rankN V a) (rankN V b) && Nat.blt (rankN V b) x &&
  allN 1536 fun p => Nat.blt x (rankN V p) || Nat.beq p a || Nat.beq p b || Nat.beq p c
/-- N with the values g at the places a, b and c that the bits of m name. -/
def moved (w N m a b c : ℕ) (g : ℕ → ℕ) : ℕ := now (cond (m.testBit 0) (put w N a (g a)) N) fun N =>
  now (cond (m.testBit 1) (put w N b (g b)) N) fun N => cond (m.testBit 2) (put w N c (g c)) N
def overN (v : ℕ) : ℕ := (v / 4096 + cond (Nat.ble 2048 (v % 4096)) 1 15) % 16
def offN (d v : ℕ) : ℕ := Nat.mod (Nat.add (Nat.mul 8 (Nat.mod v 4096)) d) 65536

/-! ## Scores -/
def lowN (x : ℕ) : ℕ := now (Nat.mod x 8192) fun r =>
  Nat.div (Nat.sub (Nat.add (Nat.mul r 524288) 549223198720) (cond (Nat.ble r 4096) 0 4294967296)) 8380417
def costN (u : ℕ) : ℕ := now (cond (Nat.ble 32768 u) (Nat.sub u 32768) (cond (Nat.beq u 0) 32767 (Nat.sub 32768 u))) fun a =>
  cond (Nat.ble a 16384) (now (Nat.div (Nat.sub (Nat.add a 3208) 16384) 4) fun g => Nat.mul g g)
    (now (Nat.div (Nat.sub 19592 a) 4) fun g => Nat.sub 1286408 (Nat.mul g g))
noncomputable def scoreOf (t : ℕ → ℕ) (O C : ℕ) : ℕ := now O fun O => now (straight C) fun c => sumN 6 fun r =>
  now (fold 65536 (c * t r)) fun f => now (Nat.mul 256 r) fun s => sumN 256 fun x =>
    costN (Nat.mod (Nat.add (dig 64 f x) (dig 16 O (Nat.add s x))) 65536)
/-- The candidate y.pick is the first of least score among those whose challenge passes the filter, and it has the values of y. -/
noncomputable def _root_.RimeTwin.picks (a0 a1 T : ℕ) (mu : Bytes) (y : Try) : Bool :=
  now (mk 16 (placeN y.opened a0 a1 y.shift) 1536) fun V => nearN V y.near0 y.near1 y.near2 &&
  now (mk 4 (fun p => Nat.div (dig 16 V p) 4096) 1536) fun W => now (mk 16 (fun p => offN 16384 (dig 16 V p)) 1536) fun O =>
  tab 6 (fun r => poly 65536 fun x => lowN (Nat.mod (dig 23 T (Nat.add (Nat.mul 256 r) x)) 8380417)) fun t =>
  tab 8 (fun m => moved 4 W m y.near0 y.near1 y.near2 fun p => overN (dig 16 V p)) fun H =>
  tab 8 (fun m => hash (mu ++ integerToBytes (H m) 768) 48 ballN) fun C =>
  tab 8 (fun m => cond (passes (C m))
    (Nat.succ (scoreOf t (moved 16 O m y.near0 y.near1 y.near2 fun p => offN 49152 (dig 16 V p)) (C m))) 0) fun S =>
  Nat.blt 0 (S y.pick) && allN 8 (fun m => Nat.beq (S m) 0 || cond (Nat.blt m y.pick) (Nat.blt (S y.pick) (S m)) (Nat.ble (S y.pick) (S m))) &&
  Nat.beq (H y.pick) y.high && Nat.beq (C y.pick) y.ball && hash (mu ++ integerToBytes y.high 768) 48 fun x => decide (x = y.ct)
end RimeTwin.Pick
