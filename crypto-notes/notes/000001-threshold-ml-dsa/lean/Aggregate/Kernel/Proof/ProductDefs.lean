import Aggregate.Kernel.Proof.Base

namespace Aggregate.Iop.Fidelity.Kernel

def lit {α : Type} (n : Nat) (k : Nat → α) : α :=
  match Nat.succ n with
  | 0 => k n
  | m + 1 => k m

def m0 : Nat := 0x41041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041
def m1 : Nat := 0x82082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082
def m2 : Nat := 0x104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104
def m3 : Nat := 0x208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208
def m4 : Nat := 0x410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410
def m5 : Nat := 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820

def cl6 (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Nat) : Nat :=
  Nat.xor (Nat.xor
    (Nat.xor (Nat.land (Nat.xor (Nat.xor (Nat.xor (Nat.mul a0 b0) (Nat.mul a1 b5)) (Nat.xor (Nat.mul a2 b4) (Nat.mul a3 b3)))
      (Nat.xor (Nat.mul a4 b2) (Nat.mul a5 b1))) m0)
    (Nat.land (Nat.xor (Nat.xor (Nat.xor (Nat.mul a0 b1) (Nat.mul a1 b0)) (Nat.xor (Nat.mul a2 b5) (Nat.mul a3 b4)))
      (Nat.xor (Nat.mul a4 b3) (Nat.mul a5 b2))) m1))
    (Nat.xor (Nat.land (Nat.xor (Nat.xor (Nat.xor (Nat.mul a0 b2) (Nat.mul a1 b1)) (Nat.xor (Nat.mul a2 b0) (Nat.mul a3 b5)))
      (Nat.xor (Nat.mul a4 b4) (Nat.mul a5 b3))) m2)
    (Nat.land (Nat.xor (Nat.xor (Nat.xor (Nat.mul a0 b3) (Nat.mul a1 b2)) (Nat.xor (Nat.mul a2 b1) (Nat.mul a3 b0)))
      (Nat.xor (Nat.mul a4 b5) (Nat.mul a5 b4))) m3)))
    (Nat.xor (Nat.land (Nat.xor (Nat.xor (Nat.xor (Nat.mul a0 b4) (Nat.mul a1 b3)) (Nat.xor (Nat.mul a2 b2) (Nat.mul a3 b1)))
      (Nat.xor (Nat.mul a4 b0) (Nat.mul a5 b5))) m4)
    (Nat.land (Nat.xor (Nat.xor (Nat.xor (Nat.mul a0 b5) (Nat.mul a1 b4)) (Nat.xor (Nat.mul a2 b3) (Nat.mul a3 b2)))
      (Nat.xor (Nat.mul a4 b1) (Nat.mul a5 b0))) m5))

def cl (a b : Nat) : Nat :=
  cl6 (Nat.land a m0) (Nat.land a m1) (Nat.land a m2) (Nat.land a m3) (Nat.land a m4) (Nat.land a m5)
    (Nat.land b m0) (Nat.land b m1) (Nat.land b m2) (Nat.land b m3) (Nat.land b m4) (Nat.land b m5)

def limbAt (n s : Nat) : Nat := Nat.land (Nat.shiftRight n s) 18446744073709551615
def laneAt (n s : Nat) : Nat := Nat.land (Nat.shiftRight n s) 340282366920938463463374607431768211455

def wide (n : Nat) : Nat :=
  Nat.xor (Nat.xor (limbAt n 0) (Nat.shiftLeft (limbAt n 64) 128))
    (Nat.xor (Nat.shiftLeft (limbAt n 128) 256) (Nat.shiftLeft (limbAt n 192) 384))

def red1 (n h : Nat) : Nat :=
  Nat.xor (Nat.xor (Nat.land n 18446744073709551615) (Nat.xor h (Nat.shiftLeft h 1)))
    (Nat.xor (Nat.shiftLeft h 3) (Nat.shiftLeft h 4))
def red0 (n : Nat) : Nat := red1 n (Nat.shiftRight n 64)
def red (n : Nat) : Nat := red0 (red0 n)

def x1 (h : Nat) : Nat := Nat.xor h (Nat.shiftLeft h 1)

def low4 (z c6 c5 c4 : Nat) : Nat :=
  Nat.lor (Nat.lor (red (Nat.xor (laneAt z 0) c4))
      (Nat.shiftLeft (red (Nat.xor (Nat.xor (laneAt z 128) c5) (x1 c4))) 64))
    (Nat.lor (Nat.shiftLeft (red (Nat.xor (Nat.xor (laneAt z 256) c6) (x1 c5))) 128)
      (Nat.shiftLeft (red (Nat.xor (Nat.xor (laneAt z 384) c4) (x1 c6))) 192))
def low5 (z c6 c5 : Nat) : Nat := low4 z c6 c5 (Nat.xor (laneAt z 512) c5)
def low6 (z c6 : Nat) : Nat := low5 z c6 (Nat.xor (laneAt z 640) c6)
def low7 (z : Nat) : Nat := low6 z (laneAt z 768)

def nmulG (a b : Nat) : Nat :=
  cond (Nat.blt (Nat.lor a b) 18446744073709551616) (red (cl a b)) (low7 (cl (wide a) (wide b)))

def nmul (a b : Nat) : Nat := cond (Nat.beq a 1) b (cond (Nat.beq b 1) a (nmulG a b))

def w64 (n : Nat) : UInt64 := mk64 (n % 2 ^ 64) (Nat.mod_lt _ (Nat.two_pow_pos 64))

def ofN (n : Nat) : Q :=
  ⟨w64 n, w64 (Nat.shiftRight n 64), w64 (Nat.shiftRight n 128), w64 (Nat.shiftRight n 192)⟩

def hiN (p : Q) : Nat := Nat.lor (Nat.lor (nv p.b) (nv p.c)) (nv p.d)

def fZero (p : Q) : Bool := Nat.beq (Nat.lor (nv p.a) (hiN p)) 0
def fOne (p : Q) : Bool := Nat.beq (Nat.lor (Nat.xor (nv p.a) 1) (hiN p)) 0
def fLow (p : Q) : Bool := Nat.beq (hiN p) 0

def ofC (n : Nat) : Q :=
  cond (Nat.beq n 0) q0 (cond (Nat.beq n 1) q1 (cond (Nat.beq n 18446744073709551616) qy
    (cond (Nat.beq n 340282366920938463463374607431768211456) qy2
      (cond (Nat.beq n 6277101735386680763835789423207666416102355444464034512896) qy3 (ofN n)))))

def atY (i : Nat) (w : UInt64) : Q :=
  cond (Nat.beq i 0) ⟨w, u0, u0, u0⟩ (cond (Nat.beq i 1) ⟨u0, w, u0, u0⟩
    (cond (Nat.beq i 2) ⟨u0, u0, w, u0⟩ ⟨u0, u0, u0, w⟩))

def yIdx (p : Q) : Nat :=
  cond (Nat.beq (Nat.lor (Nat.lor (nv p.a) (nv p.c)) (Nat.lor (Nat.xor (nv p.b) 1) (nv p.d))) 0) 1
    (cond (Nat.beq (Nat.lor (Nat.lor (nv p.a) (nv p.b)) (Nat.lor (Nat.xor (nv p.c) 1) (nv p.d))) 0) 2
      (cond (Nat.beq (Nat.lor (Nat.lor (nv p.a) (nv p.b)) (Nat.lor (nv p.c) (Nat.xor (nv p.d) 1))) 0) 3 0))

def gMul (p q : Q) : Q := lit (nmulG (pack p) (pack q)) ofC

def fMul (p q : Q) : Q :=
  cond (fOne p) q (cond (fOne q) p
    (cond (fLow q) (lit (yIdx p) fun i => cond (Nat.beq i 0) (gMul p q) (atY i q.a))
      (cond (fLow p) (lit (yIdx q) fun i => cond (Nat.beq i 0) (gMul p q) (atY i p.a))
        (gMul p q))))

def fAdd (p q : Q) : Q := cond (fZero p) q (cond (fZero q) p (lit (Nat.xor (pack p) (pack q)) ofC))

def fy (i : Nat) : Q :=
  cond (Nat.beq i 0) q1 (cond (Nat.beq i 1) qy (cond (Nat.beq i 2) qy2 (cond (Nat.beq i 3) qy3 (Q.yPow i))))

def fck (n : Nat) : Q := cond (Nat.beq n 0) q0 (cond (Nat.beq n 1) q1 ⟨w64 n, u0, u0, u0⟩)

def ofW (w : UInt64) : Q := cond (Nat.beq (nv w) 0) q0 (cond (Nat.beq (nv w) 1) q1 ⟨w, u0, u0, u0⟩)

def flimb (p : Q) (l : Nat) : Q :=
  cond (Nat.beq l 0) (ofW p.a) (cond (Nat.beq l 1) (ofW p.b)
    (cond (Nat.beq l 2) (ofW p.c) (cond (Nat.beq l 3) (ofW p.d) q0)))

def fops : Ops Q := ⟨fZero, fLow, fck, fy⟩

end Aggregate.Iop.Fidelity.Kernel
