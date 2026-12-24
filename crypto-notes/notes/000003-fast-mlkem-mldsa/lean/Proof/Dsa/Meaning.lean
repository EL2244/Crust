import Proof.Twin.DsaBounds
import Proof.Routine.Means
import Proof.Lanes.Claim
import Proof.Math.DsaSign
/-!
# The contracts of the ML-DSA routines

The routines of `c/machine_dsa.h`, in terms of FIPS 204. A target chooses the layouts of NTTs, low parts, windows and tails.
-/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa
open Spec.Keccak (little)

/-- Field i of w bits. -/
def field (w : Nat) (signed : Bool) (b : Bytes) (i : Nat) : Int := Lanes.bits (little b) (w * i) w signed

/-- Signed bytes and signed words of 32 bits as polynomials. -/
def small (b : Bytes) : Poly := poly (field 8 true b)
def large (b : Bytes) : Poly := poly (field 32 true b)

structure Target where
  a64 : Bool
  /-- The bytes represent the NTT of f, as the right factor of a product with the matrix. -/
  Hat : Bytes → Poly → Prop
  /-- The low part of w, before and after c·s₂ is subtracted. -/
  Low : Params → Bytes → Poly → Prop
  Low' : Params → Bytes → Poly → Prop
  /-- Byte t of the window of s; how many bytes are written, and how many a term reads. -/
  window : (η : Nat) → Poly → Nat → Byte
  windowSize : Nat
  termSize : Nat
  /-- Byte t of the tail of t₀, whose terms have 512 bytes. -/
  tail : Poly → Nat → Byte
  /-- t₁ and c for verification. -/
  T1 : Bytes → Poly → Prop
  C : Bytes → Poly → Prop

/-- The strings are the n bytes of f from step · o on, for τ offsets o from 1 to 512. -/
def Aimed (τ step n : Nat) (f : Nat → Byte) (os : List Nat) (l : List Bytes) : Prop :=
  os.length = τ ∧ (∀ o ∈ os, 1 ≤ o ∧ o ≤ 512) ∧ l = os.map fun o => bytesAt f (step * o) n

/-- A row of Â ∘ NTT(v), as Algorithm 48 sums it. -/
def rowSum (a v : List Poly) : Poly := (a.zip (v.map ntt)).foldl (fun w (a, b) => addNTT w (multiplyNTT a b)) 0

/-- The first l strings are entries of the matrix, the next l the NTTs of v. -/
def Row (T : Target) (l : Nat) (i : List Bytes) (v : List Poly) : Prop :=
  (∀ b ∈ i.take l, ∀ k < 256, 0 ≤ (large b).at k ∧ (large b).at k < q) ∧ List.Forall₂ T.Hat ((i.drop l).take l) v
def matrix (l : Nat) (i : List Bytes) : List Poly := (i.take l).map large

def polys (l : Nat) : Param := .buffer (1024 * l) 64 ((List.range l).map fun j => (1024 * j, 1024 * j + 1024)) [] [] false
def hat : Param := .output 1024 64
def scratch : Param := .scratch 4096
/-- Bytes in the work area, of which 64 more may be read. -/
def loose (n : Nat) : Param := .buffer (n + 64) 1 [(0, n), (n, n + 64)] [] [] false
/-- n pointers; at each, len bytes from offset `further` on are read. -/
def aimed (size n further len : Nat) : Param := .pointers size 64 [] false 0 n (further, further + len)
def offsets : Param := .input 128
def offsetsOf (τ : Nat) (b : Bytes) : List Nat := (List.range τ).map fun j => (field 16 false b j).toNat

def w1Max (P : Params) : Nat := (q - 1) / (2 * P.γ2) - 1
def w1Bytes (P : Params) : Nat := 32 * bitlen (w1Max P)

variable (T : Target) (s : Nat)   -- s: bytes of stack

def sig (l : List Param) (status := false) : Sig := { a64 := T.a64, params := l, status, stack := s }

def packEta (η : Nat) : Meaning where
  sig := sig T s [.output (sBytes η), loose 256]
  pre i := Below (η + 1) (small i[0]!)
  post i o := o[0]! = bitPack (small i[0]!) η η

def nttSmall : Meaning where
  sig := sig T s [hat, loose 256, scratch]
  pre i := Below 5 (small i[0]!)
  post i o := T.Hat o[0]! (small i[0]!)

def keyRow (P : Params) : Meaning where
  sig := sig T s [.output 320, .output 416, polys P.l, polys P.l, loose 256, scratch]
  pre i := (∃ v, Row T P.l i v) ∧ Below 5 (small i[2 * P.l]!)
  post i o := ∀ v, Row T P.l i v →
    let t := Poly.map2 (· + ·) (nttInv (rowSum (matrix P.l i) v)) (small i[2 * P.l]!)
    o[0]! = simpleBitPack (t.map (power2Round · |>.1)) t1Max ∧
      o[1]! = bitPack (t.map (power2Round · |>.2)) (2 ^ (d - 1) - 1) (2 ^ (d - 1))

def windows (η : Nat) : Meaning where
  sig := sig T s [.output T.windowSize 64 (832 - T.windowSize), .input (sBytes η), scratch] true
  pre _ := True
  post i o := let f := bitUnpack i[0]! η η
    (little o[1]! = 0 ↔ Below (η + 1) f) ∧ (Below (η + 1) f → o[0]! = bytesAt (T.window η f) 0 T.windowSize)

def maskNtt (γ1 : Nat) : Meaning where
  sig := sig T s [hat, loose (zBytes γ1), scratch]
  pre _ := True
  post i o := T.Hat o[0]! (bitUnpack i[0]! (γ1 - 1) γ1)

def commitRow (P : Params) : Meaning where
  sig := sig T s [.output (w1Bytes P) 1 64, .output 1024 64, polys P.l, polys P.l, scratch]
  pre i := ∃ v, Row T P.l i v
  post i o := ∀ v, Row T P.l i v →
    let w := nttInv (rowSum (matrix P.l i) v)
    o[0]! = simpleBitPack (w.map (highBits P.γ2)) (w1Max P) ∧ T.Low P o[1]! (w.map (lowBits P.γ2))

/-- Address j is the base plus step times offset j. -/
def Aims (τ step : Nat) (i o : List Bytes) : Prop :=
  ∀ j < τ, field 64 false o[0]! j = (little i[1]! + step * field 16 false i[0]! j) % 2 ^ 64

def aim (P : Params) : Meaning where
  sig := sig T s [.output (8 * P.τ) 64 (512 - 8 * P.τ), offsets, .word false]
  pre _ := True
  post := Aims P.τ 1

def hintC (P : Params) : Meaning where
  sig := sig T s [.output (8 * P.τ) 64 (1600 - 8 * P.τ), offsets, .word false, scratch]
  pre _ := True
  post := Aims P.τ 2

/-- The strings are the terms of c·f, for f with entries up to η. -/
def Terms (P : Params) (l : List Bytes) (os : List Nat) (f : Poly) : Prop :=
  Below (P.η + 1) f ∧ Aimed P.τ 1 T.termSize (T.window P.η f) os l

def r0 (P : Params) (further : Nat) : Meaning where
  sig := sig T s [.both 1024 64, aimed 512 P.τ further T.termSize, .const further, scratch] true
  pre i := ∃ l os f, T.Low P i[0]! l ∧ Below (P.γ2 + 1) l ∧ Terms T P (i.drop 1) os f
  post i o := ∀ l os f, T.Low P i[0]! l → Below (P.γ2 + 1) l → Terms T P (i.drop 1) os f →
    let r := Poly.map2 (· - ·) l (windowSum os f)
    T.Low' P o[0]! r ∧ (little o[1]! = 0 ↔ Below (P.γ2 - P.β) r)

def z (P : Params) (further : Nat) : Meaning where
  sig := sig T s [.output (zBytes P.γ1) 1 64, loose (zBytes P.γ1), aimed 512 P.τ further T.termSize,
    .const further, scratch] true
  pre i := ∃ os f, Terms T P (i.drop 2) os f
  post i o := ∀ os f, Terms T P (i.drop 2) os f →
    let z := Poly.map2 (· + ·) (bitUnpack i[0]! (P.γ1 - 1) P.γ1) (windowSum os f)
    (little o[1]! = 0 ↔ Below (P.γ1 - P.β) z) ∧ (Below (P.γ1 - P.β) z → o[0]! = bitPack z (P.γ1 - 1) P.γ1)

def prepareT0 : Meaning where
  sig := sig T s [.output 1536 64 64, .input 416, scratch]
  pre _ := True
  post i o := o[0]! = bytesAt (T.tail (bitUnpack i[0]! (2 ^ (d - 1) - 1) (2 ^ (d - 1)))) 0 1536

def Hinting (P : Params) (i : List Bytes) (l : Poly) (os : List Nat) (t0 : Poly) : Prop :=
  T.Low' P i[0]! l ∧ Below (P.γ2 - P.β) l ∧ Below 4097 t0 ∧ Aimed P.τ 2 512 (T.tail t0) os (i.drop 2)

open Classical in
def hint (P : Params) (further : Nat) : Meaning where
  sig := sig T s [.output 32, .input 1024 64, .input (w1Bytes P), .const further, aimed 1600 P.τ further 512, scratch] true
  pre i := ∃ l os t0, Hinting T P i l os t0
  post i o := ∀ l os t0, Hinting T P i l os t0 →
    let e := windowSum os t0
    ofMask (little o[0]!) = hints P.γ2 l (simpleBitUnpack i[1]! (w1Max P)) e ∧
      little o[1]! = (places (little o[0]!)).length + if Below P.γ2 e then 0 else 1024

def zNtt (P : Params) : Meaning where
  sig := sig T s [hat, .input (zBytes P.γ1), scratch] true
  pre _ := True
  post i o := let z := bitUnpack i[0]! (P.γ1 - 1) P.γ1
    T.Hat o[0]! z ∧ (little o[1]! = 0 ↔ Below (P.γ1 - P.β) z)

def prepareT1 : Meaning where
  sig := sig T s [.output 1024 64 576, .input 320, scratch]
  pre _ := True
  post i o := T.T1 o[0]! (simpleBitUnpack i[0]! t1Max)

def verifyC : Meaning where
  sig := sig T s [.buffer 1600 64 [] [(0, 1024), (1024, 1032)] [(1032, 1600)] false, .word false, .word false, scratch, .input 256 64]
  pre i := Below 2 (small i[2]!)
  post i o := T.C o[0]! (small i[2]!) ∧ o[1]! = i[1]!

def Verifying (P : Params) (i : List Bytes) (v : List Poly) (c t1 : Poly) : Prop :=
  Row T P.l (i.drop 1) v ∧ T.C i[2 * P.l + 1]! c ∧ T.T1 i[2 * P.l + 2]! t1

def verifyRow (P : Params) (further : Nat) : Meaning where
  sig := sig T s [.buffer (w1Bytes P + 64) 1 [(0, 32)] [(0, w1Bytes P)] [(w1Bytes P, w1Bytes P + 64)] false, polys P.l, polys P.l,
    .const further, .pointers 1600 64 [(0, 1024)] false 1024 1 (further, further + 1024), scratch]
  pre i := ∃ v c t1, Verifying T P i v c t1
  post i o := ∀ v c t1, Verifying T P i v c t1 →
    let w := nttInv (Poly.map2 (· - ·) (rowSum (matrix P.l (i.drop 1)) v) (multiplyNTT (ntt c) (ntt (t1.map (· * 2 ^ d)))))
    o[0]! = simpleBitPack (Poly.map2 (useHint P.γ2) (ofMask (little i[0]!)) w) (w1Max P)

end PQ.Dsa
