import Model.Sign.Tilt
import Model.Sign.Slots
import Model.Sign.Trit
import Model.Sign.Block
import Model.Sign.CircBridge
namespace Sig
open Lean.Grind NP Circ
open Had (Hmix)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

structure BatchRun where
  K : Nat
  src : Nat → FP
  sq : Nat → FP
  root : Nat → FP
  sh : Nat → NP FP
  junk : Nat → Nat → Nat → FP

namespace BatchRun
variable (B : BatchRun)

def sn (n : Nat) : FP := B.src n / B.root n
def bitP (n : Nat) : FP := (1 + B.sn n) / 2
def ipP (w : List Int) (b j : Nat) : FP := sumTo 14 (fun r => ((w.getD r 0 : Int) : FP) * B.sn (srcNonce b r j))
def nbP (b j : Nat) : FP := sumTo 7 (fun e => B.bitP (srcNonce b (14 + e) j))
def enP (b j : Nat) : FP := 1 / 2 * B.ipP wt b j + 1 / 2 * B.ipP wt' b j * B.nbP b j
def xP (b j : Nat) : FP := B.sn (srcNonce b 21 j) * sumTo 11264 (fun l => ((Hmix j l : Int) : FP) * B.enP b l)
def xPoly (a i : Nat) : NP FP := ofCoeffs (fun n => B.xP (a / 4) (2816 * (a % 4) + 256 * i + n))
def u' (a : Nat) : NP FP :=
  interp ψ (fun k => sumTo 11 (fun i => (part 5 20 i * slot ψ k (B.xPoly a i)) * slot ψ (255 - k) (B.sh i)))
def β (a t : Nat) : FP := B.bitP (srcCoin B.K a t)
def goodBit (a e : Nat) : FP := attCmp (B.junk a) (B.β a) (13 + e)
structure True : Prop where
  four : B.K % 4 = 0
  sq : ∀ n, n < 62716 * B.K → B.src n * B.src n = B.sq n
  sq_ne : ∀ n, n < 62716 * B.K → B.sq n ≠ 0
  root : ∀ n, n < 62716 * B.K → IsRoot (B.sq n) (B.root n)

def snB (n : Nat) : Bool := decide (B.sn n = 1)
def snI (n : Nat) : Int := if B.snB n then 1 else -1
def bitI (n : Nat) : Int := if B.snB n then 1 else 0
def xI (b j : Nat) : Int := xBlock (fun j => B.snI (srcNonce b 21 j))
  (fun l => en (fun r => B.snI (srcNonce b r l)) (nbOf (fun e => B.bitI (srcNonce b (14 + e) l)))) j
def x (a i : Nat) : NP Int := ofCoeffs (fun n => B.xI (a / 4) (2816 * (a % 4) + 256 * i + n))
theorem snI_sign (n : Nat) : IsSign (B.snI n) := by unfold snI IsSign; split <;> simp
variable {B}

theorem True.casts (h : B.True) {n : Nat} (hn : n < 62716 * B.K) :
    B.sn n = ((B.snI n : Int) : FP) ∧ B.bitP n = ((B.bitI n : Int) : FP) ∧ B.bitP n = bit (B.snB n) := by
  have s := sign_sound (h.sq n hn) (h.root n hn).1 (h.sq_ne n hn)
  unfold bitP snI bitI snB
  rw [show B.src n / B.root n = B.sn n from rfl] at s
  rcases s with e | e <;> rw [e] <;> decide +kernel

theorem True.xP_eq (h : B.True) {b j : Nat} (hb : 4 * b < B.K) (hj : j < 11264) : B.xP b j = ((B.xI b j : Int) : FP) := by
  have h4 := h.four
  have lt : ∀ r l, r < 22 → l < 11264 → srcNonce b r l < 62716 * B.K := fun r l hr hl => by
    unfold srcNonce; omega
  have ip : ∀ w l, l < 11264 → B.ipP w b l = ((ip14 w (fun r => B.snI (srcNonce b r l)) : Int) : FP) := fun w l hl => by
    rw [ipP, ip14, intCast_sumTo]
    exact sumTo_congr (fun r hr => by rw [Ring.intCast_mul, (h.casts (lt r l (by omega) hl)).1])
  have nb : ∀ l, l < 11264 → B.nbP b l = ((nbOf (fun e => B.bitI (srcNonce b (14 + e) l)) : Int) : FP) := fun l hl => by
    rw [nbP, nbOf, intCast_sumTo]
    exact sumTo_congr (fun e he => (h.casts (lt _ l (by omega) hl)).2.1)
  rw [xP, xI, xBlock, xMixed, Ring.intCast_mul, intCast_sumTo, (h.casts (lt 21 j (by omega) hj)).1]
  congr 1
  exact sumTo_congr (fun l hl => by
    rw [Ring.intCast_mul, enP, ip _ l hl, ip _ l hl, nb l hl, en_eq_field (fun r _ => B.snI_sign _)])

theorem True.xPoly_eq (h : B.True) {a i : Nat} (ha : a < B.K) (hi : i < 11) : B.xPoly a i = toP (B.x a i) := by
  apply ext_coeff; intro n hn
  rw [toP, map_coeff, xPoly, x, coeff_ofCoeffs _ hn, coeff_ofCoeffs _ hn]
  exact h.xP_eq (by omega) (by omega)

end BatchRun

end Sig
