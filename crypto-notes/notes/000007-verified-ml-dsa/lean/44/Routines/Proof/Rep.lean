import Fips.Pack
import Problems.Filter.FilterB
import Lang.Logic
import Lang.ArraysNum
import Game.Bytes
import Problems.Polys
/-! How arrays represent the values of the specification, and the specification under an oracle function. -/
namespace MlDsa.Pf
open MlDsa.Lang MlDsa.Spec
open Problems (Y bytesOf Rho Mat tab rhoBytes polysQ polyQ)
open Sig.Polys (Rq coef toq ofInts)

/-- a holds the residues of f 0, …, f (n - 1) modulo q. -/
def Res (a : Vec) (n : Nat) (f : Nat → Int) : Prop := Is a n fun i => (f i % 8380417).toNat
/-- a holds the coefficients, or the transforms, of the polynomials p 0, …, p (k - 1). -/
def Coefs (a : Vec) (k : Nat) (p : Nat → Rq) : Prop := Is a (256 * k) fun n => (coef (p (n / 256)) (n % 256)).toNat
def Hats (a : Vec) (k : Nat) (p : Nat → Rq) : Prop := Is a (256 * k) fun n => Pm.hat (p (n / 256)) (n % 256)
/-- The transform of the matrix, and of a challenge. -/
def IsA (a : Vec) (A : Mat) : Prop := Hats a 16 fun n => A (n / 4) (n % 4)
def IsC (a : Vec) (c : Sig.NP Int) : Prop := Hats a 1 fun _ => toq c
section
variable {a b : Vec} {n k : Nat} {f g : Nat → Int} {p p' : Nat → Rq}
theorem Coefs.size (h : Coefs a k p) : a.size = 256 * k := h.1
theorem Coefs.bnd (h : Coefs a k p) : Bnd a 8380417 :=
  Is.bnd h (by decide) fun i _ => by have := Sig.Polys.coef_range (p (i / 256)) (i % 256); omega
theorem Hats.size (h : Hats a k p) : a.size = 256 * k := h.1
theorem Hats.bnd (h : Hats a k p) : Bnd a 8380417 := Is.bnd h (by decide) fun _ _ => Pm.hat_lt ..
theorem Coefs.congr (h : Coefs a k p) (e : ∀ i, i < k → p i = p' i) : Coefs a k p' :=
  Is.congr h fun i hi => by rw [e _ (by omega)]
theorem Hats.congr (h : Hats a k p) (e : ∀ i, i < k → p i = p' i) : Hats a k p' :=
  Is.congr h fun i hi => by rw [e _ (by omega)]
theorem Coefs.slice {o m : Nat} (h : Coefs a k p) (hm : o + m ≤ k) : Coefs (slice a (256 * o) (256 * m)) m fun i => p (o + i) :=
  Is.congr (Is.slice h (by omega)) fun i _ => by
    rw [show (256 * o + i) / 256 = o + i / 256 by omega, show (256 * o + i) % 256 = i % 256 by omega]
theorem Hats.slice {o m : Nat} (h : Hats a k p) (hm : o + m ≤ k) : Hats (slice a (256 * o) (256 * m)) m fun i => p (o + i) :=
  Is.congr (Is.slice h (by omega)) fun i _ => by
    rw [show (256 * o + i) / 256 = o + i / 256 by omega, show (256 * o + i) % 256 = i % 256 by omega]
theorem res_iff : Res a (256 * k) f ↔ Coefs a k (polysQ f) := by
  have e : ∀ i, (coef (polysQ f (i / 256)) (i % 256)).toNat = (f i % 8380417).toNat := fun i => by
    rw [polysQ, Sig.Polys.coef_ofInts _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
  exact ⟨fun h => Is.congr h fun i _ => (e i).symm, fun h => Is.congr h fun i _ => e i⟩
end

/-- ExpandA and SampleInBall under O; SampleInBall reads the first 32 bytes of ct. -/
def matA (O : Oracle) (ρ : Bytes) : Mat :=
  Fips.matrix (tab 16 fun n => (Fips.coeffs (stream O .shake128 (ρ ++ [n % 4, n / 4]) 1008)).take 256)
def sib (O : Oracle) (ct : Bytes) : Sig.NP Int :=
  let s := stream O .shake256 (ct.take 32) 256
  .ofCoeffs (Sig.sibLoop (fun t => (s.getD (t / 8) 0).testBit (t % 8)) (s.drop 8) 217 fun _ => 0).1
end MlDsa.Pf
