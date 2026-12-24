import Oracle.Natural
import Lang.Logic
import Lang.ArraysNum
import Lang.MachineFacts
import Calls.Bytes
import Model.Smooth.Cond5
import Model.PF.Smooth
/-! How arrays represent the values of the specification, and the specification under an oracle function. -/
namespace Threshold.Pf
open Threshold.Lang Threshold.Spec
open E2E (Y bytesOf Rho Mat Wv ofFin tab rhoBytes polysQ polyQ wOfA)
open Vecs (T48 cut48)
open Sig.Assemble (Rq coef toq ofInts)

/-- a holds the residues of f 0, …, f (n - 1) modulo q. -/
def Res (a : Vec) (n : Nat) (f : Nat → Int) : Prop := Is a n fun i => (f i % 8380417).toNat
/-- a holds the coefficients, or the transforms, of the polynomials p 0, …, p (k - 1). -/
def Coefs (a : Vec) (k : Nat) (p : Nat → Rq) : Prop := Is a (256 * k) fun n => (coef (p (n / 256)) (n % 256)).toNat
def Hats (a : Vec) (k : Nat) (p : Nat → Rq) : Prop := Is a (256 * k) fun n => Pm.hat (p (n / 256)) (n % 256)
/-- The transform of the matrix, and of a challenge. -/
def IsA (a : Vec) (A : Mat) : Prop := Hats a 16 fun n => A (n / 4) (n % 4)
def IsC (a : Vec) (c : Sig.NP Int) : Prop := Hats a 1 fun _ => toq c
/-- Place m < 768 of the rounded coefficients of p, -p, p. -/
def ext (p : Rq) (m : Nat) : Nat := (Sig.Pack.rd (coef (Sig.NP.mono (512 - (m : Int)) * p) 0)).toNat
/-- The tables of Pick: four rows of column 0, then four of column 1. -/
def IsE (e : Vec) (A : Mat) : Prop := Is e 6144 fun n => ext (A (n / 768 % 4) (n / 3072)) (n % 768)
/-- A challenge as bytes modulo 256. -/
def IsC8 (d : Vec) (c : Nat → Int) : Prop := Is d 256 fun k => enc 256 (c k)
/-- All coefficients are -1, 0 or 1. -/
def Tern (c : Nat → Int) : Prop := ∀ k, k < 256 → (c k).natAbs ≤ 1

section
variable {a b : Vec} {n k : Nat} {f g : Nat → Int} {p p' : Nat → Rq}
theorem Res.size (h : Res a n f) : a.size = n := h.1
theorem Coefs.size (h : Coefs a k p) : a.size = 256 * k := h.1
theorem Coefs.bnd (h : Coefs a k p) : Bnd a 8380417 :=
  Is.bnd h (by decide) fun i _ => by have := Sig.Assemble.coef_range (p (i / 256)) (i % 256); omega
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
    rw [polysQ, Sig.Assemble.coef_ofInts _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
  exact ⟨fun h => Is.congr h fun i _ => (e i).symm, fun h => Is.congr h fun i _ => e i⟩
end

/-- ExpandA and SampleInBall under O; SampleInBall reads the first 32 bytes of ct. -/
def matA (O : Oracle) (ρ : Bytes) : Mat :=
  Fips.matrix (tab 16 fun n => (Fips.coeffs (stream O .shake128 (ρ ++ [n % 4, n / 4]) 1008)).take 256)
def sib (O : Oracle) (ct : Bytes) : Sig.NP Int :=
  let s := stream O .shake256 (ct.take 32) 256
  .ofCoeffs (Sig.sibLoop (fun t => (s.getD (t / 8) 0).testBit (t % 8)) (s.drop 8) 217 fun _ => 0).1
theorem stream_64 (O : Oracle) (d : Dom) (x : Bytes) : stream O d x 64 = bytesOf (O (d, x, 0)) := by
  simp [stream, Chunk.bytes, bytesOf, List.take_of_length_le]
theorem stream_48 (O : Oracle) (d : Dom) (x : Bytes) : stream O d x 48 = bytesOf (cut48 (O (d, x, 0))) := by
  rw [← take_stream (n := 64) (by decide), stream_64]
  apply List.ext_getElem <;> simp [bytesOf, cut48]
theorem bytesOf_lt {n : Nat} (y : Fin n → Fin 256) : IsBytes (bytesOf y) := fun x hx => by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx; exact Fin.isLt _
theorem bnd_of_bytes {a : Vec} {l : Bytes} (h : a.toList = l) (hl : IsBytes l) : Bnd a 256 := by
  have := Bnd.toArray (L := 256) (by decide) hl
  rwa [← h, Array.toArray_toList] at this
/-- A slice of bytes, read as a string of fixed length. -/
theorem bytesOf_fin {a : Vec} {o n : Nat} (hb : Bnd a 256) (h : o + n ≤ a.size) :
    (slice a o n).toList = bytesOf (fin n a.toList o) := by
  rw [toList_slice_map h]
  apply List.ext_getElem <;> simp [bytesOf, fin]
  intro i hi
  have := hb (o + i)
  rw [← getD_toList] at this ⊢
  simpa using (Nat.mod_eq_of_lt (by simpa using this)).symm
end Threshold.Pf
