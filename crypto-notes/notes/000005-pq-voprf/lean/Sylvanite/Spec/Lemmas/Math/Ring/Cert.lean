import Sylvanite.Spec.Lemmas.Math.Ring.Basic
import Sylvanite.Spec.Lemmas.Math.Primes.Ring
import Sylvanite.Spec.Lemmas.Eqns.Math.Primes.Ring
/-!
Horner evaluation `horner` of integer lists; `ringMul` becomes multiplication when y^d = -1 and the second list has
length d, and a passing `ringCheck` gives y^d = -1 mod p.
-/
open PrimeCert
namespace Sylvanite.Neg
variable {d : ℕ}

/-- `a(y)` by Horner's rule. -/
def horner {A : Type} [CommRing A] (y : A) : List ℤ → A
  | [] => 0
  | c :: a => c + y * horner y a

section
variable {A : Type} [CommRing A] (y : A)

theorem horner_eq_sum (a : List ℤ) {n : ℕ} (h : a.length ≤ n) :
    horner y a = ∑ i : Fin n, (a.getD i 0 : A) * y ^ (i : ℕ) := by
  induction n generalizing a with
  | zero => simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 h), horner]
  | succ n ih =>
    cases a with
    | nil => simp [horner]
    | cons c a =>
      rw [horner, ih a (by simpa using h), Fin.sum_univ_succ, Finset.mul_sum]
      simp [pow_succ', mul_left_comm]

theorem horner_append (a : List ℤ) (c : ℤ) :
    horner y (a ++ [c]) = horner y a + c * y ^ a.length := by
  induction a with
  | nil => simp [horner]
  | cons b a ih => simp only [List.cons_append, horner, ih, List.length_cons]; ring

theorem horner_mulY (hy : y ^ d = -1) {b : List ℤ} (hb : b.length = d) (hd : d ≠ 0) :
    horner y (mulY b) = y * horner y b := by
  obtain ⟨a, c, rfl⟩ : ∃ a c, b = a ++ [c] :=
    ⟨_, _, (List.dropLast_append_getLast (by rintro rfl; exact hd hb.symm)).symm⟩
  have : y * y ^ a.length = -1 := by rw [← pow_succ', ← hy, ← hb]; simp
  simp only [mulY, List.getLastD_concat, List.dropLast_concat, horner, horner_append, mul_add]
  rw [mul_left_comm, this]; push_cast; ring

theorem horner_zipWith (c : ℤ) : ∀ {a b : List ℤ}, a.length = b.length →
    horner y (List.zipWith (fun x y => c * x + y) a b) = c * horner y a + horner y b
  | [], [], _ => by simp [horner]
  | u :: a, v :: b, h => by
    simp only [List.zipWith_cons_cons, horner, horner_zipWith c (Nat.succ.inj h)]
    push_cast; ring

theorem horner_zero (n : ℕ) : horner y (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, horner, ih]

theorem length_ringMul (a : List ℤ) {b : List ℤ} (hb : b ≠ []) :
    (ringMul a b).length = b.length := by
  have := List.length_pos_iff.2 hb
  induction a with
  | nil => simp [ringMul]
  | cons c a ih => simp [ringMul, mulY, ih]; omega

theorem horner_ringMul (hy : y ^ d = -1) (hd : d ≠ 0) (a : List ℤ) {b : List ℤ}
    (hb : b.length = d) : horner y (ringMul a b) = horner y a * horner y b := by
  have hne : b ≠ [] := by rintro rfl; exact hd hb.symm
  induction a with
  | nil => simp [ringMul, horner_zero, horner]
  | cons c a ih =>
    have hl := length_ringMul a hne
    rw [ringMul, horner_zipWith y c (by simp [mulY, hl]; omega),
      horner_mulY y hy (hl.trans hb) hd, ih, horner]
    ring

theorem horner_dvd {p : ℤ} {a : List ℤ} (h : ∀ c ∈ a, p ∣ c) : (p : A) ∣ horner y a := by
  induction a with
  | nil => exact dvd_zero _
  | cons c a ih =>
    exact dvd_add (map_dvd (Int.castRingHom A) (h c (by simp)))
      ((ih fun c hc => h c (by simp [hc])).mul_left _)
end

theorem evalMod_cast (y : ℤ) (p : ℕ) (a : List ℤ) :
    (evalMod y p a : ZMod p) = horner (y : ZMod p) a := by
  induction a with
  | nil => simp [evalMod, horner]
  | cons c a ih => simp [evalMod, horner, ih]

variable [NeZero d] {p : ℕ} {y : ℤ} {t t' : List ℤ} (h : ringCheck d p y t t' = true)
include h

omit [NeZero d] in
theorem cert_root : (y : ZMod p) ^ d = -1 := by
  simp only [ringCheck, Bool.and_eq_true, beq_iff_eq] at h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (Int.dvd_of_emod_eq_zero h.1.2)
  push_cast at this
  exact eq_neg_of_add_eq_zero_left this

end Sylvanite.Neg
