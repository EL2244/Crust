import Model.Sign.Nega
import Model.Sign.Fp
set_option linter.unusedSectionVars false
namespace Sig
open Lean.Grind NP
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

section ring
variable {R : Type} [CommRing R]

/-- specs/moulin-signing.md, section 1: a pair such as g = (g_1, g_2) acts part by part: polynomials 0 to 4, then 5 to 10. -/
def part (g1 g2 : R) (i : Nat) : R := if i < 5 then g1 else g2
/-- Inner product of two vectors of 11 polynomials (2,816 coefficients). -/
def ipv (x y : Nat → NP R) : R := sumTo 11 (fun i => ip (x i) (y i))
/-- specs/moulin-signing.md, section 2: the key shifts x by ν = 2gcs. -/
def nu (g : Nat → R) (c : NP R) (s : Nat → NP R) (i : Nat) : NP R := C (2 * g i) * c * s i
/-- specs/moulin-signing.md, section 4.1: [u] = ∑_{i<11} g x_i s*_i. -/
def uPoly (g : Nat → R) (x s : Nat → NP R) : NP R := sumTo 11 (fun i => C (g i) * x i * (s i).conj)
def Gamma (g : Nat → R) (s : Nat → NP R) : NP R := sumTo 11 (fun i => C (g i * g i) * s i * (s i).conj)
/-- specs/moulin-signing.md, section 3.2: Γ' = ∑_{i<5} s_i s*_i + 16 ∑_{i≥5} s_i s*_i, with ρ for 16 (25 or 36 for the lopsided key). -/
def GammaP (ρ : R) (s : Nat → NP R) : NP R :=
  sumTo 5 (fun i => s i * (s i).conj) + C ρ * sumTo 6 (fun i => s (5 + i) * (s (5 + i)).conj)
/-- ∑_{j=1}^{127} a_j b_j. -/
def sum127 (a b : NP R) : R := sumTo 127 (fun j => a.coeff (j + 1) * b.coeff (j + 1))
/-- specs/moulin-signing.md, section 7.1: −12(∑_{j=0}^{255} c_j u_j + (cc*)_0 Γ_0 + 2 ∑_{j=1}^{127} (cc*)_j Γ_j). -/
def vForm (c cc u Γ : NP R) : R :=
  -12 * (sumTo 256 (fun j => c.coeff j * u.coeff j) + cc.coeff 0 * Γ.coeff 0 + 2 * sum127 cc Γ)

theorem mul_conj_selfconj (a : NP R) : (a * a.conj).conj = a * a.conj := by
  rw [conj_mul, conj_conj]; grind

theorem Gamma_selfconj (g : Nat → R) (s : Nat → NP R) : (Gamma g s).conj = Gamma g s := by
  unfold Gamma
  rw [conj_sumTo]
  exact sumTo_congr (fun b _ => by rw [conj_mul, conj_mul, conj_C, conj_conj]; grind)

theorem GammaP_eq (ρ : R) (s : Nat → NP R) :
    GammaP ρ s = sumTo 11 (fun i => C (part 1 ρ i) * (s i * (s i).conj)) := by
  have h := sumTo_split 5 6 (fun i => C (part 1 ρ i) * (s i * (s i).conj))
  rw [h, GammaP, ← sumTo_mul_left]
  congr 1
  · exact sumTo_congr (fun i hi => by rw [part, if_pos hi, ← one_eq]; grind)
  · exact sumTo_congr (fun i _ => by rw [part, if_neg (by omega)])

theorem GammaP_selfconj (ρ : R) (s : Nat → NP R) :
    (GammaP ρ s).conj = GammaP ρ s ∧ (GammaP ρ s).coeff 128 = 0 ∧
    ∀ ρ' s', (∀ j, j < 128 → (GammaP ρ s).coeff j = (GammaP ρ' s').coeff j) → GammaP ρ s = GammaP ρ' s' := by
  have h1 : ∀ (ρ : R) s, (GammaP ρ s).conj = GammaP ρ s := fun ρ s => by
    rw [GammaP_eq, conj_sumTo]
    exact sumTo_congr (fun b _ => by rw [conj_mul, conj_C, mul_conj_selfconj])
  have h2 : ∀ (ρ : R) s, (GammaP ρ s).coeff 128 = 0 := fun ρ s => by
    rw [GammaP_eq, coeff, sumTo_f]
    apply sumTo_eq_zero; intro i _
    have := mul_conj_128 (s i)
    rw [coeff] at this
    rw [C_mul_f, this]; grind
  exact ⟨h1 ρ s, h2 ρ s, fun ρ' s' h => selfconj_ext (h1 ρ s) (h1 ρ' s') (by rw [h2, h2]) h⟩

theorem Gamma_eq_GammaP {g1 g2 ρ : R} (h : g2 * g2 = ρ * (g1 * g1)) (s : Nat → NP R) :
    Gamma (part g1 g2) s = C (g1 * g1) * GammaP ρ s := by
  rw [GammaP_eq, Gamma, ← sumTo_mul_left]
  apply sumTo_congr; intro i _
  unfold part
  split
  · rw [← one_eq]; grind
  · rw [h, C_mul ρ]; grind

theorem ipv_x_nu (g : Nat → R) (c : NP R) (x s : Nat → NP R) :
    ipv x (nu g c s) = 2 * ip c (uPoly g x s) := by
  rw [ipv, uPoly, ip_sumTo, ← sumTo_mul_left]
  apply sumTo_congr; intro i _
  rw [nu, Semiring.mul_assoc, ip_C_mul, ip_mul_right, Semiring.mul_assoc (C (g i)), ip_C_mul]; grind

theorem ipv_nu_nu (g : Nat → R) (c : NP R) (s : Nat → NP R) :
    ipv (nu g c s) (nu g c s) = 4 * ((c * c.conj).coeff 0 * (Gamma g s).coeff 0
      + 2 * sum127 (c * c.conj) (Gamma g s)) := by
  have h1 : ipv (nu g c s) (nu g c s) = 4 * ip (c * c.conj) (Gamma g s) := by
    rw [ipv, Gamma, ip_sumTo, ← sumTo_mul_left]
    apply sumTo_congr; intro i _
    rw [← ip_C_mul, ip_eq, ip_eq, nu]
    congr 1
    simp only [conj_mul, conj_C, conj_conj, C_mul]
    have e4 : (C (4 : R) : NP R) = C 2 * C 2 := by rw [← C_mul]; congr 1; grind
    rw [e4]; grind
  rw [h1, ip_selfconj (mul_conj_selfconj c) (Gamma_selfconj g s), mul_conj_128, sum127]; grind

theorem vForm_eq (g : Nat → R) (c : NP R) (x s : Nat → NP R) :
    vForm c (c * c.conj) (uPoly g x s) (Gamma g s)
      = -3 * (2 * ipv x (nu g c s) + ipv (nu g c s) (nu g c s)) := by
  rw [ipv_x_nu, ipv_nu_nu, vForm, ip]; grind

theorem u_split (g : Nat → R) (x s sh : Nat → NP R) :
    uPoly g x s = uPoly g x sh + uPoly g x (fun i => s i - sh i) := by
  rw [uPoly, uPoly, uPoly, ← sumTo_add]
  exact sumTo_congr (fun i _ => by rw [conj_sub]; grind)

section hom
variable {S : Type} [CommRing S] {φ : R → S} (h : IsHom φ)
include h

theorem map_uPoly (g : Nat → R) (x s : Nat → NP R) :
    map h (uPoly g x s) = uPoly (fun i => φ (g i)) (fun i => map h (x i)) (fun i => map h (s i)) := by
  rw [uPoly, (isHom_map h).map_sumTo]
  exact sumTo_congr (fun i _ => by rw [(isHom_map h).map_mul, (isHom_map h).map_mul, map_C, map_conj])

theorem map_Gamma (g : Nat → R) (s : Nat → NP R) :
    map h (Gamma g s) = Gamma (fun i => φ (g i)) (fun i => map h (s i)) := by
  rw [Gamma, (isHom_map h).map_sumTo]
  exact sumTo_congr (fun i _ => by
    rw [(isHom_map h).map_mul, (isHom_map h).map_mul, map_C, map_conj, h.map_mul])

theorem map_sum127 (a b : NP R) : φ (sum127 a b) = sum127 (map h a) (map h b) := by
  rw [sum127, h.map_sumTo]; exact sumTo_congr (fun _ _ => h.map_mul _ _)

theorem map_ofNat (n : Nat) : φ (OfNat.ofNat n) = OfNat.ofNat n := by
  induction n with
  | zero => exact h.map_zero
  | succ n ih => rw [Semiring.ofNat_succ (α := R) n, Semiring.ofNat_succ (α := S) n, h.map_add, ih, h.map_one]

theorem map_vForm (c cc u Γ : NP R) :
    φ (vForm c cc u Γ) = vForm (map h c) (map h cc) (map h u) (map h Γ) := by
  unfold vForm
  rw [h.map_mul, h.map_add, h.map_add, h.map_mul, h.map_mul, map_sum127 h, h.map_sumTo, h.map_neg,
    map_ofNat h 12, map_ofNat h 2]
  congr 3
  exact sumTo_congr (fun _ _ => h.map_mul _ _)

end hom
end ring

/-- Reduction of an integer polynomial modulo P. -/
def toP (a : NP Int) : NP FP := map isHom_intCast a

/-- The integer 6σ²θ for nonce x, key s and challenge c. -/
def sixSigmaTheta (g : Nat → Int) (c : NP Int) (x s : Nat → NP Int) : Int :=
  -3 * (2 * ipv x (nu g c s) + ipv (nu g c s) (nu g c s))

def theta (g : Nat → Int) (c : NP Int) (x s : Nat → NP Int) : Rat :=
  -(2 * (ipv x (nu g c s) : Int) + (ipv (nu g c s) (nu g c s) : Int) : Rat) / (2 * 472433829120)

theorem six_sigma_theta (g : Nat → Int) (c : NP Int) (x s : Nat → NP Int) :
    6 * 472433829120 * theta g c x s = (sixSigmaTheta g c x s : Rat) := by
  unfold theta sixSigmaTheta
  simp only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_neg, Rat.intCast_ofNat]
  grind

end Sig
