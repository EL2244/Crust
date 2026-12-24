import Common.Prog
import Fips204.Statement.Claims
/-!
# The samplers of FIPS 204 on random bytes

SampleInBall, RejNTTPoly and RejBoundedPoly read their hash until they hold enough values, and ExpandMask reads a fixed number
of bytes. This file says what they give when the bytes are uniform, as in the random oracle model: the exact probability
that a bound is passed, and a uniform value otherwise.
-/
noncomputable section
namespace Fips204
open Finset Common
open scoped ENNReal
variable {α : Type}

/-! ## Random bytes -/

/-- The stream that gives the n bytes o, and then zeros. -/
def stream {n : ℕ} (o : Fin n → Fin 256) (i : ℕ) : Fin 256 := if h : i < n then o ⟨i, h⟩ else 0
/-- The distribution of f when the hashes answer with one string of n uniform bytes. It serves functions that hash one input. -/
def onBytes (n : ℕ) (f : Xof → α) : PMF α :=
  (fun o : Fin n → Fin 256 => f ⟨fun _ => stream o, fun _ => stream o⟩) <$> unif _
/-- The distribution of f when the hashes answer each input in D with n uniform bytes of its own. -/
def onTable (D : Finset Bytes) (n : ℕ) (f : Xof → α) : PMF α :=
  (fun T : D → Fin n → Fin 256 =>
    let g (x : Bytes) := if h : x ∈ D then stream (T ⟨x, h⟩) else fun _ => 0
    f ⟨g, g⟩) <$> unif _
/-- Given that it returns a value, the sampler is uniform on T. -/
def Fair (law : PMF (Option α)) (T : Finset α) : Prop :=
  ∀ v, (v ∈ T → law (some v) = (1 - law none) / #T) ∧ (v ∉ T → law (some v) = 0)

/-! ## One polynomial -/

variable (p : Params) (b : Bound) (n : ℕ) (rho : Bytes)
/-- The distributions of the four samplers on n uniform bytes, with polynomials read as functions. -/
def ballOn := onBytes n fun X => (sampleInBall p X b rho).map Vector.get
def nttOn := onBytes n fun X => (rejNTTPoly X b rho).map Vector.get
def boundedOn := onBytes n fun X => (rejBoundedPoly p X b rho).map Vector.get
/-- Lines 3 to 5 of Algorithm 34, for one polynomial. -/
def maskOn := onBytes n fun X => (bitUnpack (X.h rho (32 * (1 + bitlen (p.gamma1 - 1)))) (p.gamma1 - 1) p.gamma1).get
/-- The challenges: tau coefficients of size 1, and the others 0. -/
def challenges (tau : ℕ) : Finset (Fin 256 → ℤ) := (Fintype.piFinset fun _ => {-1, 0, 1}).filter fun c => #{i | c i ≠ 0} = tau
/-- The polynomials with coefficients in [lo, hi]. -/
def cube (lo hi : ℤ) : Finset (Fin 256 → ℤ) := Fintype.piFinset fun _ => Icc lo hi

/-- The number of strings of m symbols on which a sampler runs out. The alphabet has a symbols, the sampler is at turn k and
needs j more values, and r k symbols are rejected at turn k. -/
def misses (a : ℕ) (r : ℕ → ℕ) : (m k j : ℕ) → ℕ
  | _, _, 0 => 0
  | 0, _, _ + 1 => 1
  | m + 1, k, j + 1 => (a - r k) * misses a r m (k + 1) j + r k * misses a r m k (j + 1)
/-- The probability of running out. -/
def missRate (a : ℕ) (r : ℕ → ℕ) (m k j : ℕ) : ℝ≥0∞ := misses a r m k j / a ^ m

/-- SampleInBall rejects 255 - i bytes at turn i, after 8 bytes of signs. It is uniform on the challenges, which number
C(256, tau) 2^tau. -/
def BallExact : Prop := ∀ p, Stock p → ∀ b n rho, 8 ≤ b.ball → b.ball ≤ n →
  ballOn p b n rho none = missRate 256 (255 - ·) (b.ball - 8) (256 - p.tau) p.tau ∧ Fair (ballOn p b n rho) (challenges p.tau) ∧
  #(challenges p.tau) = Nat.choose 256 p.tau * 2 ^ p.tau
/-- RejNTTPoly keeps 2q of the 2^24 triples of bytes, and is uniform on all polynomials. -/
def NttExact : Prop := ∀ (b : Bound) n rho, 3 * b.ntt ≤ n →
  nttOn b n rho none = missRate (2 ^ 24) (fun _ => 2 ^ 24 - 2 * q) b.ntt 0 256 ∧ Fair (nttOn b n rho) univ
/-- RejBoundedPoly rejects 1 (eta = 2) or 7 (eta = 4) of the 16 half bytes, and is uniform on [-eta, eta]. -/
def BoundedExact : Prop := ∀ p, Stock p → ∀ b n rho, b.bounded ≤ n →
  boundedOn p b n rho none = missRate 16 (fun _ => if p.eta = 2 then 1 else 7) (2 * b.bounded) 0 256 ∧
  Fair (boundedOn p b n rho) (cube (-p.eta) p.eta)
/-- A polynomial of ExpandMask is exactly uniform on (-gamma1, gamma1]. -/
def MaskExact : Prop := ∀ p, Stock p → ∀ n rho, 640 ≤ n → Fair (some <$> maskOn p n rho) (cube (1 - p.gamma1) p.gamma1)

/-- At the least bounds of Appendix C, and at all larger ones, SampleInBall, RejNTTPoly and RejBoundedPoly each run out with
probability under 2^-256. The claim gives the exponents for SampleInBall at 221 and at 256 bytes for the three sets. The
fourth loop of Table 3, the signer's, has no claim here: the standard takes its rate from the Dilithium specification, which marks it as heuristic (version 3.1, section 3.4). -/
def Rare : Prop :=
  (∀ m ≥ 221, missRate 256 (255 - ·) (m - 8) (256 - 39) 39 ≤ 1 / 2 ^ 435 ∧
    missRate 256 (255 - ·) (m - 8) (256 - 49) 49 ≤ 1 / 2 ^ 340 ∧ missRate 256 (255 - ·) (m - 8) (256 - 60) 60 ≤ 1 / 2 ^ 258) ∧
  (∀ m ≥ 256, missRate 256 (255 - ·) (m - 8) (256 - 39) 39 ≤ 1 / 2 ^ 531 ∧
    missRate 256 (255 - ·) (m - 8) (256 - 49) 49 ≤ 1 / 2 ^ 425 ∧ missRate 256 (255 - ·) (m - 8) (256 - 60) 60 ≤ 1 / 2 ^ 331) ∧
  (∀ m ≥ 298, missRate (2 ^ 24) (fun _ => 2 ^ 24 - 2 * q) m 0 256 ≤ 1 / 2 ^ 256) ∧
  ∀ m ≥ 481, missRate 16 (fun _ => 7) (2 * m) 0 256 ≤ 1 / 2 ^ 256 ∧ missRate 16 (fun _ => 1) (2 * m) 0 256 ≤ 1 / 2 ^ 2000

/-! ## Vectors and matrices -/

/-- The coefficients of a vector of polynomials. -/
def coeffs {k : ℕ} (v : Vector (Vector α 256) k) : Fin k → Fin 256 → α := fun i => v[i].get
/-- With independent answers at the inputs that they hash, ExpandA is uniform on matrices, ExpandS on short pairs and
ExpandMask on its cube. ExpandA and ExpandS run out with at most the number of polynomials times the rate of one. -/
def Expands : Prop := ∀ p, Stock p → ∀ (b : Bound) (D : Finset Bytes) n rho,
  (3 * b.ntt ≤ n → (∀ r < p.k, ∀ s < p.l, rho ++ integerToBytes s 1 ++ integerToBytes r 1 ∈ D) →
    let law := onTable D n fun X => (expandA p X b rho).map fun A (i : Fin p.k) => coeffs A[i]
    Fair law univ ∧ law none ≤ p.k * p.l * nttOn b n [] none) ∧
  (b.bounded ≤ n → (∀ r < p.l + p.k, rho ++ integerToBytes r 2 ∈ D) →
    let law := onTable D n fun X => (expandS p X b rho).map fun s => (coeffs s.1, coeffs s.2)
    Fair law ((Fintype.piFinset fun _ => cube (-p.eta) p.eta) ×ˢ Fintype.piFinset fun _ => cube (-p.eta) p.eta) ∧
      law none ≤ (p.l + p.k) * boundedOn p b n [] none) ∧
  ∀ kappa, 640 ≤ n → (∀ r < p.l, rho ++ integerToBytes (kappa + r) 2 ∈ D) →
    Fair (onTable D n fun X => some (coeffs (expandMask p X rho kappa))) (Fintype.piFinset fun _ => cube (1 - p.gamma1) p.gamma1)

end Fips204
