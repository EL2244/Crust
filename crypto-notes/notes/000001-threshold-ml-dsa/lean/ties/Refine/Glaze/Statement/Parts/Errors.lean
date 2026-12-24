import Refine.Glaze.Statement.Parts.Listed
import Refine.Glaze.Statement.Parts.Latent
import Refine.Glaze.Statement.Parts.Rows
/-! # The errors of fixed point, joined, and the ranges of a checked key (sections 2 and 5 of specs/glaze.md)

Errors are in Euclidean norm. The normal values and the radius enter with the precisions that section 2 asks of them, which
no claim here shows. -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Rust glaze Classical Matrix Finset
open Fips204 (R)
open Mldsa (intProduct par)
open _root_.Glaze (Elt times value Checked)
open Rotation (Space vec)
open Nonce (Rest KeyIn Drawn real exactW centres)
namespace Errors

/-- Values with 80 bits after the point. -/
def held (x : List ℤ) : Space := (1 / 2 ^ 80 : ℝ) • vec (x[·]!)
/-- The latent rho O (z / |z|) in real numbers. -/
def ideal (r : Rot) (rho : ℝ) (z : Space) : Space := rho • Rotation.exact r.vectors r.signs (‖z‖⁻¹ • z)
/-- The latent y comes from the normal values z, each below 16 and of length at least 6, under a rotation in range. -/
def From (z : List ℤ) (r : Rot) (y : Latent) : Prop := z.length = 257 ∧ (∀ v ∈ z, |v| < 2 ^ 84) ∧ (6 * 2 ^ 80) ^ 2 ≤ sq z ∧
  ranges.rotation r ∧ ∃ x s f i, x.direction = Sample.direction z ∧ y = (Sample.latent x s r f i).1
/-- The exact radius and normal values lie within 2^-64 and 2^-78 of those drawn. -/
def Exact (z : List ℤ) (y : Latent) (rho : ℝ) (z' : Space) : Prop :=
  |rho - y.rho / 2 ^ 64| ≤ 1 / 2 ^ 64 ∧ ∀ i, |z' i - held z i| ≤ 1 / 2 ^ 78

/-- **The latent.** With radius and normal values read as drawn, g is within 33,500 units of 2^-80 (2^-64.96) of the real
latent. Against exact draws it is within 2^-63.3, and these have a radius below 24. -/
def Latents : Prop := ∀ z r y, From z r y → ‖held y.g - ideal r (y.rho / 2 ^ 64) (held z)‖ ≤ 33500 / 2 ^ 80 ∧
  ∀ rho z', Exact z y rho z' → ‖held y.g - ideal r rho z'‖ ≤ 100000 / 2 ^ 80 ∧ ‖ideal r rho z'‖ ≤ 24
/-- **eta1.** The padded score is within 2^-65 nat of the model's at the latent of exact draws. -/
def Scores : Prop := ∀ (n : ℕ) (K : Checked n) (S : ℝ) (inverse b : ℤ) (kappa u : R) z r y rho z',
  2 ^ 18 ≤ S → |inverse - 2 ^ 126 / S| ≤ 2 → 0 ≤ b → b < 2 ^ 16 → (∀ i, K.kappa i = (kappa[i] : ℤ) / S) → K.len = b / S →
  sq (intProduct kappa u).toList ≤ b ^ 2 → From z r y → Exact z y rho z' →
  |(Score.padded inverse b (intProduct kappa u) y : ℝ) / 2 ^ 80 - (K.party fun i => (u[i] : ℤ)).padded (ideal r rho z')| ≤ 1 / 2 ^ 65

/-- The model reads the rest and the variances of the key, and the deviations are at most 2^16. -/
def Reads {l k : ℕ} (M : Checked (l + k)) (t : Rest) : Prop := ∀ j, M.poly j = real t.x[j.val]! t.scale ∧
  M.dev j ^ 2 = (t.var l j).1 / (t.var l j).2 ∧ M.dev j ≤ 2 ^ 16
/-- At each root, the key's kappa^-1 times kappa is within ε of one, and Γ times the error of its phi is at most ε. -/
def Close {n : ℕ} (t : Rest) (M : Checked n) (φ : Elt) (ε : ℝ) : Prop := ∀ j,
  ‖value (real t.inverse (2 ^ 96 / t.scale)) j * value M.kappa j - 1‖ ≤ ε ∧
  M.load j * ‖value (real t.phi (2 ^ 96 / t.scale) - φ) j‖ ≤ ε
/-- **eta2.** The game asks other errors of phi (Series.Sharp), and ProgramsMeet, not this claim, is the link to its bound. Take a key that passes the model's check, on a scale of at most 2^12, with errors of at most ε in Close against any φ.
For each draw n_0 the centres are within 2^-46 + 2^26 ε of X kappa^-1 g_0 + n_0 - X φ w at the latent of exact draws: 2^-44 at ε = 3 * 2^-72. Play.CentredAll reads this at the φ of section 5 and at ε = 75,100 units of 2^-81, which each checked key meets. -/
def Centres : Prop := ∀ (l k : ℕ) t n (M : Checked (l + k)) (τ A D₀ ε : ℝ) (c φ : Elt) z r y rho z', KeyIn l k t → Drawn l k t n →
  t.scale ≤ 2 ^ 12 → Reads M t → M.InRange → M.Passes τ A D₀ → Close t M φ ε → From z r y → Exact z y rho z' →
  let noise : _root_.Glaze.Vec ((l + k) * 256) := WithLp.toLp 2 fun p => real n[p.divNat.val]! 1 p.modNat -
    (M.matrix *ᵥ (times φ *ᵥ exactW l k t n)) p
  let code : _root_.Glaze.Vec ((l + k) * 256) := WithLp.toLp 2 fun p =>
    ((((centres l k t (y.g.take 256) n)[p.divNat.val]!)[p.modNat] : ℤ) : ℝ) / 2 ^ 64
  ‖code - (M.party c).nonce (ideal r rho z') noise‖ ≤ 1 / 2 ^ 46 + 2 ^ 26 * ε

/-- **A key that passes the check lies in the ranges KeyIn.** Take a row of the crate with no number and a rest with a scale below
2^23 that the check passes. Let φ be at most kappa^-2 at each root, as the φ of section 5 is, and let the key's values lie within
2^10 of kappa^-1 and 2^17 of φ. -/
def Ranged : Prop := ∀ row d (t : Rest) κ g (φ : Elt), IsRow row → Derives row d →
  let ρ := Listed.rowOf d
  let M := Listed.model ρ t.x t.scale κ (realScale d)
  t.x.length = ρ.l + ρ.k → 1 ≤ t.scale → t.scale < 2 ^ 23 → t.v₁ = (ρ.v₁.1.toNat, ρ.v₁.2.toNat) →
  t.v₂ = (ρ.v₂.1.toNat, ρ.v₂.2.toNat) → t.v₀ = t.v₂ → Listed.check ρ t.x t.scale = .ok (κ, g) →
  (∀ j, ‖value φ j‖ ≤ 1 / M.kappaSq j) → Nonce.Shapes t M.kappa φ (2 ^ 10) (2 ^ 17) → KeyIn ρ.l ρ.k t

/-- Witness: the premises of Centres hold together at ε = 2^-71, for a zero rest, kappa = 1 and equal normal values. -/
def Met : Prop := ∃ t n, ∃ M : Checked (5 + 6), ∃ τ A D₀ φ z r y rho z', KeyIn 5 6 t ∧ Drawn 5 6 t n ∧ t.scale ≤ 2 ^ 12 ∧ Reads M t ∧
  M.InRange ∧ M.Passes τ A D₀ ∧ Close t M φ (1 / 2 ^ 71) ∧ From z r y ∧ Exact z y rho z'

def Claim : Prop := Latents ∧ Scores ∧ Centres ∧ Ranged

end Errors
end Refine.Glaze
