import Leaky.JoinFacts
import OnProgram.Fips
/-! One attempt under a fixed oracle. -/
namespace MlDsa.Signer.Leaky.R
open Skel Classical Spec Lang PPf Pf
open Problems (Mat polysQ)
open Sig.Polys (toq matVec)
variable (O : Oracle)

noncomputable def loudO (A : Mat) (s t₀ : Nat → Int) (μ ρ : Bytes) (κ : Nat) : Pass × Signer.Events :=
  let p := passO O A s t₀ μ ρ κ
  let w := matVec A (polysQ (maskO O ρ κ))
  (p, shows p (high w) (failZ 0 p.z) (failR fun i => w i - toq (PPf.sib O p.ct) * polysQ s (4 + i)))
section
attribute [local irreducible] stream hash Fips.coeffs Sig.sibLoop Fips.matrix Fips.expandA Fips.sampleInBall rowsA ballO
  Spec.mask maskO high cent failZ failR hint hintOk toq polysQ matVec PPf.sib shows
theorem gives_loud (A : Mat) (s t₀ : Nat → Int) (μ ρ : Bytes) (κ : Nat) : Gives O (pass A s t₀ μ ρ κ) (loudO O A s t₀ μ ρ κ) := by
  unfold pass loudO passO
  refine gives_bind O (gives_mask O ρ κ) ?_
  dsimp only
  refine gives_bind O (hash_gives O ..) (gives_bind O (gives_ball O _) ?_)
  rw [sib_eq]
  exact gives_pure O _
end
theorem loud_fst (A s t₀ μ ρ) : (fun k => (loudO O A s t₀ μ ρ k).1) = passO O A s t₀ μ ρ := rfl
end MlDsa.Signer.Leaky.R
