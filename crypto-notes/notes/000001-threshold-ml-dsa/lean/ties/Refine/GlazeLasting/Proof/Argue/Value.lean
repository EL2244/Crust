import Refine.GlazeLasting.Statement.Argument
import Refine.GlazeJoined.Proof.Whole.Check
/-! # The value of a law on rows of W places -/
noncomputable section
namespace Refine.GlazeLasting.Argue
open Finset Classical
open Common (Bytes)
open Glaze (F Hash)
open Glaze.Argument (eval)
open GlazeJoined (Law mixed)

/-- The value of a law on the values V at the places. -/
def valueOn (W rows : ℕ) (pairs : List (ℕ × ℕ)) (V : ℕ → F) : Law →ₗ[F] F where
  toFun g := ∑ p ∈ range (W * rows), g.1 p * V p +
    (pairs.map fun r => ∑ c ∈ range W, g.2.1 (W * r.1 + c, W * r.2 + c) * (V (W * r.1 + c) * V (W * r.2 + c))).sum + g.2.2
  map_add' g h := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib, List.sum_map_add]; ring
  map_smul' a g := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum, ← List.sum_map_mul_left, mul_assoc]
variable {W L : ℕ}
/-- The secrets have their lengths, the masks add up to zero over 1 to W, and the rows take the values w there. -/
structure Good (S : Sizes W L) (x : Sealed) (w : ℕ → F) : Prop where
  (sized : x.Sized S) (masks : ∀ k < S.mixes, ∑ h ∈ range W, eval (x.masks.getD k []) ((h + 1 : ℕ) : F) = 0)
  (rows : ∀ r < S.rows, ∀ c < W, eval (x.rows.getD (1 + r) []) ((c + 1 : ℕ) : F) = w (W * r + c))
/-- The block on the cap of its own leaves, under the coefficients γ. -/
def Own (H : Hash) (S : Sizes W L) (ctx : Bytes) (c : Held) (γ : List (List F)) : Prop := c = under H S c.sealed (capOf H S ctx c.sealed) γ

end Refine.GlazeLasting.Argue
