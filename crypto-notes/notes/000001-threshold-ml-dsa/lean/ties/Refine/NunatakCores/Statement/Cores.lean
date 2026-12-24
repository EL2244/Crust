import Refine.NunatakCores.Statement.Profile
/-! # Profiles for other signers -/
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores

/-- **Cores.** cores returns on all numbers. It gives the coarse form with N, f, the stages, b', b₂, r and the slots as the caller names
them, and with no nonce, no masks, no approvers and no seals. It tests nothing. -/
def MakesCores : Prop := ∀ n f stages (sizes : Array Usize 4#usize), profile.Profile.cores n f stages sizes ⦃ p =>
  p.form = .Coarse ∧ p.n = n ∧ p.f = f ∧ p.stages = stages ∧ [p.block_digits, p.middle, p.cell_bits, p.slots] = sizes.val ∧
    p.nonce_digits.val = 0 ∧ nats p.masks.val = [0, 0, 0, 0] ∧ p.approvers.val = 0 ∧ p.sealed = false ⦄

/-- **The sizes of a set-up,** which other signers test with no regard to the form of long streams. -/
def SizesCores : Prop := ∀ p t, profile.Profile.sized p t ⦃ r => (r = true ↔ Serves t p) ⦄

end Refine.NunatakCores
