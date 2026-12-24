import ExactSeeds.Robust.Proof.Plan
import ExactSeeds.Robust.Proof.Sums
import ExactSeeds.Robust.Proof.VaultHost
import ExactSeeds.Robust.Proof.VaultHides
import ExactSeeds.Robust.Proof.VaultHop
/-! The host of masks, and the last hop. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine Setup

theorem vaultLe : VaultLe := vault_le
/-- A masked place hides behind its mask. -/
theorem hides {X : Setup} {u : X.G.Sight} {a : Fin X.G.most} {z} (m : X.Mem) (S) (st : X.St) (h : X.Grown u) (q : u.Holds X.t a z)
    (w : X.Masked z) : Hides (u.seen a).tag ((X.showing ⟨m, u, S⟩ st).f a) z := vault_hides m S st h q w
theorem showing_real {X : Setup} (μ : X.G.Streams) (m : X.Mem) (u S) (st : X.St) (a : Fin X.G.most) :
    (X.showing ⟨m, u, S⟩ st).f a (μ.mask · X.G.plus) = (X.vals μ m st).truth u a := vault_showing μ m u S st a
theorem hopVault : HopVault := vault_hop
end ExactSeeds.Robust.Proof
