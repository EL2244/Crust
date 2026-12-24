import ExactSeeds.SlotRuns.Proof.Plan
import ExactSeeds.SlotRuns.Proof.Sums
import ExactSeeds.SlotRuns.Proof.VaultHost
import ExactSeeds.SlotRuns.Proof.VaultHides
import ExactSeeds.SlotRuns.Proof.VaultHop
/-! The host of masks, and the last hop. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Setup

theorem vaultLe : VaultLe := vault_le
/-- A masked place hides behind its mask. -/
theorem hides {X : Setup} {u : X.G.Sight} {a : Fin X.G.most} {z} (m : X.Mem) (S) (st : X.St) (h : X.Grown u) (q : u.Holds X.t a z)
    (w : X.Masked z) : Hides ((X.showing ⟨m, u, S⟩ st).f a) z := vault_hides m S st h q w
theorem showing_real {X : Setup} (μ : X.G.Streams) (m : X.Mem) (u S) (st : X.St) (a : Fin X.G.most) :
    (X.showing ⟨m, u, S⟩ st).f a (μ.mask (u.seen a).tag X.G.plus) = (X.vals μ m st).truth (u.seen a) u.one :=
  vault_showing μ m u S st a
theorem hopVault : HopVault := vault_hop
end ExactSeeds.SlotRuns.Proof
