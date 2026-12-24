import Nunatak.Engine.Proof.Facts.Schedule
import Nunatak.Engine.Proof.Facts.Mod
/-! # The plain facts of one batch, proved

Each claim of `Proof.Facts.Claims` holds. -/
namespace Nunatak.Engine.Facts

/-- All plain facts of one batch hold. -/
theorem all : Sizes ∧ Lanes ∧ Bridge ∧ Causal ∧ Split ∧ Mod ∧ SameTables ∧ Restrict ∧ SameCoins ∧ SameTags ∧
    DealerHolds ∧ SignerHolds ∧ Rounds ∧ Schedule :=
  ⟨sizes, lanes, bridge, causal, split, mod, sameTables, restrict, sameCoins, sameTags, dealerHolds, signerHolds, rounds,
    schedule⟩
end Nunatak.Engine.Facts
