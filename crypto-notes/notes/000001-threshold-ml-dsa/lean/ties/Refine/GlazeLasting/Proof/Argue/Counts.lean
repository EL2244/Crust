import Refine.GlazeLasting.Statement.Argument
/-! # Counts and steps that proofs name -/
noncomputable section
namespace Refine.GlazeLasting.Argue
open Finset Classical
open Common (Bytes)
open Glaze (F Hash Flow)

variable {W L : ℕ} (H : Hash) (S : Sizes W L) (ctx : Bytes)
def Sizes.mostNodes : ℕ := ∑ d ∈ range L, (2 * min (2 ^ d) S.positions - min (2 ^ (d + 1)) S.positions)
/-- The bits of root, degree test, polynomials, counters, values and opened columns. -/
def Sizes.fixedBits : ℕ := 8 * S.hash + 64 + 44 * (S.tests * S.span + S.mixes * S.degree +
  S.points * (S.columns - S.mixes + S.layers * S.positions) + S.positions * S.layers * W)
/-- The block on the values w and the stream f from place i on, with a cap that was kept, and with the cap of its own leaves. -/
def reopen (w : List F) (f : Flow) (i : ℕ) (cap : Bytes) : Option Held := do onCap H S ctx (← sealing S w f i).1 cap
def commit (w : List F) (f : Flow) (i : ℕ) : Option Held := do
  let x := (← sealing S w f i).1
  onCap H S ctx x (capOf H S ctx x)

end Refine.GlazeLasting.Argue
