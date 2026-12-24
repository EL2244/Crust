import Nunatak.Statement.Strong
/-! # The plan of the proof of `Unforgeable`

The proof has two phases. The first detaches each attempt in turn from the later attempts on its nonce: after it, every
attempt but a nonce's first draws its own hidden nonce piece with the nonce's rounding. A hop changes the game only on
runs in which the attempt is never opened, and on those runs it reads its masks only through `A m_J - m'_J`; with a
uniform vector there, its view is independent of the nonce's hidden piece (`Hides`), so two MLWE terms pay for it. The
second phase is Gyre's hybrid on the detached game: each attempt in turn is simulated by one call of the stock signer
(`Gyre.Online.oneCall` with `OneLaw`), and one MLWE term with `UniformView` pays for its masks. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common Common.Regularity
open scoped BigOperators ENNReal

/-- The answer of the detached game: an attempt after a nonce's first draws a fresh hidden nonce piece with the nonce's
rounding, and is then true. -/
def detachedAnswer (W : World) (N : ℕ) (A : Mat) (s : Pair) : Answer W.Q W.R := fun _ J X prev P _ mu => do
  let X ← refresh N J X prev
  let p ← sample (unif AttemptPiece)
  pure (X, update P J p, ← settle W.hash A s J X (update P J p) mu, false)
/-- The detached game, for forgers that start at most `N` attempts (ordinary form). -/
def detachedGame (W : World) (N : ℕ) (B : Forger W) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  play W false B a s (detachedAnswer W N a.2 s)
/-- The first phase. -/
def DetachPhase : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger (.plain H expandA)),
  Starts _ B N →
  let W : World := .plain H expandA
  W.Pr (game W false B) ≤ W.Pr (detachedGame W N B) +
    ∑ τ ∈ range N, (W.mlwe maskKey (detachTest W false B τ) - W.mlwe maskKey (detachTest W true B τ))
/-- The second phase. -/
def MaskPhase : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : Forger (.plain H expandA)),
  Starts _ B N → 6 ≤ L →
  let W : World := .plain H expandA
  W.Pr (detachedGame W N B) ≤ W.euf65 true L (toStock W L B) + ∑ τ ∈ range N, W.mlwe maskKey (maskTest W L N B τ) +
    N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299

theorem unforgeable_of (hd : DetachPhase) (hm : MaskPhase) : Unforgeable := by
  intro H expandA N L B hN hL
  have h1 := hd H expandA N B hN
  have h2 := hm H expandA N L B hN hL
  dsimp only at h1 h2 ⊢
  rw [Finset.sum_add_distrib]
  linarith
end Nunatak
