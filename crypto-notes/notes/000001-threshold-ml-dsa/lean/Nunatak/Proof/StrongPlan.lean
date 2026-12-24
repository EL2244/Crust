import Nunatak.Proof.Plan
/-! # The plan of the proof of `StrongUnforgeable`

The proof has three phases. The detach phase is the ordinary one with the strong win: a
distinguisher stops when its attempt is opened, and the log holds a signature only for an opened attempt, so the win is
decided without the hidden masks. The near phase removes, on the detached game, forgeries near an attempt that is never
opened, one MLWE term and the count for each attempt. The mask phase is Gyre's hybrid with the win of `strongMaskTest`. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common Common.Regularity
open scoped BigOperators ENNReal

/-- The detached game, strong form. -/
def detachedStrong (W : World) (N : ℕ) (B : Forger W) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  play W true B a s (detachedAnswer W N a.2 s)
/-- The detached game in which the forger must also avoid being near any attempt that is never opened. -/
def detachedFar (W : World) (N : ℕ) (B : Forger W) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let pk := PK.of a (image a.2 s)
  let ((m, σ), st) ← runOf W B a s (detachedAnswer W N a.2 s)
  let far ← each st.attempts.length fun j => do
    let r := st.attempts[j]
    if st.Opened j then pure True
    else match st.nonces[r.nonce]? with
      | some n => (¬ ·) <$> near W.hash pk a.2 n.J r (maskImage a.2 (r.P n.J)) (m, σ)
      | none => pure True
  pure ((← accepts W.hash 55 pk m σ) ∧ (m, some σ) ∉ st.log ∧ st.stopped = false ∧ ∀ j, far j)
/-- The first phase, strong form. -/
def StrongDetachPhase : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger (.plain H expandA)),
  Starts _ B N →
  let W : World := .plain H expandA
  W.Pr (game W true B) ≤ W.Pr (detachedStrong W N B) +
    ∑ τ ∈ range N, (W.mlwe maskKey (strongDetachTest W false B τ) - W.mlwe maskKey (strongDetachTest W true B τ))
/-- The near phase. -/
def NearPhase : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger (.plain H expandA)),
  Starts _ B N →
  let W : World := .plain H expandA
  W.Pr (detachedStrong W N B) ≤ W.Pr (detachedFar W N B) + ∑ τ ∈ range N, W.mlwe maskKey (nearTest W N B τ) + N * count
/-- The mask phase, strong form. -/
def StrongMaskPhase : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : Forger (.plain H expandA)),
  Starts _ B N → 6 ≤ L →
  let W : World := .plain H expandA
  W.Pr (detachedFar W N B) ≤ W.suf65 true L (toStock W L B) + ∑ τ ∈ range N, W.mlwe maskKey (strongMaskTest W L N B τ) +
    N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299 + N * L / 2 ^ 25600

theorem strongUnforgeable_of (hd : StrongDetachPhase) (hn : NearPhase) (hm : StrongMaskPhase) : StrongUnforgeable := by
  intro H expandA N L B hN hL
  have h1 := hd H expandA N B hN
  have h2 := hn H expandA N B hN
  have h3 := hm H expandA N L B hN hL
  dsimp only at h1 h2 h3 ⊢
  simp only [Finset.sum_add_distrib] at h1 h2 h3 ⊢
  linarith
end Nunatak
