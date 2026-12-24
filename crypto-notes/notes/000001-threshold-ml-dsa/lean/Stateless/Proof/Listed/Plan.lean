import Stateless.Proof.Listed.Run
/-! # The plan of the proof of `Listed.Unique`

Three families of games between the game and the stock game, after Theorem 1 of proofs/stateless-four.md. Each is the game with attempts
answered in another way.

* `lateGame τ`: late attempts before `τ` read a uniform vector in place of `A m_J - m'_J`, and all others are true. The first
  is the game. Each step costs one term of decision MLWE with `lateTest τ` (`LatePhase`).
* `detachGame d`: late attempts are ideal (a uniform view), and an attempt whose previous attempt on its nonce is below `d`
  draws a fresh lacking nonce piece with the nonce's rounding. With every late attempt on a uniform vector, no late attempt
  reads its nonce piece, so the first of these is the last game of the late phase (`IdealEq`). Each step costs two terms
  with `detachTest` (`DetachPhase`).
* `maskGame τ`: late attempts are ideal, attempts before `τ` are simulated with the key's own stock signer, and later ones are
  the generic core's true attempts, each on a lacking nonce piece of its own. Once every attempt after the first on a nonce
  draws its own piece, the first may too, so the first of these is the last game of the detach phase (`FreshEq`). Each
  step costs one term with `maskTest` and the statistical term of the simulation (`MaskPhase`).
* The last game of the mask phase calls the stock signer once at most for each attempt that is not late, and wins the
  strong stock game unless the forgery is an answer of the signer that no attempt showed (`EndPhase`). -/
noncomputable section
namespace Stateless.Listed
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open Nunatak (NoncePiece View cOf)
open scoped BigOperators ENNReal

section Answers
variable (H : Bytes → Out) (J : Party) (L : ℕ) (a : Rho × Mat) (s : Pair)
/-- Late attempts before `τ` read a uniform vector in place of `A m_J - m'_J`; all other attempts are true. -/
def lateAns (τ : ℕ) : Answer Empty fun _ => Unit := fun j late X _ P _ mu =>
  if j < τ ∧ late then do pure (X, ((← onSample H J a.2 s X P mu (← sample (unif (Vec 6 Fq))), none), none), false)
  else trueAttempt H J a.2 s X P mu
/-- Late attempts are ideal. An attempt whose previous attempt on its nonce is below `d` draws a fresh lacking nonce piece
with the nonce's rounding. -/
def detachAns (d : ℕ) : Answer Empty fun _ => Unit := fun _ late X prev P _ mu =>
  if late then idealLate X else do
    let X ← if prev.elim false (· < d) then (update X J ·) <$> sample (drawGiven J X (gOf X)) else pure X
    trueAttempt H J a.2 s X P mu
/-- Late attempts are ideal. Attempts before `τ` are simulated with the key's own stock signer, and later ones are the
generic core's true attempts. -/
def maskAns (τ : ℕ) : Answer Empty fun _ => Unit := fun j late X _ P msg mu =>
  if late then idealLate X
  else if j < τ then do
    pure (X, ← prep.simulated H L a.2 (image a.2 s) (J, X) (gOf X) P (Stock.sign (fixedHash H) 55 L a s msg) mu, false)
  else do pure (X, ← sample (prep.real H a.2 s (J, X) (gOf X) P mu), false)
end Answers

section Games
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N L : ℕ) (B : Forger)
/-- The game with attempts answered by `ans` under each key. -/
def gameWith (ans : Rho × Mat → Pair → Answer Empty fun _ => Unit) : Closed H expandA Prop := do
  let a ← (World.plain H expandA).matrix; let s ← sample Stock.key
  play H expandA J N B a s (ans a s)
/-- The games of the three phases. -/
def lateGame (τ : ℕ) : Closed H expandA Prop := gameWith H expandA J N B fun a s => lateAns H J a s τ
def detachGame (d : ℕ) : Closed H expandA Prop := gameWith H expandA J N B fun a s => detachAns H J a s d
def maskGame (τ : ℕ) : Closed H expandA Prop := gameWith H expandA J N B fun a s => maskAns H J L a s τ
end Games

/-! ## The phases -/

/-- The late phase: one term with `lateTest` for each attempt. -/
def LatePhase : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Forger),
  let W : World := .plain H expandA
  W.Pr (game H expandA J N B) ≤ W.Pr (lateGame H expandA J N B N) + ∑ τ ∈ range N, W.mlwe maskKey (lateTest H expandA J N B τ)
/-- With every late attempt on a uniform vector, late attempts may be ideal. -/
def IdealEq : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Forger),
  (World.plain H expandA).Pr (lateGame H expandA J N B N) = (World.plain H expandA).Pr (detachGame H expandA J N B 0)
/-- The detach phase: two terms with `detachTest` for each attempt. -/
def DetachPhase : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Forger),
  let W : World := .plain H expandA
  W.Pr (detachGame H expandA J N B 0) ≤ W.Pr (detachGame H expandA J N B N) +
    ∑ τ ∈ range N, (W.mlwe maskKey (detachTest H expandA J N B false τ) - W.mlwe maskKey (detachTest H expandA J N B true τ))
/-- On a uniform sample the two distinguishers of the detach phase have one law: the attempt that reads the sample shows
nothing that depends on its lacking nonce piece, so the next attempt on the nonce may draw a fresh one. -/
def DetachFlat : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Forger) (τ : ℕ),
  let W : World := .plain H expandA
  W.Pr (do let a ← W.matrix; detachTest H expandA J N B false τ a (← sample (unif (Vec 6 Fq)))) =
    W.Pr (do let a ← W.matrix; detachTest H expandA J N B true τ a (← sample (unif (Vec 6 Fq))))
/-- Once every later attempt on a nonce draws its own piece, the first may too. -/
def FreshEq : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N L : ℕ) (B : Forger),
  (World.plain H expandA).Pr (detachGame H expandA J N B N) = (World.plain H expandA).Pr (maskGame H expandA J N L B 0)
/-- The mask phase: one term with `maskTest` and the statistical terms for each attempt. -/
def MaskPhase : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N L : ℕ) (B : Forger), 6 ≤ L →
  let W : World := .plain H expandA
  W.Pr (maskGame H expandA J N L B 0) ≤ W.Pr (maskGame H expandA J N L B N) +
    ∑ τ ∈ range N, W.mlwe maskKey (maskTest H expandA J N B L τ) +
    N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299
/-- The end: the last game is the reduction's run in the strong stock game, but for answers of the signer that no attempt
showed. -/
def EndPhase : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N L : ℕ) (B : Forger), 6 ≤ L →
  let W : World := .plain H expandA
  W.Pr (maskGame H expandA J N L B N) ≤ W.suf65 true L (toStock H expandA J N B L) + N * L / 2 ^ 25600

theorem unique_of_phases (h1 : LatePhase) (h2 : IdealEq) (h3 : DetachPhase) (h4 : FreshEq) (h5 : MaskPhase)
    (h6 : EndPhase) : Unique := by
  intro H expandA J N L B hL
  have a1 := h1 H expandA J N B
  have a2 := h2 H expandA J N B
  have a3 := h3 H expandA J N B
  have a4 := h4 H expandA J N L B
  have a5 := h5 H expandA J N L B hL
  have a6 := h6 H expandA J N L B hL
  dsimp only at a1 a3 a5 a6
  unfold bound
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at a1 a3 a5 ⊢
  linarith
end Stateless.Listed
