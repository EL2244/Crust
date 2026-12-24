import Nunatak.Statement.Online
/-! # The strong game

In the strong game only an attempt that is opened and passes counts as having given its signature. The reduction adds
one hop. A forgery is *near* an attempt if it is on the attempt's message with its `c~`, and the mask that it implies for
the hidden piece, `m* = (ψ + g - U)/8 - G - m_known - z*`, is short with `A m* - b` short, where `b` stands for `A m_J - m'_J`.
The attempt's own signature is near it. For a uniform `b` and every matrix, a forgery is near with chance at most
`342^1280 · 18^1536 / q^1536 < 2^-18000`, since `b` would then be `A m - m'` for short `m, m'`. So one more MLWE term for each
attempt removes the forgeries that are near an attempt that is never opened, and after that every test is decided
without the hidden masks. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common Common.Regularity
open scoped BigOperators ENNReal

section Near
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- Whether the forgery `f` is near attempt `r`, whose hidden piece is `J` and whose `A m_J - m'_J` is `b`. -/
def near (pk : PK) (A : Mat) (J : Piece) (r : AttemptRec) (b : Vec 6 Fq) (f : Bytes × Sig) : Prog Q R Prop := do
  let (ct, _) ← challengeOf hash (← digest hash pk r.msg) r.view.1
  let U := ditherSum fun K => dither (r.X K)
  let known : Vec 5 ℤ := fun i => ∑ K ∈ univ.erase J, maskOf (r.P K) i
  let m : Vec 5 ℤ := fun i => ((r.view.2.2 i).val + (gOf r.X i).val - U i) / 8 - G - known i - centred f.2.z i
  pure (f.1 = r.msg ∧ f.2.ct = ct ∧ (∀ i, -171 ≤ m i ∧ m i ≤ 170) ∧
    ∀ k, -9 ≤ centred (A.app (modq m) - b) k ∧ centred (A.app (modq m) - b) k ≤ 8)
end Near

/-- Whether attempt `j` was opened: its nonce is spent and `j` is the nonce's last attempt. -/
def State.Opened (st : State) (j : ℕ) : Prop :=
  ∃ r ∈ st.attempts[j]?, ∃ n ∈ st.nonces[r.nonce]?, n.spent = true ∧ n.last = some j
/-- The bound on the chance that a forgery is near an attempt whose `b` is uniform. -/
def count : ℝ := 342 ^ 1280 * 18 ^ 1536 / (q : ℝ) ^ 1536

section Forgers
variable (W : World)
/-- A run of the forger under the key `s`, with its forgery and the last state. -/
def runOf (B : Forger W) (a : Rho × Mat) (s : Pair) (answer : Answer W.Q W.R) : W.Prog ((Bytes × Sig) × State) :=
  (B (a, image a.2 s)).serve (parties (fun y => call y) W.hash (PK.of a (image a.2 s)) answer) State.empty
/-- The answer of the detached game with the sample at attempt `τ`, whose opening stops the run. -/
def probeAnswer (d : ℕ) (a : Rho × Mat) (s : Pair) (b : Vec 6 Fq) (τ : ℕ) : Answer W.Q W.R := fun j J X prev P _ mu => do
  let X ← refresh d J X prev
  if j = τ then (X, P, ·) <$> probe W.hash false a.2 s b J X P mu
  else do
    let p ← sample (unif AttemptPiece)
    pure (X, update P J p, ← settle W.hash a.2 s J X (update P J p) mu, false)
/-- `detachTest` for the strong game. -/
def strongDetachTest (fresh : Bool) (B : Forger W) (τ : ℕ) : W.Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key
  play W true B a s (probeAnswer W (if fresh then τ + 1 else τ) a s b τ)
/-- The distinguisher for the hop on attempt `τ` that removes forgeries near it. It runs the detached game with its sample at
attempt `τ`, and accepts if the run has not stopped (so `τ` was never opened) and the forgery is near `τ`. -/
def nearTest (N : ℕ) (B : Forger W) (τ : ℕ) : W.Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key
  let (f, st) ← runOf W B a s (probeAnswer W N a s b τ)
  match st.attempts[τ]? with
  | some r => match st.nonces[r.nonce]? with
    | some n => do pure (st.stopped = false ∧ (← near W.hash (PK.of a (image a.2 s)) a.2 n.J r b f))
    | none => pure False
  | none => pure False
/-- `maskTest` for the strong game. The forger must also avoid, for each attempt that is never opened, the signature of a
simulated attempt below `τ` that showed a fitting answer, and forgeries near a true attempt above `τ`. -/
def strongMaskTest (L N : ℕ) (B : Forger W) (τ : ℕ) : W.Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key
  let pk := PK.of a (image a.2 s)
  let ((m, σ), st) ← runOf W B a s fun j J X prev P msg mu => do
    let X ← refresh N J X prev
    if j < τ then pure (X, P, ← simulated W.hash L a.2 (image a.2 s) J X P (Stock.sign W.hash 55 L a s msg) mu, false)
    else if j = τ then (X, P, ·) <$> probe W.hash true a.2 s b J X P mu
    else do
      let p ← sample (unif AttemptPiece)
      pure (X, update P J p, ← settle W.hash a.2 s J X (update P J p) mu, false)
  let clear ← each st.attempts.length fun j => do
    let r := st.attempts[j]
    if st.Opened j then pure True
    else if (j : ℕ) < τ then pure (¬ (r.rel.isSome ∧ r.msg = m ∧ r.sig = some σ))
    else if (j : ℕ) = τ then pure True
    else match st.nonces[r.nonce]? with
      | some n => (¬ ·) <$> near W.hash pk a.2 n.J r (maskImage a.2 (r.P n.J)) (m, σ)
      | none => pure True
  pure ((← accepts W.hash 55 pk m σ) ∧ (m, some σ) ∉ st.log ∧ st.stopped = false ∧ ∀ j, clear j)
end Forgers

/-- **Unforgeability, strong game.** As `Unforgeable`, against the strong stock game, with a fourth MLWE term for each
attempt (forgeries near an attempt that is never opened), the count for a uniform sample, and the chance that a discarded
answer of the stock signer is the forgery. -/
def StrongUnforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : Forger (.plain H expandA)),
  Starts _ B N → 6 ≤ L →
  let W : World := .plain H expandA
  W.Pr (game W true B) ≤ W.suf65 true L (toStock W L B) +
    ∑ τ ∈ range N, (W.mlwe maskKey (strongDetachTest W false B τ) - W.mlwe maskKey (strongDetachTest W true B τ) +
      W.mlwe maskKey (nearTest W N B τ) + W.mlwe maskKey (strongMaskTest W L N B τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299 + N * count + N * L / 2 ^ 25600
end Nunatak
