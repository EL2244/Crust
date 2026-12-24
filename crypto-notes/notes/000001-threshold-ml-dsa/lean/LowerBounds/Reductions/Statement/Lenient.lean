import Common.Ladder.Statement.Stock
import LowerBounds.Reductions.Statement.Stock
/-! # The strong game with no limit on hints

The bound on shown triples with too many hints ends in a strong game whose verifier has no limit on hints, while the signer
keeps the limit of 55. In the random oracle model this game rests on the same three problems as the stock game, with the
same loss, and with the same reductions but for the limit that the first one checks. Signatures are decoded triples here,
since the standard's bytes hold no more than 55 hints. The bound on hints is stated for each fixed hash function. The step
from there to a random oracle is left out. It takes the mean over functions, a concave bound, and a reduction and watcher
that are programs with counted calls of the hash. -/
noncomputable section
namespace LowerBounds.Reductions
open Common Common.Ladder

/-- The stock signer, with a verifier that allows `ω` hints. All of `t` shows. -/
def looseHints (W : World) (L ω : ℕ) : SigScheme W.Q W.R :=
  { W.mldsa true Stock.key L 55 with verify k := accepts W.hash ω (.of k.1 k.2) }

/-- **Strong unforgeability with any limit on hints,** from MLWE, SelfTargetMSIS and MSIS at ML-DSA-65's own instances. -/
def LenientFromLattices : Prop :=
  ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (L ω qh qs : ℕ) (B : Chosen (V := V)), B.Counts qh qs →
    let W := World.romWith ν; let F := toKeyOnly ν L B
    (looseHints W L ω).suf W.env B ≤ W.mlwe65 (toMlwe W true ω F) + W.stmsis65 (toStmsis W true F) +
      W.msis65 (toMsisStrong ν Stock.key L B) + stockLoss L qh qs

/-- For fixed hash functions, the game in which the bound on hints ends is the strong game of this scheme. -/
def LenientIsSuf : Prop :=
  ∀ H expandA L ω (B : Key → WithSigner Sig (Bytes × Sig)),
    ((stock H expandA L).strong (mldsa H expandA L ω).valid B).toReal =
      (looseHints (World.plain H expandA) L ω).suf Env.closed fun k =>
        (B k).via fun m => call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (Sum.inr m)

end LowerBounds.Reductions
