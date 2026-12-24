import Nunatak.Proof.Signs.Facts
import Gyre.Online.Proof.LawView
/-! # An accepted attempt is a stock pass that signs

`Split` unfolds the stock loop into its draw and the rest. Under a fixed hash an attempt whose pieces are all fixed has one
outcome. If its test passes, the facts of `Facts` make the stock pass on its nonce sign with the attempt's own signature
(`StockPass`), and the stock verifier accepts that signature (`Signs`). -/
noncomputable section
namespace Nunatak
open Classical Function Common
open LowerBounds.Exact (fixedHash law)
open Gyre.Online (law_bind law_pure pr_eq_law)

theorem split : Split := fun _ _ _ _ _ _ => rfl

/-- The outcome of `settle` under a fixed hash. -/
def settleOut (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece)
    (mu : Bytes) : Shown × Option Sig :=
  let w1 := w1Of (commit A X P)
  let c := cOf H mu w1
  let v : View := (w1, psi'Of (commit A X P) c s, psiOf X c s)
  if Passes (image A s) c v then
    ((v, some (dither (X J), P J)),
      some (signature A (image A s) (ctOf H mu w1) c (gOf X) v (ditherSum fun K => dither (X K)) (maskSum P)))
  else ((v, none), none)

theorem settle_fixed (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (mu : Bytes) : settle (fixedHash H) A s J X P mu = pure (settleOut H A s J X P mu) := rfl

theorem stockOn_fixed (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (y : Vec 5 Fq) :
    stockOn (fixedHash H) A s mu y = pure (Gyre.Online.passOut H A s mu y) := rfl

section
variable {A : Mat} {s : Pair} {X : Piece → NoncePiece} {P : Piece → AttemptPiece} {c : Fin 256 → ℤ}

/-- The signature of an accepted attempt is the stock pass's triple on its nonce. -/
theorem Facts.signature_eq (F : Facts A s X P c) (ct : Bytes) :
    signature A (image A s) ct c (gOf X) (w1Of (commit A X P), psi'Of (commit A X P) c s, psiOf X c s)
      (ditherSum fun K => dither (X K)) (maskSum P) =
    ⟨ct, nonceOf X P + scale c (modq s.1), makeHint (-scale c (modq (low (image A s))))
      (A.app (nonceOf X P) - scale c (modq s.2) + scale c (modq (low (image A s))))⟩ := by
  unfold signature
  dsimp only
  rw [F.read, Gyre.Online.rounded_key, Gyre.Online.rest_eq, Gyre.Online.makeHint_eq, F.high]

theorem Facts.weight_le (F : Facts A s X P c) : weight (makeHint (-scale c (modq (low (image A s))))
    (A.app (nonceOf X P) - scale c (modq s.2) + scale c (modq (low (image A s))))) ≤ 55 := by
  simpa only [weight, Gyre.Online.makeHint_eq, F.high, decide_eq_true_eq] using F.few
end

/-- A stock pass on the nonce of an accepted attempt gives the attempt's signature. -/
theorem passOut_of_settle {H : Bytes → Out} {A : Mat} {s : Pair} {J : Piece} {X : Piece → NoncePiece}
    {P : Piece → AttemptPiece} {mu : Bytes} {σ : Sig} (hs : Gyre.Online.Short s)
    (h : (settleOut H A s J X P mu).2 = some σ) : Gyre.Online.passOut H A s mu (nonceOf X P) = some σ := by
  unfold settleOut at h
  dsimp only at h
  split_ifs at h with ok
  obtain rfl := Option.some.inj h
  have F := facts (c := cOf H mu (w1Of (commit A X P))) (Gyre.Online.bounds _ hs _) ok
  unfold Gyre.Online.passOut
  dsimp only
  rw [F.nonce]
  exact (if_pos ⟨F.short, F.small, F.carry, F.weight_le⟩).trans (congrArg some (F.signature_eq _).symm)

/-- **An accepted attempt is a stock pass** (Lemma 2). -/
theorem stockPass : StockPass := by
  intro H A s J X P mu h1 h2
  dsimp only
  rw [pr_eq_law, law_bind, settle_fixed, law_pure, PMF.pure_bind]
  rcases e : (settleOut H A s J X P mu).2 with _ | σ
  · simp [law_pure]
  · rw [Option.elim_some, law_bind, stockOn_fixed, law_pure, PMF.pure_bind, law_pure,
      passOut_of_settle ⟨h1, h2⟩ e]
    simp

/-- **Every accepted attempt gives a signature that the stock verifier accepts.** -/
theorem signs : Signs := by
  intro H a s J X P m h1 h2
  dsimp only
  rw [pr_eq_law, show digest (fixedHash H) (PK.of a (image a.2 s)) m =
    pure (Gyre.Online.muOf H (.of a (image a.2 s)) m) from rfl, pure_bind, law_bind, settle_fixed, law_pure,
    PMF.pure_bind]
  rcases e : (settleOut H a.2 s J X P (Gyre.Online.muOf H (.of a (image a.2 s)) m)).2 with _ | σ
  · simp [law_pure]
  · rw [Option.elim_some, Gyre.Online.passOut_valid ⟨h1, h2⟩ (passOut_of_settle ⟨h1, h2⟩ e), law_pure]
    simp
end Nunatak
