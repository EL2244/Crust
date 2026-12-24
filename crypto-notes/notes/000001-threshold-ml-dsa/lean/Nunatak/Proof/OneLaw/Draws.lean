import Nunatak.Proof.Signs.Facts
import Gyre.Online.Proof.LawCount
/-! # One attempt and one stock pass on drawn values

Under a fixed hash each program here makes no calls, so it has a distribution, and each draw gives one result:
`drawsSettleOut` for an attempt whose pieces are all drawn, `fitOut` for Fit once its dither and attempt piece are drawn, and
Gyre's `passOut` for a stock pass on a nonce. The forward direction of the count: an accepted attempt is a stock pass on
its nonce that signs, and Fit, given the hidden piece's own dither and attempt piece, rebuilds what it shows. -/
noncomputable section
namespace Nunatak
open Classical Function Common
open Finset hiding image
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (law_pure law_bind law_sample challengeOf_fixed passOut)
open scoped BigOperators ENNReal

/-- The result of `settle` on drawn values under a fixed hash. -/
def drawsSettleOut (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece)
    (mu : Bytes) : Shown × Option Sig :=
  let x' := x's A X (fun K => maskImage A (P K)) (fun K => dither'Of (P K))
  let w1 := w1Of x'
  let c := cOf H mu w1
  let v : View := (w1, psi'Of x' c s, psiOf X c s)
  if Passes (image A s) c v then
    ((v, some (dither (X J), P J)),
      some (signature A (image A s) (ctOf H mu w1) c (gOf X) v (ditherSum fun K => dither (X K)) (maskSum P)))
  else ((v, none), none)
/-- The result of `fit` on drawn values under a fixed hash. -/
def fitOut (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8))
    (P : Piece → AttemptPiece) (σ : Sig) (u : Vec 5 (ZMod 8)) (p : AttemptPiece) : Option Shown :=
  let c := sampleInBall (H σ.ct)
  let P' := update P J p
  let U := ditherSum (update (fun K => dither (X K)) J u)
  let r := A.app σ.z - scale c t
  let psi : Vec 5 ℤ := fun i => 8 * (centred σ.z i + maskSum P' i + G) + U i - (g i).val
  let psi' : Vec 6 ℤ := fun k => 16 * (lowBits r k + mask'Sum P' k) + dither'Sum P' k + 8 * G - (highBits r k).val
  let v : View := (highBits r, modq psi', modq psi)
  if (∀ i, 0 ≤ psi i ∧ psi i < q) ∧ (∀ k, 0 ≤ psi' k ∧ psi' k < q) ∧ Passes t c v then some (v, some (u, p))
  else none

theorem law_settle (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (mu : Bytes) :
    law (settle (fixedHash H) A s J X P mu) = PMF.pure (drawsSettleOut H A s J X P mu) := by
  simp only [settle, outcome, law_bind, challengeOf_fixed, law_pure, PMF.pure_bind]
  rfl
theorem law_attempt (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8))
    (P : Piece → AttemptPiece) (mu : Bytes) :
    law (attempt (fixedHash H) A s J X g P mu) = (given (unif NoncePiece) fun x => gOf (update X J x) = g).bind
      fun x => (unif AttemptPiece).bind fun p => PMF.pure (drawsSettleOut H A s J (update X J x) (update P J p) mu) := by
  simp only [attempt, law_bind, law_sample, law_settle]
theorem law_fit (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8))
    (P : Piece → AttemptPiece) (σ : Sig) :
    law (fit (fixedHash H) A t J X g P σ) = (unif (Vec 5 (ZMod 8))).bind fun u => (unif AttemptPiece).bind
      fun p => PMF.pure (fitOut H A t J X g P σ u p) := by
  simp only [fit, fixedHash, law_bind, law_sample, law_pure, PMF.pure_bind]
  rfl

/-- Fit reads the nonce's pieces and the attempt pieces only away from the hidden piece. -/
theorem fitOut_update (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (J : Piece) (X : Piece → NoncePiece)
    (g : Vec 5 (ZMod 8)) (P : Piece → AttemptPiece) (σ : Sig) (u : Vec 5 (ZMod 8)) (p : AttemptPiece)
    (x : NoncePiece) (p' : AttemptPiece) :
    fitOut H A t J (update X J x) g (update P J p') σ u p = fitOut H A t J X g P σ u p := by
  have e : update (fun K => dither (update X J x K)) J u = update (fun K => dither (X K)) J u := by
    funext K; by_cases h : K = J
    · subst h; simp
    · simp [h]
  unfold fitOut
  rw [e, update_idem]

theorem cOf_gyre (H : Bytes → Out) (mu : Bytes) (w : Vec 6 (ZMod 16)) : Gyre.Online.cOf H mu w = cOf H mu w := rfl
theorem ctOf_gyre (H : Bytes → Out) (mu : Bytes) (w : Vec 6 (ZMod 16)) : Gyre.Online.ctOf H mu w = ctOf H mu w := rfl
theorem modq_val {n : ℕ} (v : Vec n Fq) : modq (fun i => ((v i).val : ℤ)) = v := by
  funext i; simp [modq]

/-- **Forward.** An accepted attempt is a stock pass on its nonce that signs, with the same signature, and Fit, given the
hidden piece's own dither and attempt piece, rebuilds what the attempt shows. -/
theorem forward {H : Bytes → Out} {A : Mat} {s : Pair} {J : Piece} {X : Piece → NoncePiece} {P : Piece → AttemptPiece}
    {mu : Bytes} {x : Shown} {σ : Sig} (hs : Gyre.Online.Short s) (h : drawsSettleOut H A s J X P mu = (x, some σ)) :
    passOut H A s mu (nonceOf X P) = some σ ∧
      fitOut H A (image A s) J X (gOf X) P σ (dither (X J)) (P J) = some x := by
  have ex : x's A X (fun K => maskImage A (P K)) (fun K => dither'Of (P K)) = commit A X P := rfl
  unfold drawsSettleOut at h
  rw [ex] at h
  dsimp only at h
  split_ifs at h with ok
  swap; · cases h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain rfl := Option.some.inj h2
  subst h1
  have F : Facts A s X P (cOf H mu (w1Of (commit A X P))) := facts (Gyre.Online.bounds _ hs _) ok
  have hr : A.app (nonceOf X P + scale (cOf H mu (w1Of (commit A X P))) (modq s.1)) - scale (cOf H mu (w1Of (commit A X P))) (image A s) =
      A.app (nonceOf X P) - scale (cOf H mu (w1Of (commit A X P))) (modq s.2) := Gyre.Online.rest_eq
  have hsig : signature A (image A s) (ctOf H mu (w1Of (commit A X P))) (cOf H mu (w1Of (commit A X P))) (gOf X)
      (w1Of (commit A X P), psi'Of (commit A X P) (cOf H mu (w1Of (commit A X P))) s, psiOf X (cOf H mu (w1Of (commit A X P))) s)
      (ditherSum fun K => dither (X K)) (maskSum P) = ⟨ctOf H mu (w1Of (commit A X P)), nonceOf X P + scale (cOf H mu (w1Of (commit A X P))) (modq s.1),
        makeHint (-scale (cOf H mu (w1Of (commit A X P))) (modq (low (image A s))))
          (A.app (nonceOf X P) - scale (cOf H mu (w1Of (commit A X P))) (modq s.2) + scale (cOf H mu (w1Of (commit A X P))) (modq (low (image A s))))⟩ := by
    unfold signature
    dsimp only
    rw [F.read, Gyre.Online.rounded_key, hr, Gyre.Online.makeHint_eq, F.high]
  rw [hsig]
  constructor
  · unfold passOut
    dsimp only
    rw [F.nonce, cOf_gyre, ctOf_gyre]
    refine (if_pos ⟨F.short, F.small, F.carry, ?_⟩).trans rfl
    simpa only [weight, Gyre.Online.makeHint_eq, F.high, decide_eq_true_eq] using F.few
  · unfold fitOut
    dsimp only
    rw [show sampleInBall (H (ctOf H mu (w1Of (commit A X P)))) = cOf H mu (w1Of (commit A X P)) from rfl, hr, F.high]
    simp only [update_eq_self, F.psi, F.psi', modq_val]
    exact if_pos ⟨fun i => ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩,
      fun k => ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩, ok⟩
end Nunatak
