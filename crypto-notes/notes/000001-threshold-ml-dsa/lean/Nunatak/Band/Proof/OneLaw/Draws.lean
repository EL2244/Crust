import Nunatak.Band.Proof.Signs
import Nunatak.Proof.OneLaw.Draws
/-! # One attempt and one stock pass on drawn values

Under a fixed hash each program here makes no calls, so it has a distribution, and each draw gives one result:
`settleOut` for an attempt whose hidden values are all drawn, `fitOut` for Fit once its draws are made, and `passOut`
for a stock pass on a nonce. The forward direction of the count: an accepted attempt is a stock pass on its nonce that
signs, and Fit, given the hidden piece's own dither and the attempt's own hidden dither and offsets, rebuilds what it
shows. -/
noncomputable section
namespace Nunatak.Band
open Classical Function Common
open Finset hiding image
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (law_pure law_bind law_sample challengeOf_fixed passOut cOf ctOf)
open scoped BigOperators ENNReal

theorem law_settle (H : Bytes → Out) (A : Mat) (s : Pair) (n : Named) (x : NoncePiece) (u : Dither) (ζ : Offsets)
    (mu : Bytes) : law (settle (fixedHash H) A s n x u ζ mu) = PMF.pure (settleOut H A s n x u ζ mu) := by
  rw [settle_fixed, law_pure]

theorem law_attempt (H : Bytes → Out) (A : Mat) (s : Pair) (n : Named) (mu : Bytes) :
    law (attempt (fixedHash H) A s n mu) = (given (unif NoncePiece) fun x => gOf (update n.X n.J x) = n.g).bind
      fun x => (unif Dither).bind fun u => n.draw.bind fun ζ => PMF.pure (settleOut H A s n x u ζ mu) := by
  simp only [attempt, law_bind, law_sample, law_settle]

/-- The result of `fit` on drawn values under a fixed hash: Fit's dither `d` of the hidden nonce piece, the hidden dither `u`
and the offsets `ζ`. -/
def fitOut (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (n : Named) (σ : Sig) (d : Vec 5 (ZMod 8)) (u : Dither)
    (ζ : Offsets) : Option Shown :=
  let c := sampleInBall (H σ.ct)
  let u := update n.u n.J u
  let U := ditherSum (update (fun K => dither (n.X K)) n.J d)
  let r := A.app σ.z - scale c t
  let psi : Vec 5 ℤ := fun i => 8 * (centred σ.z i + G) + U i - (n.g i).val
  let psi' : Vec 6 ℤ := fun k => 16 * lowBits r k + (∑ K, ditherInt (u K) k) + 8 * G - (highBits r k).val
  let v : View := (highBits r, modq psi', modq psi)
  let out := shownOf t c n.J (n.parts A c v) ζ v.1 (ditherInt (u 2))
  if (∀ i, 0 ≤ psi i ∧ psi i < q) ∧ (∀ k, 0 ≤ psi' k ∧ psi' k < q) ∧ out.2 ≠ none then some out else none

theorem law_fit (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (n : Named) (σ : Sig) :
    law (fit (fixedHash H) A t n σ) = (unif (Vec 5 (ZMod 8))).bind fun d => (unif Dither).bind fun u =>
      n.draw.bind fun ζ => PMF.pure (fitOut H A t n σ d u ζ) := by
  simp only [fit, fixedHash, law_bind, law_sample, law_pure, PMF.pure_bind]
  rfl

/-- The dithers of the nonce pieces, with the hidden piece's own dither in its place. -/
theorem dither_update (X : Piece → NoncePiece) (J : Piece) (x : NoncePiece) :
    update (fun K => dither (X K)) J (dither x) = fun K => dither (update X J x K) := by
  funext K
  by_cases h : K = J
  · subst h; simp
  · simp [h]

/-- **Forward.** An accepted attempt is a stock pass on its nonce that signs, with the same signature, and Fit, given the
hidden piece's own dither, the hidden dither and the offsets, rebuilds what the attempt shows. -/
theorem forward {H : Bytes → Out} {A : Mat} {s : Pair} {n : Named} {x : NoncePiece} {u : Dither} {ζ : Offsets}
    {mu : Bytes} {xs : Shown} {σ : Sig} (hs : Gyre.Online.Short s) (hg : gOf (update n.X n.J x) = n.g)
    (h : settleOut H A s n x u ζ mu = (xs, some σ)) :
    passOut H A s mu (nonceOf (update n.X n.J x)) = some σ ∧
      fitOut H A (image A s) n σ (dither x) u ζ = some xs := by
  obtain ⟨F, hσ⟩ := settleOut_some hs (congrArg Prod.snd h)
  have hx : (settleOut H A s n x u ζ mu).1 = xs := congrArg Prod.fst h
  have hne : (settleOut H A s n x u ζ mu).1.2 ≠ none := by
    intro e
    have h2 := congrArg Prod.snd h
    unfold settleOut at h2 e
    dsimp only at h2 e
    rw [e] at h2
    cases h2
  refine ⟨hσ ▸ F.pass, ?_⟩
  rw [hσ, F.signature_eq]
  unfold fitOut
  dsimp only
  rw [show sampleInBall (H (ctOf H mu (highOf A (update n.X n.J x) (update n.u n.J u)))) =
    cOf H mu (highOf A (update n.X n.J x) (update n.u n.J u)) from rfl, Gyre.Online.rest_eq, F.facts.high,
    dither_update, ← hg]
  simp only [F.facts.psi, modq_val]
  have hpk : ∀ k, 16 * lowBits (A.app (nonceOf (update n.X n.J x)) -
      scale (cOf H mu (highOf A (update n.X n.J x) (update n.u n.J u))) (modq s.2)) k +
      (∑ K, ditherInt (update n.u n.J u K) k) + 8 * (G : ℤ) -
      ((highOf A (update n.X n.J x) (update n.u n.J u) k).val : ℤ) =
      ((psi'Of (commit A (update n.X n.J x) (update n.u n.J u))
        (cOf H mu (highOf A (update n.X n.J x) (update n.u n.J u))) s k).val : ℤ) := F.facts.psi'
  simp only [hpk, modq_val]
  split_ifs with hc
  · exact congrArg some hx
  · exfalso
    apply hc
    refine ⟨fun i => ?_, fun k => ?_, ?_⟩
    · exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩
    · exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩
    · exact hne
end Nunatak.Band
