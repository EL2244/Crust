import Stateless.Proof.Signs.Facts
import Nunatak.Proof.OneLaw.Count
/-! # An accepted attempt of the four-party signer is a stock pass that signs

Under a fixed hash an attempt whose pieces are all fixed has one outcome. If its test passes, the facts of `Facts` make the
stock pass on its nonce sign with the attempt's own signature (`StockPass`), and Fit, given the lacking piece's own dither
and attempt piece, rebuilds what the attempt shows (`forward`, the first half of the count behind `Fit`). -/
noncomputable section
namespace Stateless
open Classical Function Common
open Nunatak (G NoncePiece View index top dither ctOf cOf signature stockOn)
open LowerBounds.Exact (fixedHash law)

section
variable {A : Mat} {s : Pair} {X : Party → NoncePiece} {P : Party → AttemptPiece} {c : Fin 256 → ℤ}

/-- The signature of an accepted attempt is the stock pass's triple on its nonce. -/
theorem Facts.signature_eq (F : Facts A s X P c) (ct : Bytes) :
    signature A (image A s) ct c (gOf X) (w1At A X P, psi'At A X P c s, psiAt X c s)
      (ditherSum fun j => dither (X j)) (maskSum P) =
    ⟨ct, nonceOf X P + scale c (modq s.1), makeHint (-scale c (modq (low (image A s))))
      (A.app (nonceOf X P) - scale c (modq s.2) + scale c (modq (low (image A s))))⟩ := by
  unfold signature
  dsimp only
  rw [F.read, Gyre.Online.rounded_key, Gyre.Online.rest_eq, Gyre.Online.makeHint_eq, F.high]

theorem Facts.weight_le (F : Facts A s X P c) : weight (makeHint (-scale c (modq (low (image A s))))
    (A.app (nonceOf X P) - scale c (modq s.2) + scale c (modq (low (image A s))))) ≤ 55 := by
  simpa only [weight, Gyre.Online.makeHint_eq, F.high, decide_eq_true_eq] using F.few
end

/-- An attempt whose pieces are all fixed, written with the commitment's rounding and openings. -/
theorem settle_eq (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (X : Party → NoncePiece)
    (P : Party → AttemptPiece) (mu : Bytes) : settle H A s J X P mu =
      if Passes (image A s) (cOf H mu (w1At A X P))
          (w1At A X P, psi'At A X P (cOf H mu (w1At A X P)) s, psiAt X (cOf H mu (w1At A X P)) s) then
        (((w1At A X P, psi'At A X P (cOf H mu (w1At A X P)) s, psiAt X (cOf H mu (w1At A X P)) s),
          some (dither (X J), P J)),
          some (signature A (image A s) (ctOf H mu (w1At A X P)) (cOf H mu (w1At A X P)) (gOf X)
            (w1At A X P, psi'At A X P (cOf H mu (w1At A X P)) s, psiAt X (cOf H mu (w1At A X P)) s)
            (ditherSum fun j => dither (X j)) (maskSum P)))
      else (((w1At A X P, psi'At A X P (cOf H mu (w1At A X P)) s, psiAt X (cOf H mu (w1At A X P)) s), none), none) :=
  rfl

/-- **A stock pass on the nonce of an accepted attempt gives the attempt's signature.** -/
theorem passOut_of_settle {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {X : Party → NoncePiece}
    {P : Party → AttemptPiece} {mu : Bytes} {σ : Sig} (hs : Gyre.Online.Short s)
    (h : (settle H A s J X P mu).2 = some σ) : Gyre.Online.passOut H A s mu (nonceOf X P) = some σ := by
  rw [settle_eq] at h
  split_ifs at h with ok
  obtain rfl := Option.some.inj h
  have F := facts (c := cOf H mu (w1At A X P)) (Gyre.Online.bounds _ hs _) ok
  unfold Gyre.Online.passOut
  dsimp only
  rw [F.nonce]
  exact (if_pos ⟨F.short, F.small, F.carry, F.weight_le⟩).trans (congrArg some (F.signature_eq _).symm)

/-- **An accepted attempt is a stock pass** (Lemma 2). -/
theorem stockPass : StockPass := by
  intro H A s J X P mu σ h1 h2 h
  have hp := passOut_of_settle ⟨h1, h2⟩ h
  refine ⟨fun i => Nunatak.passOut_range ⟨h1, h2⟩ hp i, ?_⟩
  rw [show stockOn (fixedHash H) A s mu (nonceOf X P) = pure (Gyre.Online.passOut H A s mu (nonceOf X P)) from rfl,
    Gyre.Online.law_pure, hp]

/-- Fit on drawn values: the lacking piece's dither `u` and attempt piece `p`. -/
def fitOut (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (J : Party) (X : Party → NoncePiece) (g : Vec 5 (ZMod 8))
    (P : Party → AttemptPiece) (σ : Sig) (u : Vec 5 (ZMod 8)) (p : AttemptPiece) : Option (View × Option Rel) :=
  let c := sampleInBall (H σ.ct)
  let P' := update P J p
  let r := A.app σ.z - scale c t
  let psi : Vec 5 ℤ := fun i =>
    8 * (centred σ.z i + maskSum P' i + G) + ditherSum (update (fun j => dither (X j)) J u) i - (g i).val
  let psi' : Vec 6 ℤ := fun k => 16 * (lowBits r k + mask'Sum P' k) + dither'Sum P' k + 8 * G - (highBits r k).val
  let v : View := (highBits r, modq psi', modq psi)
  if (∀ i, 0 ≤ psi i ∧ psi i < q) ∧ (∀ k, 0 ≤ psi' k ∧ psi' k < q) ∧ Passes t c v then some (v, some (u, p)) else none

/-- Fit is a uniform draw of the lacking piece's dither and attempt piece, and then `fitOut`. -/
theorem fit_eq (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (J : Party) (X : Party → NoncePiece) (g : Vec 5 (ZMod 8))
    (P : Party → AttemptPiece) (σ : Sig) :
    fit H A t J X g P σ = (unif Rel).map fun up => fitOut H A t J X g P σ up.1 up.2 := by
  unfold fit
  congr 1

/-- **Forward.** An accepted attempt is a stock pass on its nonce that signs, with the same signature, and Fit, given the
lacking piece's own dither and attempt piece, rebuilds what the attempt shows. -/
theorem forward {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {X : Party → NoncePiece} {P : Party → AttemptPiece}
    {mu : Bytes} {x : View × Option Rel} {σ : Sig} (hs : Gyre.Online.Short s) (h : settle H A s J X P mu = (x, some σ)) :
    Gyre.Online.passOut H A s mu (nonceOf X P) = some σ ∧
      fitOut H A (image A s) J X (gOf X) P σ (dither (X J)) (P J) = some x := by
  rw [settle_eq] at h
  split_ifs at h with ok
  swap; · cases h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain rfl := Option.some.inj h2
  subst h1
  have F := facts (c := cOf H mu (w1At A X P)) (Gyre.Online.bounds _ hs _) ok
  have hr : A.app (nonceOf X P + scale (cOf H mu (w1At A X P)) (modq s.1)) - scale (cOf H mu (w1At A X P)) (image A s) =
      A.app (nonceOf X P) - scale (cOf H mu (w1At A X P)) (modq s.2) := Gyre.Online.rest_eq
  rw [F.signature_eq]
  constructor
  · unfold Gyre.Online.passOut
    dsimp only
    rw [F.nonce]
    exact if_pos ⟨F.short, F.small, F.carry, F.weight_le⟩
  · unfold fitOut
    dsimp only
    rw [show sampleInBall (H (ctOf H mu (w1At A X P))) = cOf H mu (w1At A X P) from rfl, hr, F.high]
    simp only [update_eq_self, F.psi, F.psi', Nunatak.modq_val]
    exact if_pos ⟨fun i => ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩,
      fun k => ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩, ok⟩
end Stateless
