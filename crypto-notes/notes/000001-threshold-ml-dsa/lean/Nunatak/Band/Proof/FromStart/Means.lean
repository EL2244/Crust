import Nunatak.Band.Statement.Runs
import Nunatak.Band.Proof.Protocol.DeferA
import Nunatak.Band.Proof.Protocol.CouplePrep
import Nunatak.Band.Proof.OneLaw.Draws
/-! # A run from the preprocessing: the means over the draws

What an attempt shows reads the nonce pieces and dithers that the adversary names only with the hidden values put in, and
it reads no named offsets. A uniform rounding, and then a hidden piece drawn given that rounding, is a uniform hidden
piece. The offsets of an attempt are uniform whichever piece is hidden. -/
noncomputable section
namespace Nunatak.Band.Protocol.FromStartProof
open Classical Function Common
open Finset hiding image
open Nunatak.Protocol (Party Roles Signer lackedBy pieceOf Corruption ModPair keyPieceAt Eta)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

theorem complete_congr (J : Piece) {f f' : Piece → ModPair} (h : ∀ K, K ≠ J → f K = f' K) (v : ModPair) :
    Nunatak.Protocol.complete J f v = Nunatak.Protocol.complete J f' v := by
  unfold Nunatak.Protocol.complete
  rw [Finset.sum_congr rfl fun K hK => h K (Finset.ne_of_mem_erase hK)]
  funext K
  by_cases hK : K = J
  · subst hK; simp only [update_self]
  · simp only [update_of_ne hK, h K hK]

/-- What an attempt shows reads the named pieces and dithers only with the hidden values put in, and no named offsets. -/
theorem settleOut_congr (H : Bytes → Out) (A : Mat) (s : Pair) {n n' : Named} (x : NoncePiece) (u : Dither)
    (ζ : Offsets) (mu : Bytes) (hJ : n.J = n'.J) (hg : n.g = n'.g) (hk : n.key = n'.key)
    (hX : update n.X n.J x = update n'.X n'.J x) (hu : update n.u n.J u = update n'.u n'.J u) :
    settleOut H A s n x u ζ mu = settleOut H A s n' x u ζ mu := by
  obtain ⟨J, g, X, u0, key, o⟩ := n
  obtain ⟨J', g', X', u0', key', o'⟩ := n'
  dsimp only at hJ hg hk hX hu
  subst hJ hg hk
  have hp : ∀ c v, Named.parts ⟨J, g, X, u0, key, o⟩ A c v = Named.parts ⟨J, g, X', u0', key, o'⟩ A c v := by
    intro c v
    unfold Named.parts
    dsimp only
    refine complete_congr J (fun K hK => ?_) _
    have h1 := congrFun hX K
    have h2 := congrFun hu K
    simp only [update_of_ne hK] at h1 h2
    simp only [h1, h2]
  unfold settleOut
  dsimp only
  simp only [hX, hu, hp]

set_option linter.constructorNameAsVariable false in
theorem fiber_ne (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) :
    (unif NoncePiece).toOuterMeasure {x | gOf (update X J x) = g} ≠ 0 := by
  refine event_ne_zero_iff.2 ?_
  obtain ⟨x0, hx0⟩ : (univ.filter fun x : NoncePiece => gOf (update X J x) = g).Nonempty := by
    have hq : 0 < q := by norm_num [q]
    rw [← Finset.card_pos, card_bandFiber]
    exact pow_pos hq 1280
  have hx1 : gOf (update X J x0) = g := by
    rw [Finset.mem_filter] at hx0
    exact hx0.2
  refine ⟨x0, ?_, PMF.mem_support_uniformOfFintype x0⟩
  exact hx1

/-- **A uniform rounding, and then a hidden piece drawn given it, is a uniform hidden piece.** -/
theorem mean_given_gOf (J : Piece) (X : Piece → NoncePiece) (K : Vec 5 (ZMod 8) → NoncePiece → ℝ≥0∞) :
    mean (unif (Vec 5 (ZMod 8))) (fun g => mean (given (unif NoncePiece) fun x => gOf (update X J x) = g) (K g)) =
      mean (unif NoncePiece) fun x => K (gOf (update X J x)) x := by
  have e : ∀ g, mean (given (unif NoncePiece) fun x => gOf (update X J x) = g) (K g) =
      mean (given (unif NoncePiece) fun x => gOf (update X J x) = g) fun x => K (gOf (update X J x)) x := by
    intro g
    refine mean_congr _ fun x hx => ?_
    rw [given_passes (fiber_ne J X g) hx]
  simp only [e]
  rw [← mean_bind, ← unif_gOf J X, bind_given_map]

/-- The offsets that an attempt draws are uniform, whichever piece is hidden: the named ones are uniform here. -/
theorem mean_draw (J : Piece) (F : Offsets → Offsets → ℝ≥0∞) (hF : ∀ ζ ζ', F ζ ζ' = F 0 ζ') :
    mean (unif Offsets) (fun ζ => mean (if J = 2 then PMF.pure ζ else unif Offsets) (F ζ)) =
      mean (unif Offsets) (F 0) := by
  by_cases hJ : J = 2
  · simp only [hJ, if_true, mean_pure]
    exact congrArg (mean (unif Offsets)) (funext fun ζ => hF ζ ζ)
  · simp only [hJ, if_false]
    rw [show (fun ζ => mean (unif Offsets) (F ζ)) = fun _ => mean (unif Offsets) (F 0) from
      funext fun ζ => by rw [funext (hF ζ)]]
    exact mean_const _ _
end Nunatak.Band.Protocol.FromStartProof
