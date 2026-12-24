import Nunatak.Band.Statement.Completes
import Nunatak.Band.Proof.CanPass
import Nunatak.Proof.Protocol.Lin
/-! # Step 5 gives the attempt's signature, and the test can pass -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Function Common
open Finset hiding image
open Nunatak.Protocol (Party Roles Signer lackedBy pieceOf Corruption ModPair keyPieceAt Eta Challenge xi keyPart
  keyPart_sum sum_keyPieceAt complete_eq)
open LowerBounds.Exact (fixedHash)

/-- The three true parts sum to `(ψ, ψ')`. -/
theorem sum_part (A : Mat) (X : Piece → NoncePiece) (u : Piece → Dither) (c : Fin 256 → ℤ) (kp : Piece → ModPair) (s : Pair)
    (hk : ∑ K, kp K = (modq s.1, modq s.2)) :
    ∑ K, part A (gOf X) K (X K) (u K) c (kp K) = (psiOf X c s, psi'Of (commit A X u) c s) := by
  simp only [part, Finset.sum_add_distrib]
  rw [← keyPart_sum, hk]
  ext i
  · simp [psiOf, xi, keyPart, Prod.fst_sum, Finset.sum_apply, nsmul_eq_mul]
  · simp [psi'Of, commit, keyPart, Prod.snd_sum, Finset.sum_apply, nsmul_eq_mul, sub_eq_add_neg]

theorem sum_partAt {M : Mac} (A : Mat) (piece : Party → ModPair) (t : AttemptRec M) (c : Fin 256 → ℤ) (s : Pair)
    (hsum : ∑ p, piece p = (modq s.1, modq s.2)) (hg : t.g = gOf t.X) :
    ∑ K, partAt A piece t c K = (psiOf t.X c s, psi'Of (commit A t.X t.u) c s) := by
  unfold partAt
  rw [hg]
  exact sum_part A t.X t.u c _ s (by rw [sum_keyPieceAt, hsum])

/-- The coarse cell and the low bits give the value back. -/
theorem join_low (v : ModPair) : (fun k => ((2 ^ 18 * ((topOf v).1 k).val + (lowOf v k).val : ℕ) : Fq)) = v.1 := by
  funext k
  rw [topZ_val]
  simp only [lowOf, Fin.val_ofNat]
  rw [Nat.div_add_mod, ZMod.natCast_zmod_val]

theorem gives_out {M : Mac} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {piece : Party → ModPair} {t : AttemptRec M}
    {J : Piece} {ζ : Offsets} {msg : Bytes} {σ : Sig} (h : Gives H a s piece t J ζ msg σ) :
    (settleOut H a.2 s (namedOf piece t J ζ) (t.X J) (t.u J) ζ (fixedMu H (.of a (image a.2 s)) msg)).2 = some σ := by
  obtain ⟨x, hx⟩ := h
  rw [settle_fixed] at hx
  exact congrArg Prod.snd (Prog.ret.inj hx)

theorem assembles : Assembles := by
  intro H M a s piece t J K ζ msg σ h1 h2 hsum hg h
  have ho := gives_out h
  refine ⟨?_, Gyre.Online.passOut_valid (s := s) ⟨h1, h2⟩ (passOut_of_settle ⟨h1, h2⟩ ho)⟩
  obtain ⟨F, hσ⟩ := settleOut_some ⟨h1, h2⟩ ho
  have eX : update (namedOf piece t J ζ).X (namedOf piece t J ζ).J (t.X J) = t.X := update_eq_self J t.X
  have eu : update (namedOf piece t J ζ).u (namedOf piece t J ζ).J (t.u J) = t.u := update_eq_self J t.u
  rw [eX, eu] at F hσ
  generalize fixedMu H (.of a (image a.2 s)) msg = mu at F hσ ⊢
  change Accepted a.2 s t.X t.u (cOf H mu (highOf a.2 t.X t.u)) at F
  change σ = signature a.2 (image a.2 s) (ctOf H mu (highOf a.2 t.X t.u)) (cOf H mu (highOf a.2 t.X t.u)) (gOf t.X)
    (highOf a.2 t.X t.u, psi'Of (commit a.2 t.X t.u) (cOf H mu (highOf a.2 t.X t.u)) s,
      psiOf t.X (cOf H mu (highOf a.2 t.X t.u)) s) (ditherSum fun K => dither (t.X K)) 0 at hσ
  dsimp only
  generalize cOf H mu (highOf a.2 t.X t.u) = c at F hσ ⊢
  have hψ : (partAt a.2 piece t c 0 + partAt a.2 piece t c 2 - ζ 1).1 + (sentAt a.2 piece t c ζ 1).1 = psiOf t.X c s := by
    have e := congrArg Prod.fst (sum_partAt a.2 piece t c s hsum hg)
    rw [Fin.sum_univ_three] at e
    rw [← Prod.fst_add, ← show _ = psiOf t.X c s from e]
    refine congrArg Prod.fst ?_
    show _ + (partAt a.2 piece t c 1 + ζ 1) = _
    abel
  rw [join_low, hψ, hσ]
  unfold assemble
  dsimp only
  have hf : (fun i => ((psiOf t.X c s i).val : ZMod 8) + t.g i - ∑ K' ∈ univ.erase K, dither (t.X K') i) =
      dither (t.X K) := by
    funext i
    have e := congrArg (Int.cast : ℤ → ZMod 8) (F.facts.psi i)
    simp only [ditherSum, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast,
      ZMod.natCast_zmod_val, Int.cast_ofNat, show (8 : ZMod 8) = 0 from rfl, zero_mul, zero_add] at e
    rw [hg, ← e, ← Finset.add_sum_erase _ _ (mem_univ K)]
    abel
  rw [hf, update_eq_self K fun K' => dither (t.X K'), hg]
  simp only [signature]

theorem complete_congr (J : Piece) {f g : Piece → ModPair} (sum : ModPair) (h : ∀ K, K ≠ J → f K = g K) :
    Nunatak.Protocol.complete J f sum = Nunatak.Protocol.complete J g sum := by
  unfold Nunatak.Protocol.complete
  rw [Finset.sum_congr rfl fun K hK => h K (Finset.ne_of_mem_erase hK)]
  funext K
  by_cases e : K = J
  · subst e; simp only [update_self]
  · simp only [update_of_ne e, h K e]

theorem canComplete : CanComplete := by
  intro H M a s piece t J ζ msg h1 h2
  obtain ⟨x, hg, σ, hσ⟩ := accepted_draw H a.2 ⟨h1, h2⟩ (namedOf piece t J ζ) (t.u J) ζ
    (fixedMu H (.of a (image a.2 s)) msg)
  refine ⟨x, σ, hg, (settleOut H a.2 s (namedOf piece t J ζ) x (t.u J) ζ (fixedMu H (.of a (image a.2 s)) msg)).1, ?_⟩
  rw [settle_fixed, ← hσ, Prod.mk.eta]
  refine congrArg pure ?_
  unfold settleOut namedOf Named.parts
  dsimp only
  have hk (c : Fin 256 → ℤ) (sum : ModPair) : Nunatak.Protocol.complete J
      (fun K => part a.2 t.g K (update t.X J x K) (t.u K) c (keyPieceAt piece t.roles K)) sum =
      Nunatak.Protocol.complete J (fun K => part a.2 t.g K (t.X K) (t.u K) c (keyPieceAt piece t.roles K)) sum := by
    exact complete_congr J sum fun K h => by simp only [update_of_ne h]
  simp only [update_self, update_idem, hk]
end Nunatak.Band.Protocol
