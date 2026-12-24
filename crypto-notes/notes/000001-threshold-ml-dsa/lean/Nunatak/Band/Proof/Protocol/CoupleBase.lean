import Nunatak.Band.Proof.Protocol.Core
import Nunatak.Proof.Protocol.Lin
/-! # What the online game shows, from the attempt's true values

An attempt of the online game, with its hidden nonce piece, dither and offsets fixed, gives the same outcome whatever the
named values of the piece that `P*` lacks. Its parts, found from the sum of the view, are the attempt's true parts. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete lacking)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

/-! ## The key pieces -/

section Pieces
variable (c : Corruption) (s : Pair) (named : Party → ModPair)

theorem piecesOf_ne (p : Party) (hp : p ≠ c.party) : piecesOf s c named p = named p := update_of_ne hp _ _

theorem sum_piecesOf : ∑ p, piecesOf s c named p = (modq s.1, modq s.2) :=
  Nunatak.Protocol.sum_update_piece named c.party _

/-- Off the piece that `P*` lacks, the game's key pieces are the named ones. -/
theorem keyPieceAt_named (roles : Roles) (K : Piece) (hK : K ≠ lackedBy (c.role roles)) :
    keyPieceAt (piecesOf s c named) roles K = keyPieceAt named roles K := by
  refine piecesOf_ne c s named _ fun e => hK ?_
  simp only [lacking, lackedBy, Corruption.role] at e ⊢
  rw [← e, Equiv.symm_apply_apply, Fin.rev_rev]

theorem sum_keyPieceAt_pieces (roles : Roles) : ∑ K, keyPieceAt (piecesOf s c named) roles K = (modq s.1, modq s.2) := by
  rw [Nunatak.Protocol.sum_keyPieceAt, sum_piecesOf]
end Pieces

/-! ## The parts -/

/-- The parts of the three pieces add up to `(ψ, ψ')` of the attempt. -/
theorem sum_parts (A : Mat) (X : Piece → NoncePiece) (u : Piece → Dither) (c : Fin 256 → ℤ) (kp : Piece → ModPair)
    (s : Pair) (hk : ∑ K, kp K = (modq s.1, modq s.2)) :
    ∑ K, part A (gOf X) K (X K) (u K) c (kp K) =
      (psiOf X c s, psi'Of (fun K => commitPiece A (gOf X) K (X K) (u K)) c s) := by
  simp only [part, Finset.sum_add_distrib]
  rw [← Nunatak.Protocol.keyPart_sum, hk]
  ext i
  · simp [psiOf, Nunatak.Protocol.xi, Nunatak.Protocol.keyPart, Prod.fst_sum, Finset.sum_apply,
      nsmul_eq_mul]
  · simp [psi'Of, Nunatak.Protocol.keyPart, Prod.snd_sum, Finset.sum_apply, nsmul_eq_mul, sub_eq_add_neg]

theorem complete_congr (J : Piece) (k1 k2 : Piece → ModPair) (sum : ModPair) (h : ∀ K, K ≠ J → k1 K = k2 K) :
    complete J k1 sum = complete J k2 sum := by
  funext K
  simp only [complete]
  by_cases hK : K = J
  · subst hK
    rw [update_self, update_self, Finset.sum_congr rfl fun K' hK' => h K' (Finset.ne_of_mem_erase hK')]
  · rw [update_of_ne hK, update_of_ne hK, h K hK]

/-! ## Pure values in this world -/

instance : Inhabited Seen := ⟨⟨0, 0, none, (∅, ∅), none, false⟩⟩

section Values
variable (H : Bytes → Out) (E : Rho → Mat)

/-- `μ` of a message. -/
def muOf (pk : PK) (m : Bytes) : Bytes := valOf H E (digest (PW H E).hash pk m)
theorem digest_eq (pk : PK) (m : Bytes) : digest (PW H E).hash pk m = pure (muOf H E pk m) := rfl

/-- `c~` and `c` of `μ` and `w₁`. -/
def chalOf (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Bytes × (Fin 256 → ℤ) := valOf H E (challengeOf (PW H E).hash mu w1)
theorem challengeOf_eq (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    challengeOf (PW H E).hash mu w1 = pure (chalOf H E mu w1) := rfl

/-- The outcome of an attempt whose hidden piece, dither and offsets are fixed. -/
def settleV (A : Mat) (s : Pair) (n : Named) (x : NoncePiece) (u : Dither) (ζ : Offsets) (mu : Bytes) :
    Shown × Option Sig := valOf H E (settle (PW H E).hash A s n x u ζ mu)
theorem settle_eq (A : Mat) (s : Pair) (n : Named) (x : NoncePiece) (u : Dither) (ζ : Offsets) (mu : Bytes) :
    settle (PW H E).hash A s n x u ζ mu = pure (settleV H E A s n x u ζ mu) := rfl
end Values

/-- **An attempt reads the named values only off the hidden piece.** -/
theorem settle_congr {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (A : Mat) (s : Pair) (n1 n2 : Named)
    (hJ : n1.J = n2.J) (hg : n1.g = n2.g) (hX : ∀ K, K ≠ n1.J → n1.X K = n2.X K) (hu : ∀ K, K ≠ n1.J → n1.u K = n2.u K)
    (hk : ∀ K, K ≠ n1.J → n1.key K = n2.key K) (x : NoncePiece) (u : Dither) (ζ : Offsets) (mu : Bytes) :
    settle hash A s n1 x u ζ mu = settle hash A s n2 x u ζ mu := by
  have eX : update n1.X n2.J x = update n2.X n2.J x := by
    rw [← hJ]; funext K; by_cases h : K = n1.J
    · subst h; simp
    · simp [update_of_ne h, hX K h]
  have eu : update n1.u n2.J u = update n2.u n2.J u := by
    rw [← hJ]; funext K; by_cases h : K = n1.J
    · subst h; simp
    · simp [update_of_ne h, hu K h]
  have ep : ∀ c v, n1.parts A c v = n2.parts A c v := fun c v => by
    simp only [Named.parts]
    rw [← hJ]
    exact complete_congr _ _ _ _ fun K hK => by rw [hg, hX K hK, hu K hK, hk K hK]
  simp only [settle, eX, eu, ep, hJ]

/-- The view of an attempt with the nonce `X` and dithers `u` at the challenge `c`. -/
def viewOf (A : Mat) (s : Pair) (X : Piece → NoncePiece) (u : Piece → Dither) (c : Fin 256 → ℤ) : View :=
  (highOf A X u, psi'Of (fun K => commitPiece A (gOf X) K (X K) (u K)) c s, psiOf X c s)

/-- **The parts found from the view are the attempt's true parts.** -/
theorem parts_true (A : Mat) (s : Pair) (piece : Party → ModPair) (t : AttemptRec M) (J : Piece) (ζ : Offsets)
    (c : Fin 256 → ℤ) (hg : t.g = gOf t.X) (hk : ∑ K, keyPieceAt piece t.roles K = (modq s.1, modq s.2)) :
    (namedOf piece t J ζ).parts A c (viewOf A s t.X t.u c) = fun K => partAt A piece t c K := by
  simp only [Named.parts, namedOf, viewOf]
  refine Nunatak.Protocol.complete_eq _ _ _ _ ?_ fun K _ => rfl
  simp only [partAt, hg]
  exact (sum_parts A t.X t.u c _ s hk).symm

section Ideal
variable (H : Bytes → Out) (E : Rho → Mat)

/-- The challenge of an attempt with the nonce `X` and dithers `u`. -/
def chalAt (A : Mat) (X : Piece → NoncePiece) (u : Piece → Dither) (mu : Bytes) : Bytes × (Fin 256 → ℤ) :=
  chalOf H E mu (highOf A X u)

/-- **What the online game shows of an attempt whose hidden values are in place**, from its true parts. -/
theorem settleV_ideal (A : Mat) (s : Pair) (piece : Party → ModPair) (t : AttemptRec M) (J : Piece) (ζ : Offsets)
    (mu : Bytes) (hg : t.g = gOf t.X) (hk : ∑ K, keyPieceAt piece t.roles K = (modq s.1, modq s.2)) :
    settleV H E A s (namedOf piece t J ζ) (t.X J) (t.u J) ζ mu =
      (shownOf (image A s) (chalAt H E A t.X t.u mu).2 J (fun K => partAt A piece t (chalAt H E A t.X t.u mu).2 K) ζ
          (highOf A t.X t.u) (ditherInt (t.u 2)),
        (shownOf (image A s) (chalAt H E A t.X t.u mu).2 J (fun K => partAt A piece t (chalAt H E A t.X t.u mu).2 K) ζ
          (highOf A t.X t.u) (ditherInt (t.u 2))).2.map fun _ =>
          signature A (image A s) (chalAt H E A t.X t.u mu).1 (chalAt H E A t.X t.u mu).2 (gOf t.X)
            (viewOf A s t.X t.u (chalAt H E A t.X t.u mu).2) (ditherSum fun K => dither (t.X K)) 0) := by
  have hX : update (namedOf piece t J ζ).X (namedOf piece t J ζ).J (t.X J) = t.X := by simp [namedOf]
  have hu : update (namedOf piece t J ζ).u (namedOf piece t J ζ).J (t.u J) = t.u := by simp [namedOf]
  have hp := parts_true A s piece t J ζ (chalAt H E A t.X t.u mu).2 hg hk
  unfold settleV
  simp only [settle, hX, hu, challengeOf_eq]
  simp only [viewOf] at hp
  rw [pw_pure_bind]
  simp only [chalAt] at hp ⊢
  rw [hp]
  rfl
end Ideal
end Nunatak.Band.Protocol
