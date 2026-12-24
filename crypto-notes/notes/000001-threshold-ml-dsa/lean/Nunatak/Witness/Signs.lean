import Nunatak.Proof.Completes
/-! # An honest run signs under some hash, and the premise on the challenge has content -/
noncomputable section
namespace Nunatak.Protocol.Witness
open Classical Function Common
open Finset hiding image

theorem ball_zero_count : ((List.finRange 256).filter fun k => sampleInBall (fun _ => 0) k ≠ 0).length = 49 := by
  decide +kernel
theorem ball_last_count : ((List.finRange 256).filter fun k => sampleInBall (fun _ => 255) k ≠ 0).length ≠ 49 := by
  decide +kernel
theorem whole_iff (c : Fin 256 → ℤ) : Whole c ↔ ((List.finRange 256).filter fun k => c k ≠ 0).length = 49 := by
  unfold Whole
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 256).filter _)]
  refine Eq.congr_left (congrArg card ?_)
  ext k
  simp

/-- Under the hash whose every byte is 0, each challenge has its 49 nonzero coefficients. -/
theorem whole_zero (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Whole (cOf (fun _ _ => 0) mu w1) :=
  (whole_iff _).2 ball_zero_count
/-- Control: under the hash whose every byte is 255, no challenge has them. -/
theorem never_whole (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : ¬ Whole (cOf (fun _ _ => 255) mu w1) :=
  fun h => ball_last_count ((whole_iff _).1 h)

/-- Under the hash whose every byte is 0 and the specification's rule at step 3, for every matrix, short key, sharing, message
and pair of known pieces, some draw of the hidden pieces makes the five steps output a signature that the stock verifier
accepts. -/
theorem signs_somewhere (expandA : Rho → Mat) (M : EtaMac) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (roles : Roles) (J : Piece) (X₀ : Piece → NoncePiece) (P₀ : Piece → AttemptPiece)
    (eta : Signer → Eta) (kB kB' : Signer → BatchKey) (kA kA' : Signer → AttemptKey M) (tB : Signer → Fin 256 → Tag)
    (tA : Signer → AttemptTags M) (msg : Bytes) (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3)
    (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) :
    ∃ x y σ,
      letI : EarlyRule := .specified
      let X := update X₀ J x
      let P := update P₀ J y
      let W : World := .plain (fun _ _ => 0) expandA
      let c : Corruption := ⟨p, false⟩
      let b := newBatch c piece roles kB kB' tB
      let n : NonceRec := ⟨roles, X, gOf X, fun _ => none, fun _ => false⟩
      let t := newAttempt c a.2 b 0 n P eta (highBitsOf a.2 X P + eta 0 + eta 1) kA kA' tA
      (∃ st, (deliver W msg m₁ m₂ m₃).serve (parties W c a s piece) ⟨[b], [n], [t], []⟩ = pure (some σ, st)) ∧
        accepts W.hash 55 (.of a (image a.2 s)) msg σ = pure True := by
  obtain ⟨x, y, σ, -, hb, hw⟩ := canSign (fun _ _ => 0) a s piece roles J X₀ P₀ msg h1 h2 hsum (whole_zero _ _)
  exact ⟨x, y, σ, @completes .specified (fun _ _ => 0) expandA M p a s piece roles J _ _ eta kB kB' kA kA' tB tA msg m₁ m₂ m₃ σ
    h1 h2 hsum hb hw⟩
end Nunatak.Protocol.Witness
