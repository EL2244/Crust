import Nunatak.Band.Proof.Outputs.Step1
/-! # Each step of the ideal parties keeps the invariant: step 4 -/
noncomputable section
namespace Nunatak.Band.Protocol.Outs
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta Challenge)
open LowerBounds.Exact (fixedHash law)

variable {M : Mac}

section Steps
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

set_option maxRecDepth 8000 in
theorem step4_post (j : ℕ) (i : Signer) (nm : Fine) (st : State M) (hI : InvS H c a s piece st) :
    Leaves (Post H E c a s piece st (.step4 j i nm)) (partiesI (PW H E) c a s piece (.inr (.step4 j i nm)) st) := by
  show Leaves _ (parties (PW H E) c a s piece (.inr (.step4 j i nm)) st)
  simp only [parties]
  split
  · refine leaves_pure (post_of H E c a s piece ?_ hI (Grows.refl _)); rfl
  · rename_i t ht
    have hA := hI j t ht
    split
    · rename_i ch ζ h π f hse htop hband hhe
      split
      · rename_i hcond
        split
        · rename_i hh
          refine leaves_pure (post_of H E c a s piece ?_ (inv_put hI ht ?_) (grows_put ht fun _ h => h))
          · rfl
          rcases signer_eq i with rfl | rfl
          · refine ⟨hA.g, hA.w, hA.set, hA.seen, hA.band, fun e => ?_⟩
            simp only [upd_self, Option.some.injEq, decide_eq_true_eq] at e
            exact ⟨ch, ζ, h, π, f, hse, htop, hband, by simp only [upd_self], hh, e⟩
          · exact hA.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp only [upd_other]) (by simp only [upd_other])
        · refine leaves_pure (post_of H E c a s piece ?_ (inv_put hI ht (hA.stop i)) (grows_put ht fun _ h => h)); rfl
      · refine leaves_pure (post_of H E c a s piece ?_ hI (Grows.refl _)); rfl
    · refine leaves_pure (post_of H E c a s piece ?_ hI (Grows.refl _)); rfl
end Steps
end Nunatak.Band.Protocol.Outs
