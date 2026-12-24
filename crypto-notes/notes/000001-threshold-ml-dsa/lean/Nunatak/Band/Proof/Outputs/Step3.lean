import Nunatak.Band.Proof.Outputs.Step1
/-! # Each step of the ideal parties keeps the invariant: step 3 -/
noncomputable section
namespace Nunatak.Band.Protocol.Outs
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta Challenge)
open LowerBounds.Exact (fixedHash law)

variable {M : Mac}

section Steps
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

set_option maxRecDepth 8000 in
theorem step3_post (j : ℕ) (i : Signer) (nm : Top) (st : State M) (hI : InvS H c a s piece st) :
    Leaves (Post H E c a s piece st (.step3 j i nm)) (partiesI (PW H E) c a s piece (.inr (.step3 j i nm)) st) := by
  show Leaves _ (parties (PW H E) c a s piece (.inr (.step3 j i nm)) st)
  simp only [parties]
  split
  · refine leaves_pure (post_of H E c a s piece ?_ hI (Grows.refl _)); rfl
  · rename_i t ht
    have hA := hI j t ht
    split
    · rename_i ch ζ h hse hhe
      split
      · rename_i htop
        split
        · refine leaves_pure (post_of H E c a s piece ?_ (inv_put hI ht ?_) (grows_put ht fun _ h => h))
          · rfl
          rcases signer_eq i with rfl | rfl
          · refine ⟨hA.g, hA.w, hA.set, hA.seen, fun π' e => ?_, fun e => ?_⟩
            · simp only [upd_self] at e
              cases e
              exact ⟨ch, ζ, h, hse, by simp only [upd_self], rfl⟩
            · exfalso
              obtain ⟨_, _, _, _, _, _, e', -⟩ := hA.verdict e
              rw [htop] at e'; cases e'
          · exact hA.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp only [upd_other]) (by simp only [upd_other]) rfl rfl
        · refine leaves_pure (post_of H E c a s piece ?_ (inv_put hI ht ?_) (grows_put ht fun _ h => h))
          · rfl
          rcases signer_eq i with rfl | rfl
          · have b1 : t.band 0 = none := by
              cases e : t.band 0 with
              | none => rfl
              | some π => obtain ⟨_, _, _, _, e', -⟩ := hA.band π e; rw [htop] at e'; cases e'
            refine ⟨hA.g, hA.w, hA.set, hA.seen, fun π' e => ?_, fun e => ?_⟩
            · have e' : t.band 0 = some π' := e
              rw [b1] at e'; cases e'
            exfalso
            obtain ⟨_, _, _, _, _, _, e', -⟩ := hA.verdict e
            rw [htop] at e'; cases e'
          · exact hA.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl (upd_other t.topHeard (some h)) rfl rfl rfl
      · refine leaves_pure (post_of H E c a s piece ?_ hI (Grows.refl _)); rfl
    · refine leaves_pure (post_of H E c a s piece ?_ hI (Grows.refl _)); rfl
end Steps
end Nunatak.Band.Protocol.Outs
