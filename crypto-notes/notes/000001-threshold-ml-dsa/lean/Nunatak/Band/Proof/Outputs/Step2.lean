import Nunatak.Band.Proof.Outputs.Step1
/-! # Each step of the ideal parties keeps the invariant: step 2 -/
noncomputable section
namespace Nunatak.Band.Protocol.Outs
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta Challenge)
open LowerBounds.Exact (fixedHash law)

variable {M : Mac}

section Steps
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem step2_post (j : ℕ) (i : Signer) (nm : Opening M) (st : State M) (hI : InvS H c a s piece st) :
    Leaves (Post H E c a s piece st (.step2 j i nm)) (partiesI (PW H E) c a s piece (.inr (.step2 j i nm)) st) := by
  simp only [partiesI, digest_pw, challenge_pw, pure_bind]
  split
  · refine leaves_pure (post_of H E c a s piece ?_ hI (Grows.refl _)); rfl
  · rename_i t ht
    have hA := hI j t ht
    split
    · refine leaves_pure (post_of H E c a s piece ?_ hI (Grows.refl _)); rfl
    · rename_i msg hmsg
      split
      · rename_i hcond
        split
        all_goals
          split
          · rename_i hchk
            refine leaves_pure ?_
            refine post_of H E c a s piece ?_ (inv_put hI ht ?_) (grows_put ht fun _ h => h)
            · rfl
            rcases signer_eq i with rfl | rfl
            · have hs : Settled c t := settled_of hmsg hcond.1 hcond.2.2.2
              obtain ⟨msg', hm', hl⟩ := hA.set hcond.1 hs
              rw [hmsg] at hm'; cases hm'
              obtain ⟨b1, b2⟩ : t.band 0 = none ∧ t.verdict 0 ≠ some true := by
                refine ⟨?_, fun ev => ?_⟩
                · cases e : t.band 0 with
                  | none => rfl
                  | some π => obtain ⟨ch, ζ, _, e', -⟩ := hA.band π e; rw [hcond.2.1] at e'; cases e'
                · obtain ⟨ch, ζ, _, _, _, e', -⟩ := hA.verdict ev; rw [hcond.2.1] at e'; cases e'
              have hw1 : t.maskedW1 - (t.own 0).1 - (t.own (Fin.rev 0)).1 = highOf a.2 t.X t.u := by
                rw [hA.w]
                show _ + (t.own 0).1 + (t.own 1).1 - (t.own 0).1 - (t.own 1).1 = _
                abel
              refine ⟨hA.g, hA.w, hA.set, fun ch ζ e => ?_, fun π e => ?_, fun e => ?_⟩
              · simp only [upd_self] at e
                cases e
                refine ⟨hs, hcond.1, rfl, msg, hmsg, ?_, hl⟩
                rw [hchk.2, hw1]
                rfl
              · exact absurd e (by simp only; rw [b1]; simp)
              · exact absurd e (by simpa only using b2)
            · exact hA.congr rfl rfl rfl rfl rfl rfl rfl rfl (by simp only [upd_other]) rfl rfl rfl rfl
          · refine leaves_pure ?_
            refine post_of H E c a s piece ?_ (inv_put hI ht (hA.stop i)) (grows_put ht fun _ h => h); rfl
      · refine leaves_pure (post_of H E c a s piece ?_ hI (Grows.refl _)); rfl
end Steps
end Nunatak.Band.Protocol.Outs
