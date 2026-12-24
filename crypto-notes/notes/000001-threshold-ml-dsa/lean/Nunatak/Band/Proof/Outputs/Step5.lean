import Nunatak.Band.Proof.Outputs.Step1
/-! # Each step of the ideal parties keeps the invariant: step 5, where the first signer outputs -/
noncomputable section
namespace Nunatak.Band.Protocol.Outs
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta Challenge)
open LowerBounds.Exact (fixedHash law)

variable {M : Mac}

section Steps
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

set_option maxRecDepth 8000 in
theorem step5_post (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2))
    (j : ℕ) (nm : Low) (st : State M) (hI : InvS H c a s piece st) :
    Leaves (Post H E c a s piece st (.step5 j nm)) (partiesI (PW H E) c a s piece (.inr (.step5 j nm)) st) := by
  show Leaves _ (parties (PW H E) c a s piece (.inr (.step5 j nm)) st)
  simp only [parties]
  split
  · refine leaves_pure (post_of H E c a s piece ?_ hI (Grows.refl _)); rfl
  · rename_i t ht
    have hA := hI j t ht
    split
    · rename_i ch ζ h π l hse htop hband hhe
      split
      · rename_i hcond
        split
        · rename_i hchk
          refine leaves_pure ⟨inv_put hI ht (hA.stop 0), grows_put ht fun _ h => h, ?_⟩
          obtain ⟨-, -, hζ, msg, hm, hch, hl⟩ := hA.seen ch ζ hse
          obtain ⟨ch', ζ', h', π', f', e1, e2, e3, e4, e5, e6⟩ := hA.verdict hcond.1
          rw [hse] at e1; cases e1
          rw [htop] at e2; cases e2
          rw [hband] at e3; cases e3
          obtain ⟨hf, hlow⟩ := hchk
          rw [hf] at e4; cases e4
          obtain ⟨ch'', ζ'', h'', b1, b2, hπ⟩ := hA.band π hband
          rw [hse] at b1; cases b1
          rw [htop] at b2; cases b2
          subst hζ
          subst hch
          subst e5
          subst hlow
          subst hπ
          set v := sentAt a.2 piece t (chOf H a s t msg).2.2 t.trueOffsets with hv
          set P := sharedAt a.2 (image a.2 s) piece t (chOf H a s t msg) t.trueOffsets with hP
          have ok : Accepts P (topsOf v) (finesOf P v) := by
            have hb : both 0 (topOf (v 0)) (topOf (v 1)) = topsOf v := both_eq (topsOf v) 0
            rw [hb] at e6
            have hf' : both 0 (fineOf (bandOf P (topsOf v)) (v 0)) (fineOf (bandOf P (topsOf v)) (v 1)) = finesOf P v :=
              both_eq (finesOf P v) 0
            rw [hf'] at e6
            exact e6
          obtain ⟨σ, hG⟩ := gives_of_accepts hsum hA.g (t.hidden c) t.trueOffsets msg ok
          have hσ := assembles H M a s piece t (t.hidden c) 1 t.trueOffsets msg σ h1 h2 hsum hA.g hG
          have he : outOf H c a s piece t msg = some σ := gives_out hG
          rw [he] at hl
          have key : ∀ σ' : Sig, σ' = σ → Good H a s (st.put j (t.stop 0)) (j, σ') := by
            rintro σ' rfl
            have hlt : j < st.attempts.length := (List.getElem?_eq_some_iff.1 ht).1
            exact ⟨t.stop 0, List.getElem?_set_self hlt, msg, hm, hl, hσ.2⟩
          intro o ho
          obtain rfl := List.mem_singleton.1 ho
          exact key _ hσ.1
        · refine leaves_pure (post_of H E c a s piece ?_ (inv_put hI ht (hA.stop 0)) (grows_put ht fun _ h => h)); rfl
      · refine leaves_pure (post_of H E c a s piece ?_ hI (Grows.refl _)); rfl
    · refine leaves_pure (post_of H E c a s piece ?_ hI (Grows.refl _)); rfl
end Steps
end Nunatak.Band.Protocol.Outs
