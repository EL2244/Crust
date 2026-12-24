import Nunatak.Band.Proof.Outputs.Tools
/-! # Each step of the ideal parties keeps the invariant: preprocessing, offsets and step 1 -/
noncomputable section
namespace Nunatak.Band.Protocol.Outs
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta Challenge)
open LowerBounds.Exact (fixedHash law)

variable {M : Mac}

section Steps
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- What a step keeps: the invariant, the growth of the state, and that each output is good. -/
structure Post (st : State M) (x : Ask M) (r : Two (PW H E).R Ask.Reply (.inr x) × State M) : Prop where
  inv : InvS H c a s piece r.2
  grows : Grows st r.2
  outs : ∀ o ∈ outA x r.1, Good H a s r.2 o

theorem post_of {st st' : State M} {x : Ask M} {y : Two (PW H E).R Ask.Reply (.inr x)}
    (ho : outA x y = []) (hI : InvS H c a s piece st') (hg : Grows st st') :
    Post H E c a s piece st x (y, st') :=
  ⟨hI, hg, fun o h => by rw [ho] at h; cases h⟩

theorem offsets_post (p : Point) (st : State M) (hI : InvS H c a s piece st) :
    Leaves (Post H E c a s piece st (.offsets p)) (partiesI (PW H E) c a s piece (.inr (.offsets p)) st) := by
  show Leaves _ (parties (PW H E) c a s piece (.inr (.offsets p)) st)
  simp only [parties]
  refine leaves_bind _ fun r => leaves_pure ?_
  refine post_of H E c a s piece (st' := { st with table := r.2 }) ?_ hI ⟨fun _ h => h, fun _ t h => ⟨t, h, fun _ h => h⟩⟩
  rfl

theorem prepare_post (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (st : State M) (hI : InvS H c a s piece st) :
    Leaves (Post H E c a s piece st (.prepare roles X u own keys tags))
      (partiesI (PW H E) c a s piece (.inr (.prepare roles X u own keys tags)) st) := by
  show Leaves _ (parties (PW H E) c a s piece (.inr (.prepare roles X u own keys tags)) st)
  simp only [parties]
  refine leaves_bind _ fun x => leaves_bind _ fun v => leaves_bind _ fun f => leaves_bind _ fun k => leaves_pure ?_
  refine post_of H E c a s piece ?_ (inv_append hI ?_) (grows_append _ _)
  · rfl
  exact AttInv.blank rfl rfl (fun _ hs => absurd hs (not_settled_new fun _ => rfl)) rfl rfl (by simp [newAttempt])

theorem step1_post (j : ℕ) (i : Signer) (msg : Bytes) (st : State M) (hI : InvS H c a s piece st) :
    Leaves (Post H E c a s piece st (.step1 j i msg)) (partiesI (PW H E) c a s piece (.inr (.step1 j i msg)) st) := by
  simp only [partiesI, digest_pw, settle_pw, pure_bind]
  split
  · refine leaves_pure (post_of H E c a s piece ?_ hI (Grows.refl _)); rfl
  · rename_i t ht
    have hA := hI j t ht
    split
    · rename_i hcond
      obtain ⟨b0, b1, b2⟩ := blank_of hA (not_settled_fresh hcond.1 hcond.2)
      have hm0 : ∀ m, t.message 0 = some m → update t.message i (some msg) 0 = some m := by
        intro m hm
        rcases signer_eq i with rfl | rfl
        · rw [hcond.2] at hm; cases hm
        · rw [upd_other]; exact hm
      split
      · rename_i hb
        refine leaves_bind _ fun ⟨ζ, T⟩ => leaves_pure ?_
        refine post_of H E c a s piece ?_ (inv_set hI ht T (fun e he => List.mem_cons_of_mem _ he) ?_)
          (grows_set ht hm0 T fun e he => List.mem_cons_of_mem _ he)
        · rfl
        refine AttInv.blank hA.g hA.w (fun h0 _ => ⟨msg, ?_, List.mem_cons_self ..⟩) b0 b1 b2
        rcases signer_eq i with rfl | rfl
        · exact upd_self t.message (some msg)
        · show update t.message 1 (some msg) 0 = some msg
          rw [upd_other]
          rcases hb with hb | hb
          · exact absurd hb h0
          · exact hb
      · rename_i hb
        refine leaves_pure (post_of H E c a s piece ?_ (inv_put hI ht ?_) (grows_put ht hm0))
        · rfl
        refine AttInv.blank hA.g hA.w (fun _ hs => ?_) b0 b1 b2
        have e := (hs i hcond.1).2 fun h => hb (Or.inl h)
        exact absurd (Or.inr (e.trans (update_self _ _ _))) hb
    · refine leaves_pure (post_of H E c a s piece ?_ hI (Grows.refl _)); rfl
end Steps
end Nunatak.Band.Protocol.Outs
