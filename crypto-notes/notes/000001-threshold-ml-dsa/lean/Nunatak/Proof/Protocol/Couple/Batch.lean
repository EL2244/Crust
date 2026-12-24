import Nunatak.Proof.Protocol.Couple.Law
/-! # The step that starts a batch -/
noncomputable section
set_option linter.unusedSimpArgs false
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common

variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece named : Party → ModPair)

theorem keyPieceAt_named (hpn : ∀ p, p ≠ c.party → piece p = named p) (roles : Roles) (K : Piece)
    (hK : K ≠ hid c roles) : keyPieceAt piece roles K = keyPieceAt named roles K := by
  refine hpn _ fun e => hK ?_
  simp only [lacking, hid, lackedBy, Corruption.role] at e ⊢
  rw [← e, Equiv.symm_apply_apply, Fin.rev_rev]

theorem batchRel_new (hpn : ∀ p, p ≠ c.party → piece p = named p) (roles : Roles) (keys κ : Signer → BatchKey)
    (tags : Signer → Fin 256 → Tag) :
    BatchRel c (newBatch c piece roles keys κ tags) (newBatch c named roles keys κ tags) := by
  have r (x : Party → ModPair) : (newBatch c x roles keys κ tags).roles = roles := rfl
  have k (x : Party → ModPair) : (newBatch c x roles keys κ tags).key = macKeys (c.role roles) keys κ := rfl
  refine ⟨(r _).trans (r _).symm, (k _).trans (k _).symm, fun i hi => ?_⟩
  simp only [newBatch] at hi ⊢
  split_ifs
  · rfl
  · rw [keyPieceAt_named c piece named hpn roles _ hi]

theorem coupled_bind_pure {β X Y : Type} {Rel : X → Y → Prop} (q : PMF β) (fL : β → X) (fO : β → Y)
    (h : ∀ b, Rel (fL b) (fO b)) : Coupled Rel 1 0 (q.bind fun b => PMF.pure (fL b)) (q.bind fun b => PMF.pure (fO b)) :=
  Coupled.of_joint (q.map fun b => (fL b, fO b)) (by rw [PMF.map_comp]; exact (PMF.bind_pure_comp _ q).symm)
    (by rw [PMF.map_comp]; exact (PMF.bind_pure_comp _ q).symm)
    fun r hr => by obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact h b

theorem hid_of_at {roles : Roles} {r : Role} (h : c.At roles r) : hid c roles = lackedBy r := by
  simp [hid, h.2]

theorem entry_keyTag_eq (hpn : ∀ p, p ≠ c.party → piece p = named p) (roles : Roles) (keys κ : Signer → BatchKey)
    (tags : Signer → Fin 256 → Tag) : c.entry roles (newBatch c piece roles keys κ tags).keyTag =
      c.entry roles (newBatch c named roles keys κ tags).keyTag := by
  have hb := batchRel_new c piece named hpn roles keys κ tags
  simp only [Corruption.entry]
  split_ifs with h1 h2
  · rw [hb.keyTag 0 (by simp only [newBatch]; rw [hid_of_at c h1]; decide)]
  · rw [hb.keyTag 1 (by simp only [newBatch]; rw [hid_of_at c h2]; decide)]
  · rfl

theorem getElem?_append_one {α : Type} (l : List α) (x : α) (i : ℕ) :
    (l ++ [x])[i]? = if i < l.length then l[i]? else if i = l.length then some x else none := by
  split_ifs with h1 h2
  · exact List.getElem?_append_left h1
  · subst h2; simp
  · rw [List.getElem?_eq_none]; simp; omega

/-- **A new batch.** -/
theorem coupled_batch (hpn : ∀ p, p ≠ c.party → piece p = named p) (roles : Roles) (keys : Signer → BatchKey)
    (tags : Signer → Fin 256 → Tag) (u : State M × Extra M) (v : (SimState M × Nunatak.State) × List AttemptPiece)
    (h : Inv H E c a s piece u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv H E c a s piece r.2 r'.2) 1 0
      (hostIX H E c a s piece (.inr (.batch roles keys tags)) u)
      (hostP H E c a s named (.inr (.batch roles keys tags)) v) := by
  rw [hostIX_eq, hostP_eq]
  simp only [partiesI, falseRec, refuse, parties, simulator]
  simp only [serve_seq, serve_sample, serve_pure, serve_map, lawW_bind, lawW_map, lawW_sample, lawW_pure, PMF.map_bind, PMF.bind_map, PMF.pure_bind, PMF.bind_pure_comp, PMF.map_comp, PMF.pure_map, Function.comp_def, PMF.bind_bind]
  simp only [grow, lt_self_iff_false, if_false, PMF.pure_map]
  refine coupled_bind_pure _ _ _ fun κ => ⟨entry_keyTag_eq c piece named hpn roles keys κ tags, ?_⟩
  refine { h with lenB := by simp [h.lenB], batch := fun b bL bS hL hS => ?_, batchTrue := fun b bL i hL h0 => ?_ }
  · simp only [getElem?_append_one, h.lenB] at hL hS
    split_ifs at hL hS with h1 h2
    · exact h.batch b bL bS hL hS
    · cases hL; cases hS; exact batchRel_new c piece named hpn roles keys κ tags
  · simp only [getElem?_append_one] at hL
    split_ifs at hL with h1 h2
    · exact h.batchTrue b bL i hL h0
    · cases hL; simp only [newBatch] at h0 ⊢; rw [if_neg h0]
end Nunatak.Protocol
