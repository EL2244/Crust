import Nunatak.Engine.Proof.Posterior.Factor
/-! # The two kernels read only what a framed kernel may read

The steps of the proof between the engine with random seeds and the engine with both proofs simulated hold for every kernel of
the hidden signing fields that reads only the signing fields of the hidden seeds, the other seeds and signing's index. This
file shows that the kernel that keeps the seed's own fields and the kernel that draws them afresh are such kernels. -/
noncomputable section
namespace Nunatak.Engine.Assemble
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws Nunatak.Engine.Posterior
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- The kernel that keeps the hidden seed's own signing fields reads these alone. -/
theorem keepFields_reads (c : Corruption) : (keepFields c : FieldKernel F M).Reads c := by
  intro seedP seedP' rq sd z z' st h _ _
  unfold keepFields
  rw [h sd (.inl rfl)]

/-- The seeds of a setting give a batch pieces that do not depend on the hidden halves. -/
theorem seeds_halves (S : Setting F M) (f : Fields M) (h h' : (s : Side) → Halves s) (L : Piece) :
    SamePieces S.rq S.sid (S.seeds (f, h) L) (S.seeds (f, h') L) := by
  unfold Setting.seeds
  split
  · exact .rfl
  · split
    · exact .rfl
    · refine ⟨by rw [hidden_at, hidden_at], by rw [hidden_at, hidden_at], by rw [hidden_at, hidden_at], ?_⟩
      funext j
      unfold noncePiece
      split
      · rw [hidden_at, hidden_at]
      · next s n _ =>
        by_cases hs : s = S.sid
        · rw [hs, hidden_at, hidden_at]
        · unfold Setting.hiddenSeed
          rw [if_neg hs, if_neg hs]
theorem tags_halves (S : Setting F M) (f : Fields M) (h h' : (s : Side) → Halves s) : S.tags (f, h) = S.tags (f, h') := by
  unfold Setting.tags signingTags
  rw [hidden_at, hidden_at]
theorem w1At_halves (S : Setting F M) (f : Fields M) (h h' : (s : Side) → Halves s) : S.w1At (f, h) = S.w1At (f, h') := by
  funext a
  unfold Setting.w1At
  simp only [(seeds_halves S f h h' _).piece, (seeds_halves S f h h' _).attempt]

/-- The law of the redrawn fields for two pairs of settings that are alike, whatever the hidden halves. -/
theorem kernel_congr {S₁ S₂ T₁ T₂ : Setting F M} (hS : Alike S₁ S₂) (hT : Alike T₁ T₂) (f : Fields M)
    (h h' : (s : Side) → Halves s) :
    T₁.kernel (fun k => Nunatak.gOf fun L => (S₁.seeds (f, h) L S₁.sid).nonce k) (S₁.tags (f, h))
        (fun t => S₁.w1At (f, h) t + (S₁.seeds (f, h) 0 S₁.sid).eta t + (S₁.seeds (f, h) 1 S₁.sid).eta t) =
      T₂.kernel (fun k => Nunatak.gOf fun L => (S₂.seeds (f, h') L S₁.sid).nonce k) (S₂.tags (f, h'))
        (fun t => S₂.w1At (f, h') t + (S₂.seeds (f, h') 0 S₁.sid).eta t + (S₂.seeds (f, h') 1 S₁.sid).eta t) := by
  rw [hT.kernel, tags_halves S₁ f h h', w1At_halves S₁ f h h', hS.tags, hS.w1At]
  simp only [(seeds_halves S₁ f h h' _).nonce, (seeds_halves S₁ f h h' _).eta, (hS.seeds _ _).nonce, (hS.seeds _ _).eta]

/-- The kernel that draws the hidden signing fields afresh reads the signing fields of the hidden seeds, the seeds that a
corrupt signer holds, and signing's index alone. -/
theorem redrawFields_reads (c : Corruption) (A : Mat) (piece : Party → ModPair) :
    (redrawFields c A piece : FieldKernel F M).Reads c := by
  intro seedP seedP' rq sd z z' st hf ho hz
  unfold redrawFields
  split
  · rfl
  · next i hi =>
    have ha : c.active = true := by
      by_contra ha
      rw [if_neg ha] at hi
      cases hi
    have hc : c.At rq.plan.roles (roleOf i) := by
      refine ⟨ha, ?_⟩
      rw [if_pos ha] at hi
      unfold signerOf at hi
      split at hi
      · next h => cases hi; exact h
      · split at hi
        · next h => cases hi; exact h
        · cases hi
    rw [hidden_of_at hc] at hf ho
    have e₁ := ho ha _ (pieceOf_ne i)
    have e₂ := ho ha _ (two_ne (1 - i))
    have e₃ (x : Sid × Fin cap) (hx : x ∈ rq.plan.old) :
        (seedP (pieceOf (1 - i)) x.1).nonce = (seedP' (pieceOf (1 - i)) x.1).nonce :=
      congrArg Fields.nonce (hf x.1 (.inr (List.mem_map_of_mem hx)))
    dsimp only
    rw [hf sd (.inl rfl)]
    have alike (o o' : Sid → Fin cap → NoncePiece) (h : ∀ x ∈ rq.plan.old, o x.1 x.2 = o' x.1 x.2) :
        Alike (postSetting A piece i seedP rq sd o) (postSetting A piece i seedP' rq sd o') :=
      ⟨rfl, rfl, rfl, rfl, e₁, e₂, rfl, fun x hx _ => h x hx⟩
    refine kernel_congr (alike _ _ fun x hx => congrFun (e₃ x hx) x.2) (alike _ _ fun x hx => ?_) _ _ _
    unfold heldX RState.indexOf
    rw [hz, e₃ x hx]
end Nunatak.Engine.Assemble
