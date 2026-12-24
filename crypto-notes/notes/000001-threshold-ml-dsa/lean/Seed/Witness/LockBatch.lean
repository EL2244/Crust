import Seed.Proof.LockBatchState
/-! The game with batches can be laid out and played: keys open, a challenge is answered, an exposed party shows its state. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Bt
open Classical Finset Common Seed.Keys
variable {S U V P K Y Lb C R : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop)

/-- A layout exists when no party sits at 0 and each committee has more than f parties. -/
theorem layout_exists (h0 : ∀ s, 0 ∉ p.committee s) (h : ∀ s, p.f s < #(p.committee s)) :
    Nonempty (p.Layout (Fin 8224 ⊕ Fin 44)) := by
  have hc : ∀ s, 0 < Fintype.card (p.Party s) - p.f s := fun s => by
    have : Fintype.card (p.Party s) = #(p.committee s) := Fintype.card_coe _
    have := h s
    omega
  exact ⟨h0, fun s => ⟨fun u => (u, ⟨0, hc s⟩), fun _ _ e => congrArg Prod.fst e⟩,
    fun s => ⟨fun u => (.inl u, ⟨0, hc s⟩), fun _ _ e => Sum.inl.inj (congrArg Prod.fst e)⟩⟩

variable {L : p.Layout R} (σ : BatchState K Lb L) (d : BatchDraws K Y Lb C L)
/-- The named row opens its keys, and then the seal is ready. -/
theorem keys_open {s : S} {v : V} (hn : σ.lock.named = some (s, v)) (hk : keyed v) (hd : σ.lock.game.deal s ≠ none)
    (hs : σ.shift s v = none) (E : Shifts L s) : (batchReply k keyed σ d (.keys s v E)).isSome ∧
      Ready (batchStep keyed σ (.keys s v E : BatchCall K Lb C L)) := by
  have e : lockStep keyed (.keys s v : p.LockCall K Lb C) σ.lock = σ.lock := by simp only [lockStep, hn, or_true, if_true]
  have ho : Opens C keyed σ s v := ⟨hs, hk, by rw [e]; exact hd, .inr (by rw [e]; exact hn)⟩
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 hd
  refine ⟨by simp only [batchReply, if_pos ho, hD, Option.map_some, Option.isSome_some], s, v, ?_, ?_⟩
  · simp only [batchStep, if_pos ho, e, hn]
  · simp only [batchStep, if_pos ho, update_same]; exact Option.some_ne_none E
/-- With a key on the named row, the first challenge is answered. -/
theorem challenge_taken {s : S} {v : V} {E : Shifts L s} (hn : σ.lock.named = some (s, v)) (hs : σ.shift s v = some E)
    (hh : σ.lock.held = none) (hk : (secret (points E (Batch.world (d.2.1 s v)) 0).1).isSome) (l : Lb)
    (M₀ M₁ : Timelock.Word) : (batchReply k keyed σ d (.seal (.challenge l M₀ M₁))).isSome := by
  have hr : Ready σ := ⟨s, v, hn, by rw [hs]; exact Option.some_ne_none E⟩
  simp only [batchReply, if_pos hr, lockAnswer, lockReply, lockStep, hn, hh, Timelock.answer, hs, Option.getD_some, hk,
    and_self, if_true, Option.isSome_some]
/-- A party exposed for tails shows its polynomials and points of the batch. -/
theorem look_answered {s : S} (v : V) {h : p.Party s} (hh : h.1 ∈ σ.lock.game.exposedTail s) :
    batchReply k keyed σ d (.look s v h) = some (holding (Batch.world (d.2.1 s v)) h) := by
  simp only [batchReply, if_pos hh]
end Seed.Setup.Bt
