import RimeCapped.Levers.Proof.Copy.Steps
/-! # The late box reads no cell twice, and no vector of a closed slot -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function MeasureTheory Common Levers.Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {b b' : Books ρ} {e e' : Entries ρ} {ω ω' : Tape ρ} {s s' : Vectors} {ℓ : ℕ}

/-- Two tapes and two sets of vectors agree on all that the late box may still read. -/
structure Agree (b : Books ρ) (e : Entries ρ) (ω ω' : Tape ρ) (s s' : Vectors) : Prop where
  pool : s.1 = s'.1
  slots : ∀ ℓ ∈ b.slots, s.2 ℓ = s'.2 ℓ
  fresh : ∀ ℓ, b.next ≤ ℓ → ω.at false ℓ = ω'.at false ℓ
  live : ∀ j, Live b e j → ω.at true j = ω'.at true j
theorem Agree.calm (h : Agree b e ω ω' s s') (c : Calm b e b' e') : Agree b' e' ω ω' s s' :=
  ⟨h.pool, c.slots ▸ h.slots, c.next ▸ h.fresh, fun j hj => h.live j (c.live j hj)⟩
theorem Live.opened (t : Tidy b e) {j : ℕ} (h : Live (b.opened 1) e j) : Live b e j := fun u hu =>
  (mem_insert.1 (b.slots_opened_one ▸ h u hu)).resolve_left (t.entry j u hu).2.1.ne
theorem Live.closed {j : ℕ} (h : Live (b.closed {ℓ}) e j) : Live b e j := fun u hu => (mem_sdiff.1 (h u hu)).1
theorem Live.answered {j : ℕ} {I : ρ.Places} {c : Challenge} (h : Live (b.answered ℓ I c) e j) : Live b e j := fun u hu =>
  mem_of_mem_erase (h u hu)

theorem onTape_congr (F : Fit ρ κ) (A : Mat) (φ : Centre) (p : Box.Player ρ Prop) (T : Bytes → Option Out) (t : Tidy b e) (V V' : Centre)
    (h : Agree b e ω ω' s s') : onTape false A φ V ω p T b e s = onTape false A φ V' ω' p T b e s' := by
  revert s s'
  refine copy_induction F A 0 φ (M := fun p T b e => ∀ {s s' : Vectors}, Agree b e ω ω' s s' →
    onTape false A φ V ω p T b e s = onTape false A φ V' ω' p T b e s') ?_ ?_ ?_ ?_ ?_ p T b e t
  · intro a T b e s s' _
    exact (worth_ret ..).trans (worth_ret ..).symm
  · intro p T b e β l p' T' b' e' _ eq _ ih s s' h
    rw [eq, eq]
    exact mean_congr _ fun a ha => (ih a ha).2 (h.calm (ih a ha).1)
  · intro p p' T b e t _ eq _ ih s s' h
    rw [eq, eq, h.pool, h.fresh _ le_rfl]
    refine ih ⟨rfl, fun ℓ hℓ => ?_, fun ℓ hℓ => h.fresh ℓ (le_self_add.trans hℓ), fun j hj => h.live j (hj.opened t)⟩
    by_cases c : ℓ = b.next
    · simp only [c, update_self]
    · simp only [update_of_ne c]
      exact h.slots ℓ ((mem_insert.1 (b.slots_opened_one ▸ hℓ)).resolve_left c)
  · intro p p' T b e ℓ _ hℓ eq _ ih s s' h
    rw [eq, eq, h.pool, h.slots ℓ hℓ]
    exact ih ⟨rfl, fun i hi => h.slots i (mem_sdiff.1 hi).1, h.fresh, fun j hj => h.live j hj.closed⟩
  · intro p p' T b e j u c I w _ hu hℓ _ eq _ ih s s' h
    rw [eq, eq, h.pool, h.slots _ hℓ.2, h.live j fun v hv => Option.some.inj (hu.symm.trans hv) ▸ hℓ.2]
    exact mean_congr _ fun z _ => ih z ⟨rfl, fun i hi => h.slots i (mem_of_mem_erase hi), h.fresh, fun j hj => h.live j hj.answered⟩
end RimeCapped.Levers
