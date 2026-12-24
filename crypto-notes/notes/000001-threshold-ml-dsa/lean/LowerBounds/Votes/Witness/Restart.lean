import LowerBounds.Votes.Witness.Voters
/-! # A control for the dealing that survives a restart -/
noncomputable section
namespace LowerBounds.Votes.Voters
open Classical Finset Common LowerBounds.Entropy LowerBounds.Copies
open scoped ENNReal

/-- Each output of the network `once` is the value of the process that acts. -/
theorem once_inv {ι V : Type} (who : ℕ → ι) (v : ι → V) (A : List (Option V) → Bool) (m : ℕ) :
    ∀ (x : ι → V × Bool) (l : List (Option V)), (∀ j, (x j).1 = v j) → (∀ t o, l[t]? = some (some o) → o = v (who t)) →
    ∀ y ∈ ((once who V).run A m (x, l)).support, ∀ t o, y.2[t]? = some (some o) → o = v (who t) := by
  induction m with
  | zero => intro x l _ hl y hy; simp [Net.run] at hy; subst hy; exact hl
  | succ m ih =>
    intro x l hx hl y hy
    have e : (once who V).tick A (x, l) = PMF.pure (Function.update x (who l.length) ((x (who l.length)).1, (x (who l.length)).2 || A l),
        l ++ [if A l && !(x (who l.length)).2 then some (x (who l.length)).1 else none]) := by
      simp [Net.tick, once, pure, PMF.pure_map]
    rw [Net.run, e, PMF.pure_bind] at hy
    refine ih _ _ (fun j => ?_) (fun t o h => ?_) y hy
    · by_cases hj : j = who l.length
      · subst hj; simp [hx]
      · simp [Function.update_of_ne hj, hx]
    · rcases lt_trichotomy t l.length with ht | ht | ht
      · rw [List.getElem?_append_left ht] at h; exact hl t o h
      · subst ht
        simp only [List.getElem?_concat_length, Option.some.injEq] at h
        split_ifs at h
        cases h; exact hx _
      · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

/-- **Control.** With no restart the attacker never wins against the toy, for all strategies, lengths and silent sets. -/
theorem toy_no_restart {G F : Type} [Fintype G] [Field F] [Fintype F] {N : ℕ} (α : Fin N → F) (base early : Finset (Fin N))
    (f : ℕ) (late : G) (hG : Fintype.card G ≤ 2 * f + 1) (A A' : Finset G) (Q : Finset (Fin N)) (n : ℕ) (β β') :
    (toy α base early f late).win n (running ∅ A false) (running ∅ A' true) β β' Q = 0 := by
  rw [Dealing.win, ← mean_const (toy (G := G) α base early f late).start 0]
  congr 1
  funext ω
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  rintro y hy ⟨d, d', h1, h2, -⟩
  have inv := once_inv (turn (G := G)) (speech α base ω) _ n _ [] (fun _ => rfl) (by simp) y hy
  have key : ∀ (b : Bool) (z : G), some (some (Sum.inl z)) ∈
      (Prepared.sets (running ∅ A false) (running ∅ A' true)).heard (turn (G := G)) (.inr b) y.2 → (z ∈ A ↔ b = true) := by
    intro b z hz
    simp only [Worlds.heard, List.mem_mapIdx] at hz
    obtain ⟨t, ht, hz⟩ := hz
    split_ifs at hz with hw
    have := inv t (.inl z) (by rw [List.getElem?_eq_getElem ht]; simpa using hz)
    rcases hp : turn (G := G) t with ⟨w, r⟩ | c
    · rw [hp] at this hw
      simp only [speech, Sum.inl.injEq] at this
      subst this
      cases r <;> cases b <;> by_cases hA : z ∈ A <;> by_cases hA' : z ∈ A' <;> simp_all [Prepared.sets, running]
    · rw [hp] at this; simp [speech] at this
  simp only [toy] at h1 h2
  split_ifs at h1 h2 with c1 c2
  have s1 := card_le_card (show ({z : G | some (some (Sum.inl z)) ∈ (Prepared.sets (running ∅ A false) (running ∅ A' true)).heard (turn (G := G)) (.inr false) y.2} : Finset G) ⊆ Aᶜ from
    fun z hz => by have := key false z (by simpa using hz); simp_all)
  have s2 := card_le_card (show ({z : G | some (some (Sum.inl z)) ∈ (Prepared.sets (running ∅ A false) (running ∅ A' true)).heard (turn (G := G)) (.inr true) y.2} : Finset G) ⊆ A from
    fun z hz => by have := key true z (by simpa using hz); simp_all)
  have := card_add_card_compl A
  have a1 := lt_of_lt_of_le c1.1 s1
  have a2 := lt_of_lt_of_le c2.1 s2
  omega

end LowerBounds.Votes.Voters
