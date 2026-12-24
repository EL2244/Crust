import LargeTables.Proof.Engine.Facts.Step

/-! What only grows along Reach. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting Peeks
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {s s' s'' : Pub G} {τ τ' : Log G}

structure Later (s s' : Pub G) : Prop where
  clash : s.clash → s'.clash
  early : s.early → s'.early
  forged : s.forged → s'.forged
  tab : ∀ z a, s.tab z = some a → s'.tab z = some a
  known : s.known.isSome → s'.known = s.known
  store : ∀ ρ l y, s.store ρ l = some y → s'.store ρ l = some y
  made : ∀ g m, s.made g = some m → s'.made g = some m
  first : ∀ rid g, s.first rid = some g → s'.first rid = some g
  drawn : s.drawn ⊆ s'.drawn
theorem Later.refl (s : Pub G) : Later s s := ⟨id, id, id, fun _ _ => id, fun _ => rfl, fun _ _ _ => id, fun _ _ => id, fun _ _ => id, subset_rfl⟩
theorem Later.trans (h : Later s s') (k : Later s' s'') : Later s s'' :=
  ⟨k.clash ∘ h.clash, k.early ∘ h.early, k.forged ∘ h.forged, fun z a e => k.tab z a (h.tab z a e),
    fun e => (k.known (by rw [h.known e]; exact e)).trans (h.known e), fun ρ l y e => k.store ρ l y (h.store ρ l y e),
    fun g m e => k.made g m (h.made g m e), fun g m e => k.first g m (h.first g m e), h.drawn.trans k.drawn⟩
theorem Later.good (h : Later s s') (g : s'.Good) : s.Good := ⟨fun e => g.1 (h.clash e), fun e => g.2.1 (h.early e), fun e => g.2.2 (h.forged e)⟩
theorem Later.snap_known (h : Later s s') (k : s.known.isSome) {p p' : Past G} (e : p.L.prog = p'.L.prog) : (s.snap p).known = (s'.snap p').known := by
  simp only [Pub.snap, h.known k, e]
theorem later_hashed {z a} (h : s.Agrees z a) : Later s (s.hashed X z a) :=
  { Later.refl s with
    clash := .inl
    tab := fun y b e => by
      by_cases hy : y = z
      · subst hy; simp only [Pub.hashed, update_self, h b e]
      · simp only [Pub.hashed, update_of_ne hy, e] }
theorem later_tested {i p e} : Later s (s.tested C i p e) := { Later.refl s with forged := .inl }
theorem later_set {i n p a} : Later s (s.set i n p a) := { Later.refl s with }
theorem later_say {i n m} : Later s (s.say i n m) := { Later.refl s with }
theorem later_begun {i p} : Later s (s.begun i p) := { Later.refl s with }
theorem later_went {i n p} : Later s (s.went C i n p) := { Later.refl s with early := .inl }
theorem later_kept {i n p r} : Later s (s.kept i n p r) := { Later.refl s with }
theorem later_drew {i a} : Later s (s.drew X i a) := { Later.refl s with clash := .inl, drawn := Set.subset_insert _ _ }
theorem later_opened {p m} (h : s.first p.L.rid = none) : Later s (s.opened p m) :=
  { Later.refl s with
    made := fun g o e => by
      by_cases hg : g = p.L.now
      · subst hg; simp only [Pub.opened, update_self, e, Option.some_or]
      · simp only [Pub.opened, update_of_ne hg, e]
    first := fun g o e => by
      by_cases hg : g = p.L.rid
      · subst hg; simp [h] at e
      · simp only [Pub.opened, update_of_ne hg, e] }
theorem store_put {t : G.Store} {ρ l y ρ' l' y'} (h : t ρ' l' = some y') : t.put ρ l y ρ' l' = some y' := by
  unfold LargeTables.Setting.Store.put
  split_ifs with d
  · by_cases e : ρ' = ρ
    · subst e
      rw [update_self, update_of_ne, h]
      rintro rfl; simp [d.1] at h
    · rw [update_of_ne e, h]
  · exact h
/-- A reply is taken with no call, or with one call of the hash. -/
theorem Took.state {L e o} (h : Took X L s e o s') : s' = s ∨ ∃ z a, s.Agrees z a ∧ s' = s.hashed X z a := by
  cases h <;> first | exact .inl rfl | exact .inr ⟨_, _, ‹_›, rfl⟩
theorem Took.later {L e o} (h : Took X L s e o s') : Later s s' := by
  rcases h.state with rfl | ⟨z, a, g, rfl⟩; exacts [.refl _, later_hashed g]
theorem Took.frame {L e o} (h : Took X L s e o s') : s' = { s with tab := s'.tab, clash := s'.clash } := by
  rcases h.state with rfl | ⟨z, a, h, rfl⟩ <;> rfl
theorem Took.next {L L' e} (h : Took X L s e (some L') s') :
    L'.prog = L.prog ∧ L'.rid = L.rid ∧ L'.priv = L.priv ∧ L'.given = L.given ∧ L'.taken = L.taken + 1 := by
  cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Step.grows {c r} (h : Step C C' X s τ c r s' τ') : Later s s' := by
  cases h with
  | hash z a h => exact later_hashed h
  | fix k => exact { Later.refl s with known := fun e => by obtain ⟨k', e⟩ := Option.isSome_iff_exists.1 e; simp [e] }
  | store ρ l y => exact { Later.refl s with store := fun _ _ _ => store_put }
  | draw => exact later_drew
  | start i x priv y rid m p s₁ _ _ _ a _ e => subst e; exact ((later_hashed a).trans later_begun).trans later_say
  | undue | failed => exact later_set
  | stopped i n e p b s₁ _ _ _ k => exact (later_tested.trans k.later).trans later_set
  | sent i n e p b L s₁ m s₂ _ _ _ k _ e => subst e; exact ((later_tested.trans k.later).trans later_went).trans later_say
  | first i n e p b L s₁ s₂ m r _ _ _ k _ e f => subst e; exact (((later_tested.trans k.later).trans later_set).trans (later_opened f)).trans later_kept
  | later i n e p b L s₁ s₂ r _ _ _ k _ e => subst e; exact ((later_tested.trans k.later).trans later_set).trans later_kept
  | _ => exact .refl _
theorem Step.prefix {c r} (h : Step C C' X s τ c r s' τ') : τ <+: τ' := by
  cases h <;> simp only [List.append_assoc, List.prefix_append, List.prefix_rfl]

@[simp] theorem put_self {β : Type} (f : G.H → ℕ → β) (i n b) : put f i n b i n = b := by simp [LargeTables.Setting.put]
theorem put_ne {β : Type} (f : G.H → ℕ → β) {i n j m} (b) (h : ¬ (j = i ∧ m = n)) : put f i n b j m = f j m := by
  unfold LargeTables.Setting.put
  by_cases e : j = i
  · subst e; rw [update_self, update_of_ne fun x => h ⟨rfl, x⟩]
  · rw [update_of_ne e]
theorem put_cases {β : Type} (f : G.H → ℕ → β) (i n b j m) : (j = i ∧ m = n ∧ put f i n b j m = b) ∨ (¬ (j = i ∧ m = n) ∧ put f i n b j m = f j m) := by
  by_cases h : j = i ∧ m = n
  · obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨rfl, rfl, put_self ..⟩
  · exact .inr ⟨h, put_ne _ _ h⟩

end LargeTables.Engine
