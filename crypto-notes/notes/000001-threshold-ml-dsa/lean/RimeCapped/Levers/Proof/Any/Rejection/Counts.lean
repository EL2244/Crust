import RimeCapped.Levers.Proof.Any.Rejection.Facts
/-! # The number of names with no team -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {t : Shared G} {β : Type}

/-- The names that are unused, or whose attempt has no team. -/
def free (a : Name G → Option (Attempt G β)) : ℕ := #{n ∈ names G | (a n).bind (·.team) = none}
theorem free_le (a : Name G → Option (Attempt G β)) : free a ≤ #(names G) := card_filter_le ..
theorem free_update {a : Name G → Option (Attempt G β)} {n u'} (e : u'.team = (a n).bind (·.team)) : free (update a n (some u')) = free a :=
  congrArg card (filter_congr fun m _ => by
    by_cases c : m = n
    · subst c; rw [update_self, ← e]; rfl
    · rw [update_of_ne c])
theorem free_put {a : Name G → Option (Attempt G β)} {n u u'} (h : a n = some u) (e : u'.team = u.team) :
    free (update a n (some u')) = free a := free_update (by rw [h]; exact e)
theorem free_draw (W : Wf key t) (i slot l keys) : free (t.drawn κ i slot none l keys).log.attempts = free t.log.attempts :=
  free_update (by rw [W.next_none]; rfl)
/-- A join gives a team to as many names as there are honest signers. -/
theorem free_join (W : Wf key t) {i slot x} (may : t.MayDraw i slot (some x)) (l keys) :
    free (t.drawn κ i slot (some x) l keys).log.attempts + #x.S.honest = free t.log.attempts := by
  obtain ⟨a, b, c⟩ := may.2.2 x rfl
  have inj : Injective fun l : Party G => (l, x.num l) := fun _ _ e => congrArg Prod.fst e
  have mem {m : Name G} : m ∈ x.S.honest.image (fun l => (l, x.num l)) ↔ m.1 ∈ x.S.honest ∧ m.2 = x.num m.1 :=
    ⟨fun h => by obtain ⟨l, hl, rfl⟩ := mem_image.1 h; exact ⟨hl, rfl⟩, fun h => mem_image.2 ⟨m.1, h.1, Prod.ext rfl h.2.symm⟩⟩
  have was {m : Name G} (h : m.1 ∈ x.S.honest ∧ m.2 = x.num m.1) : m = t.next i ∨ ∃ u, t.log.attempts m = some u ∧ u.team = none := by
    by_cases e : m.1 = (t.next i).1
    · exact .inl (Prod.ext e (by rw [h.2, e, b]))
    · obtain ⟨u, hu, -, z⟩ := c m.1 (mem_erase.2 ⟨e, h.1⟩)
      exact .inr ⟨u, by rwa [← h.2] at hu, z⟩
  have sub : x.S.honest.image (fun l => (l, x.num l)) ⊆ {n ∈ names G | (t.log.attempts n).bind (·.team) = none} := fun m hm => by
    rcases was (mem.1 hm) with rfl | ⟨u, hu, z⟩
    · exact mem_filter.2 ⟨W.next_mem may, by rw [W.next_none]; rfl⟩
    · exact mem_filter.2 ⟨(W.named m u hu).1, by rw [hu]; exact z⟩
  rw [free, free, ← card_sdiff_add_card_eq_card sub, card_image_of_injective _ inj]
  refine congrArg (card · + _) (Finset.ext fun m => ?_)
  simp only [mem_sdiff, mem_filter, mem, and_assoc, Shared.drawn, drawn_attempts, Option.mem_def, Option.some.injEq, exists_eq_left']
  refine and_congr_right fun _ => ?_
  by_cases h : m.1 ∈ x.S.honest ∧ m.2 = x.num m.1
  · simp only [h, and_self, if_true, not_true, and_false, iff_false]
    by_cases e : m = t.next i
    · subst e; simp
    · obtain ⟨u, hu, -⟩ := (was h).resolve_left e
      simp [update_of_ne e, hu]
  · have e : m ≠ t.next i := fun e => h (e ▸ ⟨a, b.symm⟩)
    simp [h, update_of_ne e]
theorem revealed_attempts (n u aim I k r o) : (t.revealed g n u aim I k r o).log.attempts = (t.shown n u k r).log.attempts := by
  unfold Shared.revealed
  rcases t.log.aims n u aim with _ | z
  · rfl
  · simp only [Option.elim_some]; split_ifs <;> rfl
/-- A reveal meets new inputs, or leaves the teams, the inputs and the table as they are. -/
theorem revealed_cases (n u aim I k r) : (∃ z, t.log.aims n u aim = some z ∧ (¬ ∃ j, asked z I k r j ∈ t.met) ∧
      ∀ o, t.revealed g n u aim I k r o = (t.shown n u k r).aimed z.1 z.2.1 z.2.2.1.mu I (asked z I k r) o.1 (chosen g z I k r o)) ∨
    ∃ old, ∀ o, t.revealed g n u aim I k r o = { t.shown n u k r with old := old } := by
  unfold Shared.revealed
  rcases t.log.aims n u aim with _ | z
  · exact .inr ⟨t.old, fun _ => rfl⟩
  · simp only [Option.elim_some]
    split_ifs with h
    exacts [.inr ⟨True, fun _ => rfl⟩, .inl ⟨z, rfl, h, fun _ => rfl⟩]
end RimeCapped.Levers.Any.Teams
