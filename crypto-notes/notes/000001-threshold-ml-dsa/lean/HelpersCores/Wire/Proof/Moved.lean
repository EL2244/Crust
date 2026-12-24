import HelpersCores.Wire.Statement.Layer
/-! # What a call that fits changes in the layer with no key -/
set_option linter.unusedSectionVars false
noncomputable section
namespace HelpersCores.Wire
open Classical Finset Function Common Shape
variable {Id U ρ Λ K : Type} [AddCommGroup U] [LinearOrder Id] [Fintype Id] [Fintype U] {S : Shape Id U ρ Λ} {μ : PMF K} {ε : ℝ}
  {t t' : Shown Id U ρ Λ × Inputs Id U ρ Λ K}

variable (t t') in
/-- Each entry stays, or it is new and meets its predicate. -/
structure Moved (R : ρ → (K → U) → Prop) (M : Λ → Id → (K → U) → Prop) (P : ρ → Id → Prop) (E : ρ → Option U → Prop) : Prop where
  rows : ∀ r, (t'.1.rows r = t.1.rows r ∧ t'.2.rows r = t.2.rows r) ∨ (t.1.rows r = none ∧ R r (t'.2.rows r)) := by exact fun _ => .inl ⟨rfl, rfl⟩
  sent : ∀ l j, (t'.1.sent l j = t.1.sent l j ∧ (t.1.sent l j ≠ none → t'.2.sent l j = t.2.sent l j)) ∨ (t.1.sent l j = none ∧ M l j (t'.2.sent l j)) := by
    exact fun _ _ => .inl ⟨rfl, fun _ => rfl⟩
  parts : ∀ r j, t'.1.parts r j = t.1.parts r j ∨ (t.1.parts r j = none ∧ P r j) := by exact fun _ _ => .inl rfl
  seeds : ∀ r, t'.1.seeds r = t.1.seeds r ∨ (t.1.seeds r = none ∧ ∃ o, t'.1.seeds r = some o ∧ E r o) := by exact fun _ => .inl rfl
theorem Moved.row {R M P E} (h : Moved t t' R M P E) {r} (e : t.1.rows r ≠ none) : t'.1.rows r ≠ none := (h.rows r).elim (·.1.trans_ne e) (absurd ·.1 e)
theorem Moved.send {R M P E} (h : Moved t t' R M P E) {l j} (e : t.1.sent l j ≠ none) : t'.1.sent l j ≠ none := (h.sent l j).elim (·.1.trans_ne e) (absurd ·.1 e)
theorem Moved.seed {R M P E} (h : Moved t t' R M P E) {r o} (e : t.1.seeds r = some o) : t'.1.seeds r = some o :=
  (h.seeds r).elim (·.trans e) fun u => absurd (u.1.symm.trans e) nofun
theorem two {α β γ : Type} [DecidableEq α] [DecidableEq β] (f : α → β → γ) (a b v a' b') : update f a (update (f a) b v) a' b' = if a' = a ∧ b' = b then v else f a' b' := by
  by_cases e : a' = a <;> simp [e, update_apply]

theorem moved_row {r y o} (h : o ∈ (S.late μ ε (.row r y) t).support) :
    Moved t o.2 (fun r' y' => r' = r ∧ y' = y) (fun _ _ _ => False) (fun _ _ => False) (fun _ _ => False) ∧ o.2.1.rows r ≠ none := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  simp only [sim, note] at hu ⊢
  cases e : t.1.rows r with
  | some v => rw [e, Option.elim_some, PMF.mem_support_pure_iff] at hu; subst hu; exact ⟨by simp only [reduceCtorEq, if_false]; exact {}, by simp [e]⟩
  | none =>
    rw [e] at hu
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    refine ⟨{ rows := fun r' => ?_, sent := fun _ _ => .inl ⟨rfl, fun _ => by simp⟩ }, by simp⟩
    by_cases z : r' = r <;> simp [z, e]
theorem moved_send {j l x T o} (fit : S.Fits μ ε t.1 t.2 (.send j l x T)) (h : o ∈ (S.late μ ε (.send j l x T) t).support) :
    Moved t o.2 (fun _ _ => False) (fun l' j' x' => l' = l ∧ j' = j ∧ x' = x) (fun _ _ => False)
      fun r v => r ∈ S.lead l ∧ (∀ i ∈ S.members l, o.2.1.sent l i ≠ none) ∧ (v ≠ none → T ≠ none) ∧ (T ≠ none → v ≠ none) := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have rows (r) : (note t.1 t.2 (.send j l x T)).rows r = t.2.rows r := by rw [note]; split_ifs <;> rfl
  have old (l' j') (e : t.1.sent l' j' ≠ none) : (note t.1 t.2 (.send j l x T)).sent l' j' = t.2.sent l' j' := by
    rw [note]; split_ifs with z
    exacts [(two ..).trans (if_neg (c := l' = l ∧ j' = j) (by rintro ⟨rfl, rfl⟩; exact e z)), rfl]
  simp only [sim] at hu
  split_ifs at hu with c last
  · rw [(PMF.mem_support_pure_iff _ _).1 hu]; exact { rows := fun r => .inl ⟨rfl, rows r⟩, sent := fun l' j' => .inl ⟨rfl, old l' j'⟩ }
  all_goals
    obtain ⟨hj, new⟩ : j ∈ S.members l ∧ t.1.sent l j = none := by simpa using c
    have sent (v l' j') : (update t.1.sent l (update (t.1.sent l) j (some v)) l' j' = t.1.sent l' j' ∧
        (t.1.sent l' j' ≠ none → (note t.1 t.2 (.send j l x T)).sent l' j' = t.2.sent l' j')) ∨
        (t.1.sent l' j' = none ∧ l' = l ∧ j' = j ∧ (note t.1 t.2 (.send j l x T)).sent l' j' = x) := by
      by_cases z : l' = l ∧ j' = j
      · obtain ⟨rfl, rfl⟩ := z; exact .inr ⟨new, rfl, rfl, by simp [note, new]⟩
      · exact .inl ⟨(two ..).trans (if_neg z), old l' j'⟩
  · cases e : S.lead l with
    | none =>
      rw [e, Option.elim_none, PMF.mem_support_pure_iff] at hu; subst hu
      exact { rows := fun r => .inl ⟨rfl, rows r⟩, sent := sent _ }
    | some r =>
      rw [e] at hu
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
      refine { rows := fun r => .inl ⟨rfl, rows r⟩, sent := sent _, seeds := fun r' => ?_ }
      by_cases z : r' = r
      · subst z
        refine .inr ⟨(fit hj new last).2.1 _ e, T.map (v + S.known t.1 l j - ·), update_self r' _ t.1.seeds, rfl, fun i hi => ?_, by cases T <;> simp⟩
        by_cases w : i = j
        · simp [w]
        · simpa [w] using last i (mem_erase.2 ⟨w, hi⟩)
      · exact .inl (update_of_ne z ..)
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    exact { rows := fun r => .inl ⟨rfl, rows r⟩, sent := sent _ }
theorem moved_part {r j T o} (h : o ∈ (S.late μ ε (.part r j T) t).support) :
    Moved t o.2 (fun _ _ => False) (fun _ _ _ => False) (fun r' j' => r' = r ∧ j' = j) fun r' v => r' = r ∧ v ≠ none := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  simp only [sim] at hu
  by_cases c : j ∉ S.holders r ∨ t.1.parts r j ≠ none
  · rw [if_pos c, PMF.mem_support_pure_iff] at hu; subst hu; exact {}
  have new : t.1.parts r j = none := by simpa using (not_or.1 c).2
  have parts (v r' j') : update t.1.parts r (update (t.1.parts r) j (some v)) r' j' = t.1.parts r' j' ∨ (t.1.parts r' j' = none ∧ r' = r ∧ j' = j) := by
    by_cases z : r' = r ∧ j' = j
    · exact .inr ⟨z.1 ▸ z.2 ▸ new, z⟩
    · exact .inl ((two ..).trans (if_neg z))
  rw [if_neg c] at hu
  split_ifs at hu
  · cases e : t.1.seeds r with
    | some v => rw [e, Option.elim_some, PMF.mem_support_pure_iff] at hu; subst hu; exact { parts := parts _ }
    | none =>
      rw [e] at hu
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
      refine { parts := parts _, seeds := fun r' => ?_ }
      by_cases z : r' = r
      · subst z; exact .inr ⟨e, _, update_self r' _ t.1.seeds, rfl, nofun⟩
      · exact .inl (update_of_ne z ..)
  · rw [PMF.mem_support_pure_iff] at hu; subst hu; exact { parts := parts _ }
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu; exact { parts := parts _ }
theorem moved_peek {r γ o} (h : o ∈ (S.late μ ε (.peek r γ) t).support) :
    Moved t o.2 (fun _ _ => False) (fun _ _ _ => False) (fun _ _ => False) (fun _ _ => False) ∧ (o.1 → ∃ v, o.2.1.seeds r = some (some v)) := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  rw [sim, PMF.mem_support_pure_iff] at hu; subst hu
  exact ⟨{}, fun ⟨v, e, _⟩ => ⟨v, e⟩⟩
end HelpersCores.Wire
