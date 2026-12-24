import MoulinCores.Proof.Wire.FirstBoard.Screens.Split

/-! # A kit has one last Open and one last Answer -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Screen
open Common Common.KeyOnly SeedEngine Finset Function Classical MoulinCores.Wire.Locks
open scoped ENNReal
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party)
attribute [-instance] instDecidableEqSum

structure Rec (B : Record R) (M : Notes R) : Prop where
  opened : ∀ a v i, i ∈ M.who (.open a v) → B.opened v.kit i ≠ none
  sent : ∀ κ i a v, B.opened κ i = some (a, v) → i ∈ M.who (.open a v)
  answered : ∀ a v e i, i ∈ M.who (.answer a v e) → i ∈ M.who (.open a v) ∧ (v.kit, i) ∈ B.answered
  kit : ∀ a v J, B.jobs (.open a v) = some J → J.kit = v.kit
/-- What the tables hold of screens and factors. -/
structure Tied (B : Record R) (M : Notes R) (T T' : Tab (V R)) : Prop where
  screen : ∀ κ, T (.inl (.inr (.screen κ))) ≠ none → ∃ J, B.lots (.kit κ) = some J ∧ ∀ i ∈ crowd C J, B.opened κ i ≠ none
  factor : ∀ κ, T (.inl (.inr (.factor κ))) ≠ none → ∃ J, B.lots (.kit κ) = some J ∧ ∀ i ∈ crowd C J, (κ, i) ∈ B.answered
  value : ∀ a v J, B.jobs (.open a v) = some J → crowd C J ⊆ M.who (.open a v) → ∃ x, ∃ b : Twin R,
    Gives (ν R) (sums panel C C' J) x T ∧ Gives (ν R) (sums panel C C' J) x T' ∧ T' (.inl (.inr (.blind₁ J.kit.1))) = some b.1 ∧
    T' (.inl (.inr (.blind₂ J.kit.1))) = some b.2 ∧
    T (.inl (.inr (.screen J.kit))) = some (b * gaps J v - M.opening panel C C' J.crew J.named x a v)
/-- All cells but screens and factors. -/
def Most (z : Z R) : Prop := ∀ κ, z ≠ .inl (.inr (.screen κ)) ∧ z ≠ .inl (.inr (.factor κ))
theorem plain_most (z : Z R) (h : Plain z) : Most z := fun κ => ⟨by rintro rfl; exact h, by rintro rfl; exact h⟩
/-- A step that leaves all Opens as they are. -/
structure Same (B B' : Record R) (M M' : Notes R) : Prop where
  who : ∀ a v, M'.who (.open a v) = M.who (.open a v)
  sent : ∀ a v, M'.sent (.open a v) = M.sent (.open a v)
  jobs : ∀ a v, B'.jobs (.open a v) = B.jobs (.open a v)
  opened : B'.opened = B.opened
  answered : B.answered ⊆ B'.answered
  lots : ∀ y J, B.lots y = some J → B'.lots y = some J
variable {panel C C'} {B B' : Record R} {M M' : Notes R} {T T' U U' : Tab (V R)}
theorem Tied.grow (h : Tied panel C C' B M T T') (m : Moved Most T U U') (g : Grows T' U') : Tied panel C C' B M U U' := by
  refine ⟨fun κ e => h.screen κ (m.off _ (fun k => (k κ).1 rfl) ▸ e), fun κ e => h.factor κ (m.off _ (fun k => (k κ).2 rfl) ▸ e), fun a v J e s => ?_⟩
  obtain ⟨x, b, h₁, h₂, h₃, h₄, h₅⟩ := h.value a v J e s
  exact ⟨x, b, h₁.grow m.grows, h₂.grow g, g _ _ h₃, g _ _ h₄, m.grows _ _ h₅⟩
theorem Tied.same (h : Tied panel C C' B M T T') (s : Same B B' M M') : Tied panel C C' B' M' T T' := by
  refine ⟨fun κ e => ?_, fun κ e => ?_, fun a v J e k => ?_⟩
  · obtain ⟨J, a, b⟩ := h.screen κ e
    exact ⟨J, s.lots _ _ a, s.opened ▸ b⟩
  · obtain ⟨J, a, b⟩ := h.factor κ e
    exact ⟨J, s.lots _ _ a, fun i hi => s.answered (b i hi)⟩
  · simpa only [Notes.opening, s.sent] using h.value a v J (s.jobs a v ▸ e) (s.who a v ▸ k)
theorem Rec.same (h : Rec B M) (s : Same B B' M M')
    (w : ∀ a v e, ∀ i ∈ M'.who (.answer a v e), i ∈ M.who (.answer a v e) ∨ i ∈ M.who (.open a v) ∧ (v.kit, i) ∈ B'.answered) : Rec B' M' := by
  refine ⟨fun a v i e => s.opened ▸ h.opened a v i (s.who a v ▸ e), fun κ i a v e => s.who a v ▸ h.sent κ i a v (s.opened ▸ e),
    fun a v e i k => ?_, fun a v J e => h.kit a v J (s.jobs a v ▸ e)⟩
  rw [s.who]
  exact (w a v e i k).elim (fun k => ⟨(h.answered a v e i k).1, s.answered (h.answered a v e i k).2⟩) id
theorem read_lots (J : Job R) (ys : List Lot) (y J') (e : B.lots y = some J') : (B.read J ys).lots y = some J' := by
  simp only [Record.read, e, Option.getD_some, ite_self]
theorem read_crowd {J : Job R} {ys : List Lot} {κ} (f : B.Fits J (.kit κ)) (m : .kit κ ∈ ys) :
    ∃ J', (B.read J ys).lots (.kit κ) = some J' ∧ crowd C J' = crowd C J := by
  refine ⟨(B.lots (.kit κ)).getD J, if_pos m, ?_⟩
  rcases e : B.lots (.kit κ) with _ | J'
  · rfl
  · simp only [crowd, Option.getD_some, (f J' e).1]
theorem noted_who {j l y l'} (h : l' ≠ l) : (noted M j l y).who l' = M.who l' := update_of_ne h _ _
theorem note_jobs {j a v J y} (l) : (B.note (.send j (.open a v) J) y).jobs l = update B.jobs (.open a v) (some J) l := rfl
theorem same_noted {j l J y} (hl : ∀ a v, l ≠ .open a v) : Same B (B.note (.send j l J) y) M (noted M j l y) := by
  have a (a v) : (noted M j l y).who (.open a v) = M.who (.open a v) := update_of_ne (hl a v).symm _ _
  have b (a v) : (noted M j l y).sent (.open a v) = M.sent (.open a v) := update_of_ne (hl a v).symm _ _
  have c (a v) : update B.jobs l (some J) (.open a v) = B.jobs (.open a v) := update_of_ne (hl a v).symm _ _
  have d := read_lots (B := B) J (Record.lotsOf J l)
  cases l with
  | top _ _ => exact ⟨a, b, c, rfl, subset_rfl, d⟩
  | stage _ s _ =>
    simp only [Record.note]
    split_ifs <;> exact ⟨a, b, c, rfl, subset_rfl, d⟩
  | «open» a' v => exact (hl a' v rfl).elim
  | answer _ _ _ => exact ⟨a, b, c, rfl, Set.subset_insert _ _, d⟩
theorem same_note {j l J y y'} (hl : ∀ a v, l ≠ .open a v) : Same B (B.note (.send j l J) y') M (noted M j l y) := by
  have : B.note (.send j l J) y' = B.note (.send j l J) y := by cases l <;> rfl
  rw [this]; exact same_noted hl
theorem other_keeps {op : Op R} {inn : Inn R} {x} (h : Other x) (B : Board R) (T : Tab (V R)) :
    ∀ r ∈ (lawWith (ro (ν R)) (gen panel C C' op inn x B) T).support,
      Same B.1 r.1.2.1 B.2.1 r.1.2.2.1 ∧ ∀ a v e, r.1.2.2.1.who (.answer a v e) = B.2.1.who (.answer a v e) := by
  obtain ⟨B, M, kept⟩ := B
  have z : Same B B M M := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, subset_rfl, fun _ _ e => e⟩
  intro r hr
  rcases x with _ | x
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨z, fun _ _ _ => rfl⟩
  simp only [gen, side] at hr
  split_ifs at hr
  swap
  · rw [mem_lawWith_pure.1 hr]; exact ⟨z, fun _ _ _ => rfl⟩
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  rcases x with _ | _ | ⟨j, l, J⟩ | _ | _
  · rw [mem_lawWith_pure.1 hy]
    exact ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, subset_rfl, fun _ _ e => e⟩, fun _ _ _ => rfl⟩
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy; exact ⟨z, fun _ _ _ => rfl⟩
  · cases l
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy
      exact ⟨same_noted (l := .top ..) (by simp), fun _ _ _ => noted_who (l := .top ..) (by simp)⟩
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy
      exact ⟨same_noted (l := .stage ..) (by simp), fun _ _ _ => noted_who (l := .stage ..) (by simp)⟩
    all_goals exact h.elim
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy
    exact ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, subset_rfl, read_lots (B := B) _ _⟩, fun _ _ _ => rfl⟩
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy
    exact ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, subset_rfl, fun _ _ e => e⟩, fun _ _ _ => rfl⟩

/-! ## Open -/
section Open
variable {j : p.Party} {a : Name} {v : View} {J : Job R} (ok : B.Allows panel C M.who (.send j (.open a v) J)) (y : Twin R)
include ok
theorem Rec.opens (h : Rec B M) : Rec (B.note (.send j (.open a v) J) y) (noted M j (.open a v) y) := by
  have w (a' v' i) : i ∈ (noted M j (.open a v) y).who (.open a' v') ↔ i ∈ M.who (.open a' v') ∨ i = j ∧ a' = a ∧ v' = v := by
    by_cases e : Label.open (R := R) a' v' = .open a v
    · cases e; simp [noted, or_comm]
    · simp only [noted, update_of_ne e]
      exact ⟨.inl, fun k => k.elim id fun k => (e (by rw [k.2.1, k.2.2])).elim⟩
  have o (κ i) : (B.note (.send j (.open a v) J) y).opened κ i = if κ = v.kit ∧ i = j then some (a, v) else B.opened κ i := by
    simp only [Record.note]
    by_cases e : κ = v.kit
    · subst e; by_cases e' : i = j <;> simp [e']
    · simp [e]
  refine ⟨fun a' v' i k => ?_, fun κ i a' v' k => ?_, fun a' v' e i k => ?_, fun a' v' J' k => ?_⟩
  · rw [o]; split_ifs with c
    · simp
    · exact h.opened a' v' i (((w ..).1 k).resolve_right fun k => c ⟨by rw [k.2.2], k.1⟩)
  · rw [o] at k; split_ifs at k with c
    · cases k; exact (w ..).2 (.inr ⟨c.2, rfl, rfl⟩)
    · exact (w ..).2 (.inl (h.sent κ i a' v' k))
  · have := h.answered a' v' e i (by rwa [noted_who (by simp)] at k)
    exact ⟨(w ..).2 (.inl this.1), this.2⟩
  · by_cases e : Label.open (R := R) a' v' = .open a v
    · cases e; rw [note_jobs, update_self] at k; cases k; exact ok.2.2.2.2.2.1
    · exact h.kit a' v' J' (by rwa [note_jobs, update_of_ne e] at k)
theorem Tied.fresh (h : Tied panel C C' B M T T') : T (.inl (.inr (.screen J.kit))) = none := by
  by_contra e
  obtain ⟨J', a₁, a₂⟩ := h.screen _ e
  refine a₂ j ?_ (ok.2.2.2.2.2.1 ▸ ok.2.2.2.2.2.2.2)
  rw [crowd, ← (ok.2.2.2.2.1 (.kit J.kit) (by simp [Record.lotsOf]) J' a₁).1]; exact ok.1
/-- After a message of Open, if the screen of its kit is as it must be. -/
theorem Tied.opens (h : Tied panel C C' B M T T') (r : Rec B M) (g : Grows T U) (off : ∀ κ, U (.inl (.inr (.factor κ))) = T (.inl (.inr (.factor κ))))
    (off' : ∀ κ, U (.inl (.inr (.screen κ))) ≠ none → T (.inl (.inr (.screen κ))) ≠ none ∨ κ = J.kit ∧ Done C M J j (.open a v))
    (new : Done C M J j (.open a v) → ∃ x, ∃ b : Twin R, Gives (ν R) (sums panel C C' J) x U ∧ Gives (ν R) (sums panel C C' J) x T' ∧
      T' (.inl (.inr (.blind₁ J.kit.1))) = some b.1 ∧ T' (.inl (.inr (.blind₂ J.kit.1))) = some b.2 ∧ U (.inl (.inr (.screen J.kit))) =
        some (b * gaps J v - y - x.weigh v - rest panel C C' M J (.open a v) (p.signers J.crew) {j})) :
    Tied panel C C' (B.note (.send j (.open a v) J) y) (noted M j (.open a v) y) U T' := by
  have o (κ i) (e : B.opened κ i ≠ none) : (B.note (.send j (.open a v) J) y).opened κ i ≠ none := by
    simp only [Record.note]
    by_cases e₁ : κ = v.kit
    · subst e₁; by_cases e' : i = j <;> simp [e', e]
    · simp [e₁, e]
  refine ⟨fun κ e => ?_, fun κ e => ?_, fun a' v' J' e k => ?_⟩
  · rcases off' κ e with c | ⟨rfl, d⟩
    · obtain ⟨J', a₁, a₂⟩ := h.screen κ c
      exact ⟨J', read_lots (B := B) J (Record.lotsOf J (.open a v)) _ _ a₁, fun i hi => o _ _ (a₂ i hi)⟩
    · obtain ⟨J', a₁, a₂⟩ := read_crowd (C := C) (ok.2.2.2.2.1 (.kit J.kit) (by simp [Record.lotsOf])) (ys := Record.lotsOf J (.open a v))
        (by simp [Record.lotsOf])
      refine ⟨J', a₁, fun i hi => ?_⟩
      rw [ok.2.2.2.2.2.1]
      by_cases c : i = j
      · subst c; simp [Record.note]
      · exact o _ _ (r.opened a v i (d (mem_erase.2 ⟨c, a₂ ▸ hi⟩)))
  · obtain ⟨J', a₁, a₂⟩ := h.factor κ (off κ ▸ e)
    exact ⟨J', read_lots (B := B) J (Record.lotsOf J (.open a v)) _ _ a₁, a₂⟩
  · by_cases c : Label.open (R := R) a' v' = .open a v
    · cases c
      rw [note_jobs, update_self] at e; cases e
      have d : Done C M J j (.open a v) := subset_insert_iff.1 (by simpa only [noted, update_self] using k)
      obtain ⟨x, b, h₁, h₂, h₃, h₄, h₅⟩ := new d
      refine ⟨x, b, h₁, h₂, h₃, h₄, h₅.trans (congrArg some ?_)⟩
      have s : ∑ i ∈ p.signers J.crew \ C, (noted M j (.open a v) y).sent (.open a v) i =
          y + ∑ i ∈ (p.signers J.crew \ C) \ {j}, M.sent (.open a v) i := by
        simp only [noted, update_self]; exact sum_update_of_mem ok.1 _ _
      simp only [Notes.opening, rest, s]
      abel
    · obtain ⟨x, b, h₁, h₂, h₃, h₄, h₅⟩ := h.value a' v' J' (by rwa [note_jobs, update_of_ne c] at e) (by simpa only [noted, update_of_ne c] using k)
      refine ⟨x, b, h₁.grow g, h₂, h₃, h₄, (g _ _ h₅).trans ?_⟩
      simp only [Notes.opening, noted, update_of_ne c]
end Open

/-! ## Answer -/
section Answer
variable {j : p.Party} {a : Name} {v : View} {e : Twin R} {J : Job R} (ok : B.Allows panel C M.who (.send j (.answer a v e) J))
include ok
theorem Rec.answers (h : Rec B M) (y y' : Ans R) : Rec (B.note (.send j (.answer a v e) J) y') (noted M j (.answer a v e) y) := by
  refine h.same (same_note (by simp)) fun a' v' e' i k => ?_
  by_cases c : Label.answer a' v' e' = .answer a v e
  · cases c
    simp only [noted, update_self, mem_insert] at k
    rcases k with rfl | k
    exacts [.inr ⟨h.sent _ _ _ _ ok.2.2.2.2.2.1, Set.mem_insert _ _⟩, .inl k]
  · exact .inl (by simpa only [noted, update_of_ne c] using k)
theorem Rec.closed (h : Rec B M) (d : Done C M J j (.answer a v e)) : crowd C J ⊆ M.who (.open a v) := fun i hi => by
  by_cases c : i = j
  · subst c; exact h.sent _ _ _ _ ok.2.2.2.2.2.1
  · exact (h.answered a v e i (d (mem_erase.2 ⟨c, hi⟩))).1
theorem Tied.fresh' (h : Tied panel C C' B M T T') (r : Rec B M) : T (.inl (.inr (.factor J.kit))) = none := by
  by_contra k
  obtain ⟨J', a₁, a₂⟩ := h.factor _ k
  refine ok.2.2.2.2.2.2.2 (r.kit a v J ok.2.2.2.2.2.2.1 ▸ a₂ j ?_)
  rw [crowd, ← (ok.2.2.2.2.1 (.kit J.kit) (by simp [Record.lotsOf]) J' a₁).1]; exact ok.1
theorem Tied.answers (h : Tied panel C C' B M T T') (r : Rec B M) (d : Done C M J j (.answer a v e)) (f : p.Party → Twin R) (y y' : Ans R) :
    Tied panel C C' (B.note (.send j (.answer a v e) J) y') (noted M j (.answer a v e) y) (update T (.inl (.inr (.factor J.kit))) (some f)) T' := by
  have s := h.same (same_note (j := j) (l := .answer a v e) (J := J) (y := y) (y' := y') (by simp))
  have g : Grows T (update T (.inl (.inr (.factor J.kit))) (some f)) := grows_update fun w k => by rw [h.fresh' ok r] at k; cases k
  refine ⟨fun κ k => s.screen κ (by rwa [update_of_ne (by simp)] at k), fun κ k => ?_, fun a' v' J' k k' => ?_⟩
  · by_cases c : κ = J.kit
    · subst c
      obtain ⟨J', a₁, a₂⟩ := read_crowd (C := C) (ok.2.2.2.2.1 (.kit J.kit) (by simp [Record.lotsOf])) (ys := Record.lotsOf J (.answer a v e))
        (by simp [Record.lotsOf])
      refine ⟨J', a₁, fun i hi => ?_⟩
      rw [r.kit a v J ok.2.2.2.2.2.2.1]
      by_cases c : i = j
      · subst c; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (r.answered a v e i (d (mem_erase.2 ⟨c, a₂ ▸ hi⟩))).2
    · exact s.factor κ (by rwa [update_of_ne (by simpa using c)] at k)
  · obtain ⟨x, b, h₁, h₂, h₃, h₄, h₅⟩ := s.value a' v' J' k k'
    exact ⟨x, b, h₁.grow g, h₂, h₃, h₄, g _ _ h₅⟩
end Answer

end MoulinCores.Wire.First.Mid.Screen
