import Refine.StatelessKeygen.Proof.RestartRead
/-! # The bytes and parts that a party gathers -/
noncomputable section
namespace Refine.StatelessKeygen.Restart
open Common Rust Classical

theorem mem_needed {L : Listed} {j : ℕ} {x : ℕ × ℕ} :
    x ∈ needed L j ↔ (∃ h ∈ L, h.src = x.1) ∧ x.2 < 4 ∧ x.2 ≠ x.1 ∧ x.2 ≠ j := by
  obtain ⟨i, l⟩ := x
  simp only [needed, List.mem_flatMap, List.mem_map, mem_others, Prod.mk.injEq]
  exact ⟨fun ⟨h, m, _, g, a, b⟩ => by subst a b; exact ⟨⟨h, m, rfl⟩, g⟩, fun ⟨⟨h, m, a⟩, g⟩ => ⟨h, m, l, a ▸ g, a, rfl⟩⟩
theorem others_le {a : ℕ} (h : a < 4) (b : ℕ) : (others a b).length ≤ 3 := by
  simp only [others]
  interval_cases a <;> simp [List.range_succ, List.filter_cons] <;> split_ifs <;> simp
theorem shared_needed {L : Listed} {a b : ℕ} {x : ℕ × ℕ} (h : x ∈ shared L a b) : x ∈ needed L b := by
  simp only [shared, List.mem_flatMap, List.mem_map, mem_others, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨l, hl, g, ⟨m, ne⟩, rfl⟩ := h
  exact mem_needed.2 ⟨⟨g, m, rfl⟩, hl.1, ne.symm, hl.2.2⟩

variable (E : Setting)
/-- Each held value stands at a needed place, has 32 bytes and meets the listed entry. -/
def True' (j : ℕ) (L : Listed) (b : Held) : Prop :=
  ∀ i l, ∀ y ∈ b i l, (i, l) ∈ needed L j ∧ y.length = 32 ∧ E.Meets L (i, l) y
def Wide (b : Held) : Prop := ∀ i l, ∀ y ∈ b i l, y.length = 32
def PartsFit (j : ℕ) (s : Parts) : Prop := ∀ i, ∀ x ∈ s i, i ∈ others j j ∧ x.draw < 4 ∧ x.p.length = 32
variable {E}
theorem PartsFit.keep {j s i x} (h : PartsFit j s) (g : i ∈ others j j ∧ x.draw < 4 ∧ x.p.length = 32) :
    PartsFit j (s.keep i x) := fun k y e => by
  unfold Parts.keep at e
  split_ifs at e
  · by_cases c : k = i
    · subst c; rw [Function.update_self] at e; cases e; exact g
    · rw [Function.update_of_ne c] at e; exact h k y e
  · exact h k y e
theorem opened {σ j d h x b} (e : E.openDeal σ j d h x = some b) : h.src ∈ others j j ∧ h.draw < 4 := by
  unfold Setting.openDeal at e
  split_ifs at e with c
  exact ⟨mem_others.2 ⟨c.2.1.2.2.2.1, c.1.1, c.1.1⟩, c.2.1.1⟩
theorem fold_keeps {α β : Type} (P : β → Prop) (f : β → α → β) (l : List α) (h : ∀ b, ∀ a ∈ l, P b → P (f b a)) (b : β)
    (hb : P b) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons a l ih => exact ih (fun b c m => h b c (by simp [m])) _ (h b a (by simp) hb)
theorem gathered (σ j d L deals fs) {prior : List Held} (hp : ∀ b ∈ prior, Wide b) :
    True' E j L (E.gather σ j d L deals fs prior).held ∧ PartsFit j (E.gather σ j d L deals fs prior).parts := by
  refine fold_keeps (fun f : Found => True' E j L f.held ∧ PartsFit j f.parts) _ _ (fun f w _ h => ?_) _
    (fold_keeps (fun f : Found => True' E j L f.held ∧ PartsFit j f.parts) _ _ (fun f x _ h => ?_) _
      ⟨fold_keeps (True' E j L) _ _ (fun b q m h i l y e => ?_) _ fun i l y e => ?_, nofun⟩)
  · unfold Setting.takeForward
    split
    · exact h
    · split_ifs with c
      · refine ⟨fun i l y e => ?_, h.2⟩
        rcases putAll_some e with g | ⟨z, hz, g, rfl⟩
        · exact h.1 i l y g
        · have := (zip_mem hz).2
          exact g ▸ ⟨shared_needed (zip_mem hz).1, block_length (by rw [c.1]; omega), c.2 z hz⟩
      · exact h
  · unfold Setting.takeDeal
    split
    · exact h
    rename_i b e
    have n : PartsFit j (if b.length = 96 then { f with parts := f.parts.keep x.1.src ⟨x.1.draw, b.drop 64⟩ } else f).parts := by
      split_ifs with c
      exacts [h.2.keep ⟨(opened e).1, (opened e).2, by simp [c]⟩, h.2]
    dsimp only
    by_cases u : Under L x.1
    · rw [if_neg (not_not.2 u)]
      by_cases t : E.TrueDeal x.1 j b
      · rw [if_pos t]
        refine ⟨fun i l y e' => ?_, n⟩
        rcases putAll_some e' with g | ⟨⟨z, k⟩, hz, g, rfl⟩
        · exact h.1 i l y g
        · obtain ⟨g', m, a, tb⟩ := u
          rw [List.zipIdx_map] at hz
          obtain ⟨⟨l', k'⟩, hy, q⟩ := List.mem_map.1 hz
          clear hz
          simp only [Prod.map, id, Prod.mk.injEq] at q g
          obtain ⟨rfl, rfl⟩ := q
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj g
          have lt : k' < 3 := (zip_mem hy).2.trans_le (others_le (mem_others.1 (opened e).1).1 j)
          exact ⟨mem_needed.2 ⟨⟨g', m, a⟩, mem_others.1 (zip_mem hy).1⟩, block_length (by rw [t.1]; omega),
            g', m, a, by rw [tb]; exact t.2 _ hy⟩
      · rw [if_neg t]; exact h
    · rw [if_pos u]
      refine ⟨?_, n⟩
      split_ifs <;> exact h.1
  · unfold Setting.earlier at e
    cases c : b i l with
    | some z => rw [c] at e; cases e; exact h i l _ c
    | none =>
      rw [c, Option.none_or] at e
      split_ifs at e with g
      · obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
        exact ⟨g, hp q m i l y e1, by simpa using e2⟩
      · cases e
  · unfold Setting.ownBytes at e
    split_ifs at e with c <;> cases e
    obtain ⟨rfl, a, b, h, m, g⟩ := c
    exact ⟨mem_needed.2 ⟨⟨h, m, g.1⟩, a, b, b⟩, by simp [Calls.contribution, Calls.key, Mldsa.read], h, m, g⟩
/-- The list is valid, and the bytes are all that it needs. -/
def Full (E : Setting) (j : ℕ) (L : Listed) (b : Held) : Prop :=
  E.ValidList L ∧ HeldAt j L b ∧ ∀ x ∈ needed L j, ∃ y ∈ b x.1 x.2, E.Meets L x y
theorem Full.wide {j L b} (h : Full E j L b) : Wide b := fun i l => (h.2.1.2 i l).2
theorem full_of {j L} {f : Found} (v : E.ValidList L) (w : L.Whole) (t : True' E j L f.held) (s : f.stop L j = none) :
    Full E j L f.held := by
  have n : ∀ x ∈ needed L j, ∃ y, f.held x.1 x.2 = some y := fun x m => by
    unfold Found.stop at s
    have := (Option.or_eq_none_iff.1 s).2
    split_ifs at this with c
    exact Option.ne_none_iff_exists'.1 (by simpa using List.filter_eq_nil_iff.1 c x m)
  exact ⟨v, ⟨w, fun i l => ⟨⟨fun g => let ⟨y, e⟩ := Option.isSome_iff_exists.1 g; (t i l y e).1,
    fun m => Option.isSome_iff_exists.2 (n _ m)⟩, fun y e => (t i l y e).2.1⟩⟩,
    fun x m => let ⟨y, e⟩ := n x m; ⟨y, e, (t _ _ y e).2.2⟩⟩

end Refine.StatelessKeygen.Restart
