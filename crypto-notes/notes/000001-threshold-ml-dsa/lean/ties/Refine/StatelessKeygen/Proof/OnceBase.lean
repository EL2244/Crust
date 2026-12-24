import Refine.StatelessKeygen.Statement.Once
/-! # What stays: the relation, and the writes of parts, signatures and sets -/
noncomputable section
namespace Refine.StatelessKeygen.Once
open Common Rust Classical
open nunatak_stateless (Abort)

theorem refl (p : Party) : Stays p p :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, List.prefix_rfl, fun _ x h => ⟨x, h, .inl rfl⟩, fun _ h => h, fun _ h => h,
    fun l h => ⟨l, h, rfl, List.prefix_rfl, id, fun _ _ _ h => h⟩, fun f h => ⟨f, h, rfl⟩⟩
theorem trans {p q r : Party} (a : Stays p q) (b : Stays q r) : Stays p r where
  head := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := a.head
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := b.head
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩
  named := a.named.trans b.named
  parts j x h := by
    obtain ⟨y, hy, e⟩ := a.parts j x h
    obtain ⟨z, hz, g⟩ := b.parts j y hy
    refine ⟨z, hz, ?_⟩
    rcases e with rfl | e
    · exact g
    · rcases g with rfl | g
      exacts [.inr e, .inr (e.trans g)]
  mark m h := b.mark m (a.mark m h)
  commits m h := b.commits m (a.commits m h)
  last l h := by
    obtain ⟨y, hy, e1, e2, e3, e4⟩ := a.last l h
    obtain ⟨z, hz, g1, g2, g3, g4⟩ := b.last y hy
    exact ⟨z, hz, g1.trans e1, e2.trans g2, g3 ∘ e3, fun W g x h => g4 W g x (e4 W g x h)⟩
  final f h := by
    obtain ⟨y, hy, e⟩ := a.final f h
    obtain ⟨z, hz, g⟩ := b.final y hy
    exact ⟨z, hz, g.trans e⟩

theorem fold_rel {α β : Type} (R : β → β → Prop) (hr : ∀ b, R b b) (ht : ∀ a b c, R a b → R b c → R a c)
    (f : β → α → β) (hf : ∀ b a, R b (f b a)) (l : List α) (b : β) : R b (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hr b
  | cons a l ih => exact ht _ _ _ (hf b a) (ih _)

/-- Parts give way only to higher draws. -/
def Higher (s t : Parts) : Prop := ∀ j, ∀ x ∈ s j, ∃ y ∈ t j, y = x ∨ x.draw < y.draw
theorem Higher.refl (s : Parts) : Higher s s := fun _ x h => ⟨x, h, .inl rfl⟩
theorem Higher.trans (s t u : Parts) (a : Higher s t) (b : Higher t u) : Higher s u := fun j x h => by
  obtain ⟨y, hy, e⟩ := a j x h
  obtain ⟨z, hz, g⟩ := b j y hy
  refine ⟨z, hz, ?_⟩
  rcases e with rfl | e
  · exact g
  · rcases g with rfl | g
    exacts [.inr e, .inr (e.trans g)]
theorem keep_higher (s : Parts) (i : ℕ) (x : Part) : Higher s (s.keep i x) := fun j y h => by
  unfold Parts.keep
  split_ifs with c
  · by_cases e : j = i
    · subst e; exact ⟨x, by simp, .inr (c y h)⟩
    · exact ⟨y, by rw [Function.update_of_ne e]; exact h, .inl rfl⟩
  · exact ⟨y, h, .inl rfl⟩
theorem stays_parts (p : Party) (t : Parts) (h : Higher p.disk.parts t) : Stays p { p with disk.parts := t } :=
  { refl p with parts := h }
theorem stays_keep (p : Party) (noted : Parts) : Stays p (p.keep noted) :=
  stays_parts p _ (fold_rel Higher Higher.refl Higher.trans _ (fun s i => by
    cases noted i
    exacts [Higher.refl s, keep_higher s i _]) _ _)
theorem stays_view (p : Party) (v : Option View) : Stays p { p with view := v } := { refl p with }
theorem mem_or {α : Type} {a b : Option α} {x : α} (h : x ∈ a) : x ∈ a.or b := by
  cases a <;> simp_all
theorem stays_commits (p : Party) (m) : Stays p { p with disk.commits := p.disk.commits.or m } :=
  { refl p with commits := fun _ h => mem_or h }

variable (E : Setting)
theorem finals_prefix (body : Bytes) (held shown : Sigs) : held <+: E.addFinals body held shown :=
  fold_rel (· <+: ·) (fun _ => List.prefix_rfl) (fun _ _ _ => List.IsPrefix.trans) _ (fun s x => by
    split_ifs
    exacts [List.prefix_append .., List.prefix_rfl]) _ _
/-- Held sets stay. -/
def More (s t : Sets) : Prop := ∀ W g, ∀ x ∈ s W g, x ∈ t W g
theorem More.refl (s : Sets) : More s s := fun _ _ _ h => h
theorem More.trans (s t u : Sets) (a : More s t) (b : More t u) : More s u := fun W g x h => b W g x (a W g x h)
theorem put_more {s : Sets} {W g : ℕ} (h : s W g = none) (x) : More s (s.put W g x) := fun w i y hy => by
  unfold Sets.put
  split_ifs with c
  · obtain ⟨rfl, rfl⟩ := c; simp [h] at hy
  · exact hy
theorem takeSet_more (d f W g s x) : More s (E.takeSet d f W g s x) := by
  unfold Setting.takeSet
  split
  · split_ifs with c
    exacts [put_more c.2.2.2.1 _, More.refl s]
  · exact More.refl s
theorem takeHash_more (d f W g o s x) : More s (E.takeHash d f W g o s x) := by
  unfold Setting.takeHash
  split
  · split_ifs with c
    exacts [put_more c.2.2.2.1 _, More.refl s]
  · exact More.refl s
theorem takeTags_more (d f given s) : More s (E.takeTags d f given s) :=
  fold_rel More More.refl More.trans _ (fun _ _ => More.trans _ _ _
    (fold_rel More More.refl More.trans _ (fun _ _ => More.trans _ _ _ (takeSet_more E _ _ _ _ _ _) (takeSet_more E _ _ _ _ _ _)) _ _)
    (fold_rel More More.refl More.trans _ (fun _ _ => More.trans _ _ _ (takeHash_more E _ _ _ _ _ _ _) (takeHash_more E _ _ _ _ _ _ _)) _ _)) _ _
theorem serve_same {p q : Party} {h : Hello} (e : E.serve p h = some q) : q = { p with served := q.served } := by
  unfold Setting.serve at e
  split_ifs at e <;> cases e <;> rfl
theorem stays_served (p : Party) (s) : Stays p { p with served := s } := { refl p with }

end Refine.StatelessKeygen.Once
