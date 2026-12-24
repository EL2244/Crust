import LargeTables.Proof.Many.Forms

/-! # Turns that call no engine, and results -/
noncomputable section
namespace LargeTables.Run.Many
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (i : Fin k) {α β : Type}

/-- A home that keeps salts and takes no new run or digest. -/
structure Calm (h h' : F.Home) : Prop where
  salts : h'.salts = h.salts
  runs : ∀ j n, h'.runs j n ≠ none → h.runs j n ≠ none
/-- Each digest that h' keeps is kept by h, or meets D. -/
def Keeps (D : F.Dg → Prop) (h h' : F.Home) : Prop := ∀ j, ∀ g ∈ kept (h'.stage j), g ∈ kept (h.stage j) ∨ D g
theorem leaves_bind {Q : Type} {R : Q → Type} {P : β → Prop} (x : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (x >>= f) := by
  induction x with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_map {Q : Type} {R : Q → Type} {P : β → Prop} (x : Prog Q R α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> x) :=
  leaves_bind x h
theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} (g : (c : Q) → Prog Q' R' (R c)) {x : Prog Q R α} (h : Leaves P x) :
    Leaves P (x.via g) := by
  induction x with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact leaves_bind _ fun a => ih a (h a)
theorem keeps_at {D} (h h₁ : F.Home) (j x) (e : h₁.stage = h.stage) (hx : ∀ g ∈ kept x, g ∈ kept (h.stage j) ∨ D g) : Keeps D h (h₁.at j x) := by
  intro a g hg
  by_cases ha : a = j
  · subst ha; simp only [Home.at, update_self] at hg; exact hx g hg
  · simp only [Home.at, update_of_ne ha, e] at hg; exact .inl hg
abbrev Mild (D : F.Dg → Prop) (h : F.Home) {γ : Type} (o : γ × F.Home) : Prop := Calm h o.2 ∧ Keeps D h o.2
theorem mild_same {D} (h : F.Home) {γ : Type} (a : γ) : Mild D h (a, h) := ⟨⟨rfl, fun _ _ e => e⟩, fun _ _ e => .inl e⟩
theorem list_mild {D} (h h₁ : F.Home) (c : Calm h h₁) (e : h₁.stage = h.stage) (j l o₁ o₂ y) (hl : l.first ∈ kept (h.stage j) ∨ D l.first) :
    Leaves (Mild D h) (h₁.list C j l o₁ o₂ y : Bare F _) :=
  leaves_bind _ fun _ => ⟨⟨c.1, c.2⟩, keeps_at h h₁ j _ e fun g hg => by cases hg; exact hl⟩
variable (M : Mat) (own : p.Party → PMF F.setting.Priv) (last : F.setting.Outs → p.Party → F.Entries) (h : F.Home)
theorem take_mild (j a y) : Leaves (Mild (fun _ => False) h) (turn C C' N (nil F) none M own last ν (.take j a y) h) := by
  simp only [turn]
  split
  · next l o₁ o₂ w e =>
    have k : l.first ∈ kept (h.stage j) := by rw [e]; rfl
    have c : Calm h h := ⟨rfl, fun _ _ e => e⟩
    refine leaves_bind _ fun t => ?_
    split_ifs
    · exact ⟨⟨rfl, c.2⟩, keeps_at h h j _ rfl nofun⟩
    · exact ⟨⟨rfl, c.2⟩, keeps_at h h j _ rfl nofun⟩
    · exact ⟨⟨rfl, c.2⟩, keeps_at h h j _ rfl fun g hg => by cases hg; exact .inl k⟩
    · exact list_mild C h { h with seeded := True } ⟨rfl, c.2⟩ rfl _ _ _ _ _ (.inl k)
    · exact ⟨⟨rfl, c.2⟩, keeps_at h h j _ rfl nofun⟩
    · exact list_mild C h h c rfl _ _ _ _ _ (.inl k)
    · exact ⟨⟨rfl, c.2⟩, keeps_at h h j (.stored (some l.first)) rfl fun g hg => by cases hg; exact .inl k⟩
  · exact mild_same ..
theorem move_mild (x) : Leaves (Mild (fun _ => False) h) (turn C C' N (nil F) none M own last ν (.move x) h) := by
  have k {γ δ : Type} (y : Bare F γ) (a : γ → δ) (d : γ → Wire.Desk F.rings) : Leaves (Mild (fun _ => False) h) ((fun r => (a r, { h with desk := d r })) <$> y) :=
    leaves_map _ fun _ => ⟨⟨rfl, fun _ _ e => e⟩, fun _ _ e => .inl e⟩
  rcases x with _ | _ | _ | _ | x
  iterate 4 exact k ..
  cases x <;> exact k ..
theorem after_mild (j n o r) : Leaves (Mild (fun g => ∃ a ∈ r, g = a.1) h) (after C N h j n o r) := by
  have c : Calm h h := ⟨rfl, fun _ _ e => e⟩
  unfold after
  split
  · exact list_mild C h h c rfl _ _ _ _ _ (.inr ⟨_, rfl, rfl⟩)
  · next e => exact leaves_bind _ fun _ => list_mild C h h c rfl _ _ _ _ _ (.inl (by rw [e]; rfl))
  · refine ⟨⟨rfl, fun a b e => ?_⟩, fun _ _ e => .inl e⟩
    simp only [Setting.put] at e
    by_cases ha : a = j
    · subst ha
      rw [update_self] at e
      by_cases hb : b = n
      · subst hb; simp at e
      · rwa [update_of_ne hb] at e
    · rwa [update_of_ne ha] at e
  · exact mild_same ..

variable {X i}
theorem Below.leaves {A : Type} {x : PU F k α} {P : α → Prop} (hx : Leaves P x) {f : α → A × F.Homes k × F.setting.Func} {g : α → A × Right F k}
    (e : ∀ a, P a → (f a).1 = (g a).1 ∧ Rel X i (f a).2 (g a).2) : Below X i (f <$> x) (g <$> x) := fun K K' b T => by
  rw [bind_map_left, bind_map_left]
  refine val_mono x T fun r hr => ?_
  obtain ⟨e₁, e₂⟩ := e r.1 (lawWith_leaves hx T r hr)
  have := b (f r.1).1 _ _ e₂ r.2
  rwa [Prod.mk.eta, e₁, Prod.mk.eta] at this
/-- The state after a move in run r. -/
def setHome (s : F.Homes k) (r : Fin k) (h : F.Home) : F.Homes k := { s with home := update s.home r h, salts := h.salts }
variable {l : F.Homes k × F.setting.Func} {u : Right F k}
theorem inv_home (I : Inv X l.1 l.2) (r : Fin k) {h' : F.Home} (m : Calm { l.1.home r with salts := l.1.salts } h')
    (e : Keeps (Owned l.1 l.2 r) (l.1.home r) h') : Inv X (setHome l.1 r h') l.2 := by
  have s : h'.salts = l.1.salts := m.1
  refine { I with count := I.count.trans s.symm, joined := fun j n rid e => by simpa only [setHome, s] using I.joined j n rid e, runs := ?_, stage := ?_ }
  · intro a j n x
    by_cases ha : a = r
    · subst ha; simp only [setHome, update_self] at x; exact I.runs a j n (m.2 j n x)
    · simp only [setHome, update_of_ne ha] at x; exact I.runs a j n x
  · intro a j g x
    by_cases ha : a = r
    · subst ha; simp only [setHome, update_self] at x; exact (e j g x).elim (I.stage a j g) id
    · simp only [setHome, update_of_ne ha] at x; exact I.stage a j g x
theorem rel_other (R : Rel X i l u) {r : Fin k} (hr : r ≠ i) {h' : F.Home} (m : Calm { l.1.home r with salts := l.1.salts } h')
    (e : Keeps (Owned l.1 l.2 r) (l.1.home r) h') : Rel X i (setHome l.1 r h', l.2) ((setHome u.1.1 r h', u.1.2), u.2) := by
  have s : h'.salts = l.1.salts := m.1
  refine ⟨inv_home R.inv r m e, fun a ha => ?_, rfl, R.ready, R.owner, ?_, { R.copy with }, { R.part with }⟩
  · simp only [setHome, update_apply, R.homes a ha]
  · simp only [setHome, update_of_ne hr.symm, s, R.home]
theorem rel_own (R : Rel X i l u) {h' : F.Home} (m : Calm { l.1.home i with salts := l.1.salts } h') (e : Keeps (Owned l.1 l.2 i) (l.1.home i) h')
    (d : F.Home) (hd : d.salts = u.1.1.salts) : Rel X i (setHome l.1 i h', l.2) ((setHome u.1.1 i d, u.1.2), h', u.2.2) := by
  have s : h'.salts = l.1.salts := m.1
  refine ⟨inv_home R.inv i m e, fun a ha => ?_, hd.trans (R.salts.trans s.symm), R.ready, R.owner, ?_, { R.copy with }, { R.part with }⟩
  · simp only [setHome, update_of_ne ha, R.homes a ha]
  · simp only [setHome, update_self]

end LargeTables.Run.Many
