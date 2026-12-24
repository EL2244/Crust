import LargeTables.Proof.Join.Keeps.Defs

/-! # Facts on orders and passes that stay -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (keyPoints still)
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {M : Mode F} {k₀ : Option Public}
variable {s s' : F.Home} {f f' : F.setting.Func} {j : p.Party}

/-- The functionality grows, and the runs of j keep their names and orders. -/
structure Later (j : p.Party) (f f' : F.setting.Func) : Prop where
  joined : ∀ n, f'.joined j n = f.joined j n
  order : ∀ n, orderOf f' j n = orderOf f j n
  passed : ∀ n g, f.passed j n = some g → f'.passed j n = some g
  made : ∀ g o, f.made g = some o → f'.made g = some o
theorem Later.refl (j : p.Party) (f : F.setting.Func) : Later j f f := ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => h, fun _ _ h => h⟩

theorem Tidy.made_of (hw : Rewrites C' M.change) (t : Tidy C C' X M f) {n g} (h : f.passed j n = some g) : ∃ o, f.made g = some o := by
  obtain ⟨rid, B, -, b, e⟩ := t.passed j n g h
  obtain ⟨piece, shift, y, -, -, c⟩ := (t.first rid B g b e).2
  simp only at c
  split_ifs at c
  · obtain ⟨f₀, a, c⟩ := c
    obtain ⟨new, e | e⟩ := hw f₀ g
    · exact ⟨refill C' f₀ g new, by rw [c, e]; simp⟩
    · exact ⟨_, by rw [c, e]; exact a⟩
  · exact ⟨_, c⟩
theorem Holds.made_eq (hw : Rewrites C' M.change) (t : Tidy C C' X M f) (hm : ∀ g o, f.made g = some o → f'.made g = some o) {o g} (h : Holds f j o g) :
    f'.made g = f.made g := by
  obtain ⟨n, -, h⟩ := h
  obtain ⟨o, e⟩ := t.made_of hw h
  rw [e, hm g o e]
theorem Holds.outs_eq (hw : Rewrites C' M.change) (t : Tidy C C' X M f) (hm : ∀ g o, f.made g = some o → f'.made g = some o) {o g} (h : Holds f j o g)
    (i : p.Party) : f'.outs i g = f.outs i g := by
  simp only [Func.outs, h.made_eq hw t hm]
theorem Holds.later {o g} (h : Holds f j o g) (l : Later j f f') : Holds f' j o g :=
  let ⟨n, a, b⟩ := h; ⟨n, (l.order n).trans a, l.passed n g b⟩

theorem StageOk.later (hw : Rewrites C' M.change) (t : Tidy C C' X M f) (l : Later j f f') (hs : s.seeded → s'.seeded)
    (hk : M.dealt = none → s.desk.book.key ≠ none → s'.desk.book.key ≠ none) {st : F.Stage} (h : StageOk M s f j st) : StageOk M s' f' j st := by
  have o := l.order
  cases st with
  | idle => exact fun n => (l.joined n).trans (h n)
  | joined | stopped => exact ⟨h.1, fun n x e => h.2 n x (o n ▸ e)⟩
  | listed lb o₁ o₂ y =>
    obtain ⟨a, b, c, d, e, r⟩ := h
    refine ⟨a, b.later l, c.trans (b.outs_eq hw t l.made j).symm, d, e, ?_⟩
    split_ifs at r ⊢
    · exact ⟨r.1, r.2.1, fun n x e => r.2.2 n x (o n ▸ e)⟩
    · obtain ⟨g, v, r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉⟩ := r
      refine ⟨g, v, r₁, r₂, r₃.later l, r₄.trans (r₃.outs_eq hw t l.made j).symm, fun n x e => r₅ n x (o n ▸ e), r₆, r₇, fun e => hs (r₈ e), fun e => ?_⟩
      obtain ⟨s₀, u₁, u₂, u₃⟩ := r₉ e
      exact ⟨s₀, u₁, u₂.trans (r₃.made_eq hw t l.made).symm, u₃⟩
  | opened lb o₁ x =>
    obtain ⟨a, b, c, d, e, r, u⟩ := h
    exact ⟨a, b.later l, c.trans (b.outs_eq hw t l.made j).symm, d, e, r, fun n x e => u n x (o n ▸ e)⟩
  | second lb o₁ =>
    obtain ⟨a, b, c, d, e, ⟨v, r, n, r'⟩, u⟩ := h
    exact ⟨a, b.later l, c.trans (b.outs_eq hw t l.made j).symm, d, e, ⟨v, r, n, (o n).trans r'⟩, fun n x e => u n x (o n ▸ e)⟩
  | stored kid =>
    rcases h with h | h
    · cases e : M.dealt
      · exact .inl (hk e h)
      · exact .inr (by simp [e])
    · exact .inr h

/-- A change of the functionality that joins nobody and stores nothing, beside a change of the memory that keeps stages, flags, the key and its points. -/
theorem Kept.func (hw : Rewrites C' M.change) (t : Tidy C C' X M f) (h : Kept C' M k₀ s f) (l : ∀ j, Later j f f') (st : f'.store = f.store)
    (sa : ∀ j, s'.salts j = f'.salts.count j) (ru : ∀ j n o, s'.runs j n = some o → s.runs j n = some o) (sg : s'.stage = s.stage)
    (se : s'.seeded = s.seeded) (sp : s'.split = s.split) (ke : s'.desk.book.key = s.desk.book.key ∨ M.dealt.isSome ∧ s'.desk.book.key = k₀)
    (mi : ∀ j, (s'.desk.mine j).key = (s.desk.mine j).key) : Kept C' M k₀ s' f' := by
  have o (j n) := (l j).order n
  have hk : M.dealt = none → s'.desk.book.key = s.desk.book.key := fun e => ke.elim id fun x => by simp [e] at x
  refine ⟨sa, fun j n x e => (o j n).trans (h.runs j n x (ru j n x e)), fun j => ?_, fun j n n' a b => h.firsts j n n' (o j n ▸ a) (o j n' ▸ b),
    fun j n n' g x g' x' a b => h.seconds j n n' g x g' x' (o j n ▸ a) (o j n' ▸ b), fun j n g x a => (h.carries j n g x (o j n ▸ a)).later (l j),
    fun j n kid m a => sg ▸ h.items j n kid m (o j n ▸ a), fun e => ?_, fun e => ?_, fun key e => ?_⟩
  · rw [sg]; exact (h.stage j).later hw t (l j) (se ▸ id) fun e a => hk e ▸ a
  · obtain ⟨j, g, x, g₂, a⟩ := h.seeded (se ▸ e); exact ⟨j, g, x, g₂, a.later (l j)⟩
  · obtain ⟨a, b, c⟩ := h.made e
    refine ⟨st ▸ a, by rw [hk e, sp, sg]; exact b, fun j kid u => ?_⟩
    obtain ⟨c₁, g, x, g₂, c₂, c₃, c₄, c₅⟩ := c j kid (sg ▸ u)
    exact ⟨se ▸ c₁, g, x, g₂, c₂, c₃.later (l j), c₄.later (l j), by rw [mi, c₅, c₃.outs_eq hw t (l j).made, c₄.outs_eq hw t (l j).made]⟩
  · obtain ⟨a, b, c, d, u⟩ := h.dealt key e
    refine ⟨se ▸ a, sp ▸ b, ke.elim (fun x => x ▸ c) fun x => .inr x.2, fun j n x v => d j n x (o j n ▸ v), ?_⟩
    rw [sg, st]; simpa only [mi] using u

/-- A holder that has not stored moves to another stage, in which it has not stored either. -/
theorem Kept.restage (hw : Rewrites C' M.change) (t : Tidy C C' X M f) (h : Kept C' M k₀ s f) (hd : M.dealt = none) (old : ∀ kid, s.stage j ≠ .stored kid)
    {st : F.Stage} (new : ∀ kid, st ≠ .stored kid) {b : Prop} (up : s.seeded → b) (hb : b → ∃ j g o g₂, Holds f j (.second g o) g₂)
    (ok : StageOk M ({ s with seeded := b }.at j st) f j st) : Kept C' M k₀ ({ s with seeded := b }.at j st) f := by
  have other {i kid} : ({ s with seeded := b }.at j st).stage i = .stored kid ↔ s.stage i = .stored kid := by
    by_cases e : i = j
    · subst e; simp [Home.at, new, old]
    · simp [Home.at, update_of_ne e]
  refine ⟨h.salts, h.runs, fun i => ?_, h.firsts, h.seconds, h.carries, fun i n kid m a => other.2 (h.items i n kid m a), hb, fun e => ?_,
    fun key e => by simp [hd] at e⟩
  · by_cases e : i = j
    · subst e; simpa only [Home.at, update_self] using ok
    · have : ({ s with seeded := b }.at j st).stage i = s.stage i := update_of_ne e ..
      rw [this]; exact StageOk.later (s := s) (s' := { s with seeded := b }.at j st) hw t (.refl i f) up (fun _ a => a) (h.stage i)
  · obtain ⟨a, c, d⟩ := h.made e
    exact ⟨a, fun u => let ⟨i, g, x⟩ := c u; ⟨i, g, other.2 x⟩, fun i kid u => let ⟨d₁, d₂⟩ := d i kid (other.1 u); ⟨up d₁, d₂⟩⟩

end LargeTables.Run.Over
