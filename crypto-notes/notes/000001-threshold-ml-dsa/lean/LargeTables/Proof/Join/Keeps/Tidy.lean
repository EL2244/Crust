import LargeTables.Proof.Join.Keeps.Tidy.Grows

/-! # Moves leave much in place, and keep the functionality tidy -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (keyPoints still)
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {M : Mode F} {k₀ : Option Public}
theorem rewrites_setKey (key : KeyOnly.Key) : Rewrites C' (setKey (F := F) C' key) := fun _ _ => ⟨_, .inl rfl⟩
theorem rewrites_blank (dealer : Bool) (k : Option Public) : Rewrites C' (blank (F := F) C' dealer k).change := fun _ _ => ⟨_, .inl rfl⟩
theorem rewrites_plain (dealer : Bool) (key : KeyOnly.Key) : Rewrites C' (plain (F := F) dealer key).change := fun _ _ => ⟨fun _ _ => none, .inr rfl⟩
theorem reach_first : Reach C C' X M k₀ ({}, {}) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> simp [StageOk, orderOf]
theorem Reach.grows (_ok : Setup F X C C') (hw : Rewrites C' M.change) {s s'} (h : Reach C C' X M k₀ s) (m : Moves C C' N X M k₀ s s') : Grows M s s' :=
  grows_of₀ hw h.1 m
/-- Records and joins stay, and no outputs are new. -/
theorem tidy_still (hw : Rewrites C' M.change) {s s' : F.Home × F.setting.Func} (t : Tidy C C' X M s.2) (G : Grows M s s') (e₁ : s'.2.records = s.2.records)
    (e₂ : s'.2.joined = s.2.joined) (e₃ : s'.2.made = s.2.made)
    (fresh : ∀ i n, s'.2.salts.count i < n ∨ (n = s'.2.salts.count i ∧ (s'.2.salts.newest i).isSome) → s.2.joined i n = none)
    (honest : ∀ i, (s'.2.salts.newest i).isSome → i ∉ C)
    (passed : ∀ i n g, s'.2.passed i n = some g → ∃ rid B, s.2.joined i n = some rid ∧ s.2.records rid = some B ∧ B.first = some g) : Tidy C C' X M s'.2 := by
  refine ⟨e₂ ▸ fresh, honest, by rw [e₁, e₂]; exact t.joined, e₂ ▸ t.once, fun rid B h => ?_, by rw [e₁, e₂]; exact passed, fun rid B g h hg => ?_,
    e₁ ▸ t.alone, by rw [e₁, e₃]; exact t.made⟩ <;> rw [e₁] at h <;> obtain ⟨a, ⟨i, hi⟩, c⟩ := t.record rid B h
  · exact ⟨a, ⟨i, hi⟩, fun j hj => ⟨e₂ ▸ (c j hj).1, fun ρ w => by rw [(G.given₀ ((c j hj).2 ρ w)).1]; exact (c j hj).2 ρ w⟩⟩
  · exact ⟨(t.first rid B g h hg).1, G.came₀ hw (c i hi).2 (t.first rid B g h hg).2⟩
theorem tidy_start (hw : Rewrites C' M.change) {s s' : F.Home} {f : F.setting.Func} {j rid priv y} {x : F.Order × (p.Party → F.Dg)} {B : F.setting.Record}
    (t : Tidy C C' X M f) (G : Grows M (s, f) (s', joinedAt f j rid B priv)) (h₄ : X.profile (.inl x) = some y) (h₅ : f.salts.newest j = some (y.salt j))
    (h₆ : ∀ ρ w, (y.prog.given j f.store (f.held j) ρ w).isSome) (h₇ : B = (f.records rid).getD { x := .inl x, prog := y.prog }) (h₈ : B.x = .inl x)
    (h₉ : B.priv j = none) : Tidy C C' X M (joinedAt f j rid B priv) := by
  have hj : j ∉ C := t.honest j (by simp [h₅])
  have hy : X.program x.1 = some y.prog := by
    simp only [Rules.profile, Option.map_eq_some_iff] at h₄; obtain ⟨P, a, rfl⟩ := h₄; exact a
  have old : f.records rid = some B ∨ f.records rid = none ∧ B = { x := .inl x, prog := y.prog } := by
    rcases e : f.records rid with _ | B₀ <;> simp [h₇, e]
  have eP : B.prog = y.prog := by
    rcases old with e | ⟨-, e⟩
    · obtain ⟨⟨x', a, b⟩, -⟩ := t.record rid B e
      obtain rfl : x' = x := Sum.inl.inj (a.symm.trans h₈)
      exact Option.some.inj (b.symm.trans hy)
    · rw [e]
  have nf : B.first = none := by
    rcases old with e | ⟨-, e⟩
    · rcases e' : B.first with _ | g
      · rfl
      · have := (t.first rid B g e e').1 j hj; simp [h₉] at this
    · rw [e]
  have nj (n) : f.joined j n ≠ some rid := fun e => by
    obtain ⟨-, B₀, a, b⟩ := t.joined j n rid e
    rcases old with e | ⟨e, -⟩ <;> simp_all
  have rec' {rid' B'} (h : (joinedAt f j rid B priv).records rid' = some B') :
      rid' = rid ∧ B' = { B with priv := update B.priv j (some priv) } ∨ rid' ≠ rid ∧ f.records rid' = some B' := by
    by_cases e : rid' = rid
    · subst e; simp only [joinedAt, update_self] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    · simp only [joinedAt, update_of_ne e] at h; exact .inr ⟨e, h⟩
  have fst {rid' B' g} (h : (joinedAt f j rid B priv).records rid' = some B') (hg : B'.first = some g) : f.records rid' = some B' := by
    rcases rec' h with ⟨-, rfl⟩ | ⟨-, h⟩
    · simp [nf] at hg
    · exact h
  have keep {rid' B' g} (h : f.records rid' = some B') (hg : B'.first = some g) : (joinedAt f j rid B priv).records rid' = some B' := by
    obtain ⟨B'', a, -, -, -, b⟩ := G.records rid' B' h; exact b g hg ▸ a
  have jn (i n) : (joinedAt f j rid B priv).joined i n = if i = j ∧ n = f.salts.count j then some rid else f.joined i n := put_apply₀ ..
  refine ⟨fun i n h => ?_, fun i h => ?_, fun i n r h => ?_, fun i n n' r h h' => ?_, fun r B' h => ?_, fun i n g h => ?_, fun r B' g h hg => ?_,
    fun r r' B₁ B₂ g a b c d => t.alone r r' B₁ B₂ g (fst a c) (fst b d) c d, fun g h => ?_⟩
  · simp only [joinedAt, Salts.spend] at h
    by_cases e : i = j
    · subst e
      simp only [update_self, Option.isSome_none, Bool.false_eq_true, and_false, or_false] at h
      rw [jn, if_neg (by omega)]; exact t.fresh i n (.inl h)
    · rw [jn, if_neg (by simp [e])]; rw [update_of_ne e] at h; exact t.fresh i n h
  · simp only [joinedAt, Salts.spend] at h
    by_cases e : i = j
    · exact e ▸ hj
    · rw [update_of_ne e] at h; exact t.honest i h
  · rw [jn] at h
    split_ifs at h with c
    · obtain rfl := Option.some.inj h
      exact ⟨c.1 ▸ hj, { B with priv := update B.priv j (some priv) }, by simp [joinedAt], by simp [c.1]⟩
    · obtain ⟨a, B₀, b, d⟩ := t.joined i n r h
      obtain ⟨B', b', -, -, e, -⟩ := G.records r B₀ b
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 d
      exact ⟨a, B', b', by simp [e i v hv]⟩
  · rw [jn] at h h'
    split_ifs at h h' with c c' c'
    · rw [c.2, c'.2]
    · obtain rfl := Option.some.inj h; exact (nj n' (c.1 ▸ h')).elim
    · obtain rfl := Option.some.inj h'; exact (nj n (c'.1 ▸ h)).elim
    · exact t.once i n n' r h h'
  · rcases rec' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · refine ⟨⟨x, h₈, eP ▸ hy⟩, ⟨j, by simp⟩, fun i hi => ?_⟩
      by_cases e : i = j
      · subst e; exact ⟨⟨_, by rw [jn, if_pos ⟨rfl, rfl⟩]⟩, fun ρ w => by have := h₆ ρ w; rw [← eP] at this; exact this⟩
      · simp only [update_of_ne e] at hi
        rcases old with o | ⟨-, o⟩
        · obtain ⟨⟨n, a⟩, b⟩ := (t.record r B o).2.2 i hi; exact ⟨⟨n, G.joined _ _ _ a⟩, b⟩
        · simp [o] at hi
    · obtain ⟨a, b, c⟩ := t.record r B' h
      exact ⟨a, b, fun i hi => ⟨((c i hi).1).imp fun n a => G.joined _ _ _ a, (c i hi).2⟩⟩
  · obtain ⟨r, B', a, b, c⟩ := t.passed i n g h; exact ⟨r, B', G.joined _ _ _ a, keep b c, c⟩
  · exact t.first r B' g (fst h hg) hg
  · obtain ⟨r, B', a, b⟩ := t.made g h; exact ⟨r, B', keep a b, b⟩
theorem tidy_pass (hw : Rewrites C' M.change) {s : F.Home} {f : F.setting.Func} {i n rid g o'} {B : F.setting.Record} (t : Tidy C C' X M f)
    (G : Grows M (s, f) (s, firstAt f i n rid g B o')) (h₁ : f.joined i n = some rid) (h₂ : f.records rid = some B) (h₄ : ∀ j ∉ C, (B.priv j).isSome)
    (h₆ : f.made g = none) (came : Came C' M (firstAt f i n rid g B o') g { B with first := some g }) (h₅ : B.first = none) :
    Tidy C C' X M (firstAt f i n rid g B o') := by
  have rec' {rid' B'} (h : (firstAt f i n rid g B o').records rid' = some B') :
      rid' = rid ∧ B' = { B with first := some g } ∨ rid' ≠ rid ∧ f.records rid' = some B' := by
    by_cases e : rid' = rid
    · subst e; simp only [firstAt, update_self] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    · simp only [firstAt, update_of_ne e] at h; exact .inr ⟨e, h⟩
  have new : (firstAt f i n rid g B o').records rid = some { B with first := some g } := by simp [firstAt]
  have keep {rid' B' g'} (h : f.records rid' = some B') (hg : B'.first = some g') : (firstAt f i n rid g B o').records rid' = some B' := by
    obtain ⟨B'', a, -, -, -, b⟩ := G.records rid' B' h; exact b g' hg ▸ a
  have other {r B'} (h : f.records r = some B') : B'.first ≠ some g := fun e => by have := (t.first r B' g h e).2.made₀ hw; simp [h₆] at this
  have giv {r B'} (h : f.records r = some B') (j) (hj : (B'.priv j).isSome) (ρ w) :
      (B'.prog.given j (firstAt f i n rid g B o').store ((firstAt f i n rid g B o').held j) ρ w).isSome := by
    have := ((t.record r B' h).2.2 j hj).2 ρ w; rw [(G.given₀ this).1]; exact this
  refine ⟨t.fresh, t.honest, fun j m r h => ?_, t.once, fun r B' h => ?_, fun j m g' h => ?_, fun r B' g' h hg => ?_, fun r r' B₁ B₂ g' a b c d => ?_, fun g' h => ?_⟩
  · obtain ⟨a, B₀, b, d⟩ := t.joined j m r h
    obtain ⟨B', b', -, -, e, -⟩ := G.records r B₀ b
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 d
    exact ⟨a, B', b', by simp [e j v hv]⟩
  · rcases rec' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · obtain ⟨a, b, c⟩ := t.record r B h₂; exact ⟨a, b, fun j hj => ⟨(c j hj).1, giv (B' := B) h₂ j hj⟩⟩
    · obtain ⟨a, b, c⟩ := t.record r B' h; exact ⟨a, b, fun j hj => ⟨(c j hj).1, giv h j hj⟩⟩
  · simp only [firstAt, put_apply₀] at h
    split_ifs at h with c
    · obtain rfl := Option.some.inj h; obtain ⟨rfl, rfl⟩ := c; exact ⟨rid, _, h₁, new, rfl⟩
    · obtain ⟨r, B', a, b, c⟩ := t.passed j m g' h; exact ⟨r, B', a, keep b c, c⟩
  · rcases rec' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · obtain rfl := Option.some.inj hg; exact ⟨h₄, came⟩
    · obtain ⟨-, ⟨j, hj⟩, c⟩ := t.record r B' h
      exact ⟨(t.first r B' g' h hg).1, G.came₀ hw (c j hj).2 (t.first r B' g' h hg).2⟩
  · rcases rec' a with ⟨e₁, rfl⟩ | ⟨-, a'⟩ <;> rcases rec' b with ⟨e₂, rfl⟩ | ⟨-, b'⟩
    · rw [e₁, e₂]
    · obtain rfl := Option.some.inj c; exact (other b' d).elim
    · obtain rfl := Option.some.inj d; exact (other a' c).elim
    · exact t.alone r r' B₁ B₂ g' a' b' c d
  · by_cases e : g' = g
    · subst e; exact ⟨rid, _, new, rfl⟩
    · simp only [firstAt, update_of_ne e] at h
      obtain ⟨r, B', a, b⟩ := t.made g' h; exact ⟨r, B', keep a b, b⟩
theorem Reach.tidy_step (ok : Setup F X C C') (hw : Rewrites C' M.change) {s s'} (h : Reach C C' X M k₀ s) (m : Moves C C' N X M k₀ s s') :
    Tidy C C' X M s'.2 := by
  have G := h.grows ok hw m
  have t := h.1
  cases m with
  | same | key | first | second | collect | stop | opens | seeds | images | stores | desk => exact t
  | share s f key y ring f' h₁ h₂ h₃ h₄ => subst h₄; exact tidy_still hw t G rfl rfl rfl t.fresh t.honest t.passed
  | ready => exact tidy_still hw t G rfl rfl rfl t.fresh t.honest t.passed
  | draw s f j a h₁ =>
    refine tidy_still hw t G rfl rfl rfl (fun i n h => ?_) (fun i h => ?_) t.passed <;> simp only [Salts.draw] at h <;> by_cases e : i = j
    · subst e; simp only [update_self] at h; exact t.fresh i n (.inl (by simp only; omega))
    · simp only [update_of_ne e] at h; exact t.fresh i n h
    · exact e ▸ h₁
    · simp only [update_of_ne e] at h; exact t.honest i h
  | spend s f j =>
    refine tidy_still hw t G rfl rfl rfl (fun i n h => ?_) (fun i h => ?_) t.passed <;> simp only [Salts.spend] at h <;> by_cases e : i = j
    · subst e; simp only [update_self] at h; exact t.fresh i n (.inl (by simpa using h))
    · simp only [update_of_ne e] at h; exact t.fresh i n h
    · subst e; simp at h
    · simp only [update_of_ne e] at h; exact t.honest i h
  | start s f j x next y rid priv B h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => exact tidy_start hw t G h₄ h₅ h₆ h₇ h₈ h₉
  | again s f i n rid g B h₁ h₂ h₃ h₄ =>
    refine tidy_still hw t G rfl rfl rfl t.fresh t.honest fun j m g' h => ?_
    simp only [put_apply₀] at h
    split_ifs at h with c
    · obtain rfl := Option.some.inj h; obtain ⟨rfl, rfl⟩ := c; exact ⟨rid, B, h₁, h₂, h₄⟩
    · exact t.passed j m g' h
  | pass s f i n rid g shift y piece B h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ =>
    obtain ⟨o', e⟩ := pass_eq₀ hw f i n rid g B (B.prog.outs C' (valuesOf C' f B piece shift) y) (orderOf f i n = some .first)
    simp only [e] at G ⊢
    refine tidy_pass hw t G h₁ h₂ h₄ h₆ ⟨piece, shift, y, h₇, h₈, ?_⟩ h₅
    obtain ⟨⟨x, hx, -⟩, ⟨j, hj⟩, c⟩ := t.record rid B h₂
    have v : valuesOf C' (firstAt f i n rid g B o') { B with first := some g } piece shift = valuesOf C' f B piece shift := by
      simp only [valuesOf]; rw [G.givenOf₀ (c j hj).2]
    have ord : orderOf f i n = some x.1 := by simp [orderOf, h₁, h₂, hx]
    simp only [v]
    split_ifs with c'
    · obtain ⟨x', hx'⟩ := c'
      obtain rfl : x = (.first, x') := Sum.inl.inj (hx.symm.trans hx')
      rw [if_pos ord] at e
      exact ⟨firstAt f i n rid g B (B.prog.outs C' (valuesOf C' f B piece shift) y), by simp [firstAt], by rw [e]⟩
    · rw [if_neg fun o => c' ⟨x.2, by rw [hx, ← Option.some.inj (ord.symm.trans o)]⟩] at e
      rw [← e]; simp [firstAt]

end LargeTables.Run.Over
