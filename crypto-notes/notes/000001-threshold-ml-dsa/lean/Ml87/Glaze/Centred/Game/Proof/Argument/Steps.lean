import Ml87.Glaze.Centred.Game.Proof.Argument.StepsStay
import Ml87.Glaze.Centred.Game.Proof.Argument.Places
-- A copy of `Glaze.Centred.Game.Proof.Argument.Steps` at the constants of ML-DSA-87.
/-! # Each call keeps the shape of the tables -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
variable {Γ : Setting} {α : Type} {C : Finset (Party Γ.ρ)} {s s₁ s' : Lab Γ}

theorem update_cases {T : Table₃ Γ} {z y : Ora₃ Γ} {v w} (e : update T z (some v) y = some w) :
    T y = some w ∨ (⟨y, w⟩ : Σ z : Ora₃ Γ, z.Ans) = ⟨z, v⟩ := by
  by_cases c : y = z
  · subst c; rw [update_self] at e; cases e; exact .inr rfl
  · exact .inl (update_of_ne c (some v) T ▸ e)
theorem update_keeps {T : Table₃ Γ} {z y : Ora₃ Γ} {w} (n : T z = none) (v) (e : T y = some w) : update T z v y = some w := by
  rwa [update_of_ne]; rintro rfl; simp [n] at e

/-! ## The two kinds of change -/
/-- A digest enters the table: the simulator writes it, or it is a new string at a new point. -/
theorem Tidy.enter (t : Tidy C s) {z : Ora₃ Γ} {v : z.Ans} (tb : s'.book.table = update s.book.table z (some v)) (top : ¬ s'.book.overTop)
    (ch : s'.chal = s.chal) (dn : s'.done = s.done) (kn : s'.known = insert (key z v) (s.known ∪ holds z))
    (ok : Written C s z ∨ s.book.table z = none ∧ key z v ∉ s.known) (rd : Ready s z) : Tidy C s' ∧ Extends C s s' := by
  have h : Extends C s s' := by
    refine ⟨kn ▸ fun x m => mem_insert_of_mem (mem_union_left _ m), ch ▸ fun _ _ => id, dn ▸ fun _ _ => id, fun y w d e => ?_, fun y w e => ?_⟩
    · rw [tb]; rcases ok with ok | ok
      · rwa [update_of_ne]; rintro rfl; exact ok.not_drawn d
      · exact update_keeps ok.1 _ e
    · rcases update_cases (tb ▸ e) with e | e
      · exact .inl e
      · cases e; exact .inr (ok.symm.imp (·.2) (Written.mono (dn ▸ fun _ _ => id)))
  have apart {y w} (d : Drawn C z) (e : s.book.table y = some w) : key z v ≠ key y w := fun k =>
    ok.elim (·.not_drawn d) fun o => o.2 (k ▸ (t.closed y w e).1)
  refine ⟨⟨top, fun y w e => ?_, fun y w y' w' d d' e e' k => ?_, h.bare t.zero, fun b root o => h.known (t.roots b root (ch ▸ o)),
    fun b root u o => h.chal_ne ?_, ch ▸ t.law, fun y w o => h.lucky t y w (ch ▸ o), dn ▸ ch ▸ t.own⟩, h⟩
  · rcases update_cases (tb ▸ e) with e | e
    · exact ⟨h.known (t.closed y w e).1, (t.closed y w e).2.trans h.known⟩
    · cases e; exact kn ▸ ⟨mem_insert_self _ _, fun x m => mem_insert_of_mem (mem_union_right _ m)⟩
  · rcases update_cases (tb ▸ e) with e | e <;> rcases update_cases (tb ▸ e') with e' | e'
    · exact t.once y w y' w' d d' e e' k
    · cases e'; exact absurd k.symm (apart d' e)
    · cases e; exact absurd k (apart d e')
    · cases e; cases e'; rfl
  · obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 o
    rcases update_cases (tb ▸ e) with e | e
    · exact t.tested b root u (by simp [e])
    · cases e; exact rd
/-- The digests stay, and each new challenge follows its distribution and is lucky. -/
theorem Tidy.draws (t : Tidy C s) (bk : s'.book = s.book) (kn : s.known ⊆ s'.known) (ch : ∀ z w, s.chal z = some w → s'.chal z = some w)
    (dn : ∀ b x, s.done b = some x → s'.done b = some x) (new : ∀ z w, s'.chal z = some w → s.chal z = some w ∨
      holds z ⊆ s'.known ∧ w ∈ z.law.support ∧ (Foul C z → Ready s z ∧ ¬ s.Unlucky z w))
    (own : ∀ b, ∀ x ∈ s'.done b, #x.2 ≤ 27 ∧ ∀ u q v n, ∀ w ∈ s'.chal (.finish u q v n), u.1 = b → w.1 = 0 → w.2 = x.2 → u.2.1 = x.1) :
    Tidy C s' ∧ Extends C s s' := by
  have h : Extends C s s' := ⟨kn, ch, dn, bk ▸ fun _ _ _ => id, bk ▸ fun _ _ => .inl⟩
  refine ⟨⟨bk ▸ t.top, bk ▸ fun y w e => ⟨kn (t.closed y w e).1, (t.closed y w e).2.trans kn⟩, bk ▸ t.once, h.bare t.zero, fun b root o => ?_,
    fun b root u o => h.chal_ne (t.tested b root u (bk ▸ o)), fun z w e => (new z w e).elim (t.law z w) (·.2.1), fun z w e c => ?_, own⟩, h⟩
  · obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 o
    exact (new _ w e).elim (fun e => kn (t.roots b root (by simp [e]))) fun n => n.1 (mem_singleton_self _)
  · exact (new z w e).elim (h.lucky t z w · c) fun n =>
      ⟨h.ready (n.2.2 c).1, fun u => (n.2.2 c).2 ((h.unlucky t c (n.2.2 c).1 (.inr (by rw [bk])) w).1 u)⟩
theorem Tidy.shows (t : Tidy C s) (bk : s'.book = s.book) (kn : s.known ⊆ s'.known) (ch : s'.chal = s.chal) (dn : s'.done = s.done) :
    Tidy C s' ∧ Extends C s s' :=
  t.draws bk kn (ch ▸ fun _ _ => id) (dn ▸ fun _ _ => id) (ch ▸ fun _ _ => .inl) (dn ▸ ch ▸ t.own)

/-! ## Reads -/
variable (C) in
/-- What a read of `z` does to the state. -/
structure Adds (s s' : Lab Γ) (z : Ora₃ Γ) : Prop where
  tidy : Tidy C s'
  grows : Extends C s s'
  done : s'.done = s.done
  kept : ∀ y v, s.book.table y = some v → s'.book.table y = some v
  new : ∀ y, s'.book.table y ≠ none → s.book.table y ≠ none ∨ ¬ IsChallenge y ∧ z = y
theorem Adds.after {y z : Ora₃ Γ} (h : Adds C s s₁ y) (c : IsChallenge y) (h' : Adds C s₁ s' z) : Adds C s s' z :=
  ⟨h'.tidy, h.grows.trans h'.grows, h'.done.trans h.done, fun x v e => h'.kept x v (h.kept x v e),
    fun x e => (h'.new x e).imp_left fun e => (h.new x e).elim id fun n => absurd (n.2 ▸ c) n.1⟩
theorem prim_adds (t : Tidy C s) {z : Ora₃ Γ} (rd : Ready s z) {a} (m : (a, s') ∈ (prim z s).support) (g : ¬ s'.bad) :
    Adds C s s' z ∧ s'.full z = some a := by
  have m := mem_prim.1 m
  dsimp only at m
  rcases m with ⟨e, rfl⟩ | ⟨e, l, rfl⟩
  · exact ⟨⟨t, .refl _, rfl, fun _ _ => id, fun _ => .inl⟩, e⟩
  by_cases c : IsChallenge z
  · rw [Lab.full_challenge _ c] at e ⊢
    simp only [Lab.put, if_pos c, not_or] at g ⊢
    refine ⟨?_, update_self ..⟩
    suffices h : _ ∧ _ from ⟨h.1, h.2, rfl, fun _ _ => id, fun _ => .inl⟩
    refine t.draws rfl subset_union_left (fun y w => update_keeps e _) (fun _ _ => id) (fun y w o => ?_) fun b x d => ⟨(t.own b x d).1, ?_⟩
    · refine (update_cases o).imp_right fun o => ?_
      cases o; exact ⟨subset_union_right, l, fun _ => ⟨rd, g.2.1⟩⟩
    · intro u q v n w o hb h0 hx
      rcases update_cases o with o | o
      · exact (t.own b x d).2 u q v n w o hb h0 hx
      · cases o; exact absurd ⟨x, hb ▸ d, h0, hx⟩ g.2.2
  · rw [Lab.full_digest _ c] at e ⊢
    simp only [Lab.put, if_neg c, not_or] at g ⊢
    refine ⟨?_, update_self ..⟩
    suffices h : _ ∧ _ from ⟨h.1, h.2, rfl, fun y w => update_keeps e _, fun y o => ?_⟩
    · by_cases n : y = z
      · exact .inr ⟨n ▸ c, n.symm⟩
      · exact .inl (update_of_ne n _ s.book.table ▸ o)
    · exact t.enter (z := z) rfl t.top rfl rfl rfl (.inr ⟨e, fun k => g.2 (mem_union_left _ k)⟩) rd
theorem prim_first (t : Tidy C s) {y : Ora₃ Γ} (c : IsChallenge y) (rd : Ready s y) {p : Code₃ Γ α} {a}
    (m : (a, s') ∈ (lawWith prim (ora₃ y >>= fun _ => p) s).support) (g : ¬ s'.bad) :
    ∃ s₁, Adds C s s₁ y ∧ s₁.chal y ≠ none ∧ (a, s') ∈ (lawWith prim p s₁).support := by
  obtain ⟨x, m, m'⟩ := mem_lawWith_seq.1 m
  rw [ora₃, lawWith_call] at m
  obtain ⟨h, e⟩ := prim_adds t rd m fun b => g (lawWith_inv (Inv := Lab.bad) prim_bad p b _ m')
  exact ⟨x.2, h, by rw [← Lab.full_challenge _ c, e]; simp, m'⟩
/-- **One read.** -/
theorem Goes.read (t : Tidy C s) {z : Ora₃ Γ} {a} (h : Goes s (low (.read z)) a s') : Adds C s s' z ∧ s'.full z = some a := by
  obtain ⟨m, g⟩ := goes_read.1 h
  have last {s₁ : Lab Γ} (t : Tidy C s₁) (rd : Ready s₁ z) (m : (a, s') ∈ (lawWith prim (ora₃ z) s₁).support) :=
    prim_adds t rd (lawWith_call prim z s₁ ▸ m) g
  cases z with
  | block b root u =>
    obtain ⟨_, h₁, o₁, m⟩ := prim_first t (y := .degree b root) trivial trivial m g
    exact (last h₁.tidy o₁ m).imp_left (h₁.after trivial)
  | mix u =>
    obtain ⟨_, h₁, o₁, m⟩ := prim_first t (y := tested u) trivial trivial m g
    exact (last h₁.tidy o₁ m).imp_left (h₁.after trivial)
  | points u q =>
    obtain ⟨_, h₁, o₁, m⟩ := prim_first t (y := tested u) trivial trivial m g
    obtain ⟨_, h₂, o₂, m⟩ := prim_first h₁.tidy (y := .mix u) trivial o₁ m g
    exact (last h₂.tidy ⟨h₂.grows.chal_ne o₁, o₂⟩ m).imp_left fun h => h₁.after trivial (h₂.after trivial h)
  | finish u q v n =>
    obtain ⟨_, h₁, o₁, m⟩ := prim_first t (y := tested u) trivial trivial m g
    obtain ⟨_, h₂, o₂, m⟩ := prim_first h₁.tidy (y := .mix u) trivial o₁ m g
    obtain ⟨_, h₃, o₃, m⟩ := prim_first h₂.tidy (y := .points u q) trivial ⟨h₂.grows.chal_ne o₁, o₂⟩ m g
    exact (last h₃.tidy ⟨h₃.grows.chal_ne (h₂.grows.chal_ne o₁), h₃.grows.chal_ne o₂, o₃⟩ m).imp_left
      fun h => h₁.after trivial (h₂.after trivial (h₃.after trivial h))
  | _ => exact last t trivial m

/-! ## The work -/
theorem ro_step {T : Table₃ Γ} {z : Ora₃ Γ} {x} (m : x ∈ (ro Ora₃.law z T).support) : (∀ y w, T y = some w → x.2 y = some w) ∧
    (∀ y w, x.2 y = some w → T y = some w ∨ y = z ∧ w ∈ y.law.support) ∧ x.2 z = some x.1 := by
  rcases e : T z with _ | v
  · rw [ro_none _ e, PMF.mem_support_map_iff] at m
    obtain ⟨v, l, rfl⟩ := m
    exact ⟨fun y w => update_keeps e _, fun y w o => (update_cases o).imp_right fun o => by cases o; exact ⟨rfl, l⟩, update_self z _ T⟩
  · rw [ro_some _ e, PMF.mem_support_pure_iff] at m
    subst m; exact ⟨fun _ _ => id, fun _ _ => .inl, e⟩
/-- The work adds last challenges of its own transcript alone, and returns no position or the positions of such a challenge. -/
theorem work_adds {u : Start Γ} {q v} {tries n : ℕ} {T : Table₃ Γ} {r} (m : r ∈ (lawWith (ro Ora₃.law) (work u q v tries n) T).support) :
    (∀ y w, T y = some w → r.2 y = some w) ∧ (∀ y w, r.2 y = some w → T y = some w ∨ (∃ k, y = .finish u q v k) ∧ w ∈ y.law.support) ∧
    (r.1.2 = ∅ ∨ ∃ w, r.2 (.finish u q v r.1.1) = some w ∧ w.1 = 0 ∧ w.2 = r.1.2) := by
  induction tries generalizing n T with
  | zero => cases mem_lawWith_pure.1 m; exact ⟨fun _ _ => id, fun _ _ => .inl, .inl rfl⟩
  | succ tries ih =>
    obtain ⟨x, l, m⟩ := mem_lawWith_seq.1 m
    rw [ora₃, lawWith_call] at l
    obtain ⟨keep, new, own⟩ := ro_step l
    replace new y w e := (new y w e).imp_right (And.imp_left fun e => (⟨n, e⟩ : ∃ k, y = .finish u q v k))
    split at m
    · next c => cases mem_lawWith_pure.1 m; exact ⟨keep, new, .inr ⟨_, own, c, rfl⟩⟩
    · obtain ⟨keep', new', own'⟩ := ih m
      exact ⟨fun y w e => keep' y w (keep y w e), fun y w e => (new' y w e).elim (new y w) .inr, own'⟩
theorem labour_adds {u : Start Γ} {q v} {T : Table₃ Γ} {r} (m : r ∈ (lawWith (ro Ora₃.law) (labour u q v) T).support) :
    (∀ y w, T y = some w → r.2 y = some w) ∧
    (∀ y w, r.2 y = some w → T y = some w ∨ (∃ k, y = .finish u q (v, r.1.1) k) ∧ w ∈ y.law.support) ∧
    (r.1.2.2 = ∅ ∨ ∃ w, r.2 (.finish u q (v, r.1.1) r.1.2.1) = some w ∧ w.1 = 0 ∧ w.2 = r.1.2.2) := by
  obtain ⟨more, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨n, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨x, l, rfl⟩ := mem_lawWith_map.1 m
  exact work_adds l
theorem Goes.toil (t : Tidy C s) {u : Start Γ} {q v a} (c : u.1.2.1 ∉ C) (d : s.done u.1 = none) (h : Goes s (low (.toil u q v)) a s') :
    Tidy C s' ∧ Extends C s s' := by
  obtain ⟨T, m, rfl, -, g⟩ := goes_toil.1 h
  obtain ⟨keep, new, own⟩ := labour_adds m
  have law y w (e : T y = some w) : w ∈ y.law.support := (new y w e).elim (t.law y w) (·.2)
  refine t.draws rfl Subset.rfl keep (fun b x e => ?_) (fun y w e => (new y w e).imp_right ?_) fun b x e => ?_
  · show update _ _ _ _ = _
    rwa [update_of_ne]; rintro rfl; simp [d] at e
  · rintro ⟨⟨k, rfl⟩, l⟩; exact ⟨empty_subset _, l, fun f => absurd f c⟩
  by_cases hb : b = u.1
  · subst hb
    obtain rfl : (u.2.1, a.2.2) = x := Option.some.inj ((update_self u.1 _ s.done).symm.trans e)
    refine ⟨own.elim (fun e => by simp [show a.2.2 = ∅ from e]) fun ⟨w, e, _, p⟩ => (show w.2 = a.2.2 from p) ▸ (finish_card (law _ w e)).le,
      fun u' q' v' n w o hb h0 hx => ?_⟩
    rcases new _ w o with o' | ⟨⟨k, o'⟩, -⟩
    · refine absurd ⟨d, fun n => ?_, u', q', v', n, w, o', hb, h0, hx⟩ g
      have := finish_card (law _ w o)
      rw [show w.2 = a.2.2 from hx, n] at this; simp at this
    · cases o'; rfl
  · replace e : s.done b = some x := update_of_ne hb _ s.done ▸ e
    refine ⟨(t.own b x e).1, fun u' q' v' n w o hb' h0 hx => ?_⟩
    rcases new _ w o with o' | ⟨⟨k, o'⟩, -⟩
    · exact (t.own b x e).2 u' q' v' n w o' hb' h0 hx
    · cases o'; exact absurd hb'.symm hb

/-! ## The claims -/
theorem steps : Steps := fun Γ C s s' x a t f h => by
  cases x with
  | read z => exact ⟨(h.read t).1.tidy, (h.read t).1.grows⟩
  | write z v =>
    obtain ⟨rfl, -⟩ := goes_write.1 h
    refine t.enter rfl (fun o => ((Book.write_overTop ..).1 o).elim t.top ?_) rfl rfl rfl (.inl f) (by cases z <;> first | trivial | exact f.elim)
    rintro ⟨⟨l, r, rfl⟩, -⟩; exact f
  | fresh => obtain ⟨rfl, -⟩ := goes_fresh.1 h; exact t.shows rfl (subset_insert _ _) rfl rfl
  | top l r =>
    obtain ⟨rfl, -, k⟩ := goes_top.1 h
    exact t.enter (z := .tree l r) rfl (fun o => ((Book.write_overTop ..).1 o).elim t.top (·.2 f)) rfl rfl rfl
      (.inr ⟨f, fun m => k (mem_union_left _ m)⟩) trivial
  | look r B => obtain ⟨rfl, -⟩ := looks Γ C s s' r B a t h; exact t.shows rfl (subset_insert _ _) rfl rfl
  | toil u q v => exact h.toil t f.1 f.2
theorem reads_ok : Reads := fun Γ C α p s s' a t h => by
  induction p generalizing s with
  | ret b => obtain ⟨rfl, rfl, -⟩ := goes_pure.1 h; exact ⟨t, .refl _, rfl, rfl, fun _ _ => id, fun _ => .inl⟩
  | draw l k ih =>
    obtain ⟨x, m, h⟩ := goes_draw.1 (show Goes s (sample l >>= fun x => reads (k x)) a s' from h)
    obtain ⟨t', g, d, r, kept, new⟩ := ih x s t h
    exact ⟨t', g, d, ⟨x, m, r⟩, kept, fun z o => (new z o).imp_right (And.imp_right fun w => ⟨x, m, w⟩)⟩
  | ask z k ih =>
    obtain ⟨v, s₁, h₁, h⟩ := goes_bind.1 (show Goes s (low (.read z) >>= fun x => reads (k x)) a s' from h)
    obtain ⟨n, e⟩ := h₁.read t
    obtain ⟨t', g, d, r, kept, new⟩ := ih v s₁ n.tidy h
    replace e : s'.full z = some v := by
      unfold Lab.full at e ⊢; split_ifs at e ⊢
      exacts [g.chal z v e, kept z v e]
    refine ⟨t', n.grows.trans g, d.trans n.done, ⟨v, e, r⟩, fun y w o => kept y w (n.kept y w o), fun y o => ?_⟩
    rcases new y o with o | o
    · exact (n.new y o).imp_right (And.imp_right .inl)
    · exact .inr ⟨o.1, .inr ⟨v, e, o.2⟩⟩

end Glaze.Game.Argument
