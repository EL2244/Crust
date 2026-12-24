import KeyMoves.Bytes.Proof.RelUp
import KeyMoves.Bytes.Proof.Eager

/-! # Rules for code on bytes under the namer -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {α β γ δ : Type}

namespace Case
variable {X : Case F} {S S' S₀ : Term T → Prop} {u u' u'' : Store F}
/-- The answer of the namer to one call. -/
def once (X : Case F) (c : Call F) (u : Store F) : c.Ans × Store F := solve X.ω (u.answer X.G c)
@[simp] theorem run_pure (a : α) : X.run (pure a) u = (some a, u) := rfl
@[simp] theorem run_failure : X.run (failure : Code F α) u = (none, u) := rfl
@[simp] theorem run_need (x : Option α) : X.run (need x) u = (x, u) := rfl
theorem run_ask (c : Call F) : X.run (ask c) u = (some (X.once c u).1, (X.once c u).2) := solve_bind ..
theorem run_bind (c : Code F α) (f : α → Code F β) : X.run (c >>= f) u = (X.run c u).1.elim (none, (X.run c u).2) fun a => X.run (f a) (X.run c u).2 := by
  unfold run
  rw [show (c >>= f).run = c.run >>= fun o => o.elim (pure none) fun a => (f a).run from congrArg (c.run >>= ·) (funext fun o => by cases o <;> rfl),
    serve_seq, solve_bind]
  generalize solve X.ω (Prog.serve (Store.answer X.G) c.run u) = r
  rcases r with ⟨_ | a, v⟩ <;> rfl
theorem fresh_eq (σ : Term T) : solve X.ω (u.fresh σ) = let τ := if u.book.Has σ then .spare u.named.length else σ
    (X.raw τ, { u with book.got := update u.book.got τ (some (X.raw τ)), named := τ :: u.named }) := rfl
/-- The entries of the book are those of the table. -/
def True' (X : Case F) (b : Book F) : Prop := ∀ σ r, b.got σ = some r → r = X.raw σ
theorem True'.put {b : Book F} (h : X.True' b) (τ : Term T) (l) : X.True' { got := update b.got τ (some (X.raw τ)), sealed := b.sealed ++ l } ∧
    b ≤ { got := update b.got τ (some (X.raw τ)), sealed := b.sealed ++ l } := by
  refine ⟨fun σ r e => ?_, fun σ r e => ?_, List.subset_append_left _ _⟩ <;> by_cases c : σ = τ
  · subst c; simpa using e.symm
  · exact h σ r (by simpa [c] using e)
  · subst c; simp [h _ _ e]
  · simpa [c] using e
theorem once_le (h : X.True' u.book) (c : Call F) : X.True' (X.once c u).2.book ∧ u.book ≤ (X.once c u).2.book := by
  have one {u : Store F} (h : X.True' u.book) (σ) : X.True' (solve X.ω (u.fresh σ)).2.book ∧ u.book ≤ (solve X.ω (u.fresh σ)).2.book := by
    simpa [fresh_eq] using h.put _ []
  unfold once
  rcases c with z | o | ⟨p, K, j, n⟩ | (x | ⟨p, c⟩) | x | ⟨p, d⟩ | ⟨vk, d, σ⟩ <;> simp only [Store.answer]
  · split
    · exact ⟨h, le_rfl⟩
    split
    · split
      · rw [solve_map]; exact one h _
      · exact ⟨h, le_rfl⟩
    · rw [solve_map]; exact one h _
  · split
    · exact ⟨h, le_rfl⟩
    · rw [solve_map]; exact h.put _ _
  · split
    · exact ⟨h, le_rfl⟩
    · rw [solve_map]; exact one h _
  · split
    · exact ⟨h, le_rfl⟩
    · simp only [solve_bind]; exact ⟨(one (one h _).1 _).1, (one h _).2.trans (one (one h _).1 _).2⟩
  all_goals exact ⟨h, le_rfl⟩
theorem run_le (h : X.True' u.book) (c : Code F α) : X.True' (X.run c u).2.book ∧ u.book ≤ (X.run c u).2.book := by
  unfold run
  generalize c.run = p
  induction p generalizing u with
  | ret a => exact ⟨h, le_rfl⟩
  | draw l k ih => exact ih _ h
  | ask x k ih =>
    have := ih (X.once x u).1 (once_le h x).1
    rw [Prog.serve, ← Prog.bind_eq, solve_bind]
    exact ⟨this.1, (once_le h x).2.trans this.2⟩

theorem Grows.refl : X.Grows S u u := ⟨le_rfl, fun _ h => .inl h, rfl, fun _ _ h => h, fun _ _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩
theorem Grows.mono (h : X.Grows S u u') (i : ∀ σ, S σ → S' σ) : X.Grows S' u u' :=
  { h with new := fun σ e => (h.new σ e).imp_right (i σ), newLinks := fun x a e => (h.newLinks x a e).imp_right fun c => ⟨i _ c.1, c.2⟩
           sealed := fun y e => (h.sealed y e).imp_right (.imp_right (i _)) }
theorem Grows.trans (h : X.Grows S u u') (h' : X.Grows S u' u'') : X.Grows S u u'' where
  le := h.le.trans h'.le
  new σ e := (h'.new σ e).elim (h.new σ) .inr
  mode := h'.mode.trans h.mode
  links x a e := h'.links x a (h.links x a e)
  newLinks x a e := (h'.newLinks x a e).elim (fun e => (h.newLinks x a e).imp_right fun c => ⟨c.1, c.2.1.up h'.le, c.2.2⟩) fun c => .inr (h.mode ▸ c)
  newCaps k e := (h'.newCaps k e).elim (fun e => (h.newCaps k e).imp_right (.imp_right fun ⟨x, a, c⟩ =>
    ⟨x, a, by obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 c; simp [h'.links x y hy]⟩)) fun c => .inr (h.mode ▸ c)
  sealed y e := (h'.sealed y e).elim (h.sealed y) fun c => .inr (h.mode ▸ c)
/-- A later store with no accident, after calls that sign nothing. -/
structure Next (X : Case F) (S : Term T → Prop) (u u' : Store F) : Prop extends X.Grows S u u' where
  wf : X.Wf u'
  fine : X.Fine u'.book
  signed : u'.signed = u.signed
theorem Next.trans (h : X.Next S u u') (h' : X.Next S u' u'') : X.Next S u u'' := ⟨h.toGrows.trans h'.toGrows, h'.wf, h'.fine, h'.signed.trans h.signed⟩
theorem Next.refl (w : X.Wf u) (g : X.Good u.book) : X.Next S u u := ⟨.refl, w, ⟨g, w.fit⟩, rfl⟩
theorem Wf.before (w : X.Wf u) {c : Code F α} (g : X.Good (X.run c u).2.book) : X.Fine u.book := ⟨g.down (run_le w.fit.got c).2, w.fit⟩
/-- A whole step. On a refusal the new terms meet `S₀`, and else they may also meet what `S` allows for the result. -/
def Done (X : Case F) (S₀ : Term T → Prop) (S : β → Term T → Prop) (u : Store F) (c : Code F α) (o : Option β) (R : Store F → α → β → Prop) : Prop :=
  X.Wf u → X.Good (X.run c u).2.book → X.Wf (X.run c u).2 ∧ match (X.run c u).1, o with
    | none, none => X.Grows S₀ u (X.run c u).2 ∧ (X.run c u).2.signed = u.signed
    | some a, some b => X.Grows (fun σ => S₀ σ ∨ S b σ) u (X.run c u).2 ∧ R (X.run c u).2 a b
    | _, _ => False

variable {c : Code F α} {o : Option β} {R R₁ : Store F → α → β → Prop} {R' : Store F → γ → δ → Prop} {f : α → Code F γ} {g : β → Option δ}
theorem Sim.split (h : X.Sim S u c o R) (w : X.Wf u) (good : X.Good (X.run (c >>= f) u).2.book) :
    (o = none ∧ ∃ u', X.run (c >>= f) u = (none, u') ∧ X.Next S u u') ∨ ∃ u' a b, o = some b ∧ X.run (c >>= f) u = X.run (f a) u' ∧ X.Next S u u' ∧ R u' a b := by
  have g : X.Good (X.run c u).2.book := by
    rw [run_bind] at good
    rcases e : (X.run c u).1 with _ | a <;> rw [e] at good
    exacts [good, good.down (run_le (run_le w.fit.got c).1 _).2]
  obtain ⟨w', gr, m⟩ := h w g
  rw [run_bind]
  rcases e : (X.run c u).1 with _ | a <;> rw [e] at m <;> rcases o with _ | b
  exacts [.inl ⟨rfl, _, rfl, gr, w', ⟨g, w'.fit⟩, m⟩, m.elim, m.elim, .inr ⟨_, a, b, rfl, rfl, ⟨gr, w', ⟨g, w'.fit⟩, m.1⟩, m.2⟩]
theorem Ends.bind (h : X.Sim S u c o R) (k : ∀ u' a b, o = some b → X.Next S u u' → R u' a b → X.Ends S u' (f a) (g b) R') :
    X.Ends S u (c >>= f) (o.bind g) R' := fun w good => by
  rcases h.split w good with ⟨rfl, u', e, n⟩ | ⟨u', a, b, rfl, e, n, r⟩ <;> rw [e] at good ⊢
  · exact ⟨n.wf, n.toGrows, n.signed⟩
  · obtain ⟨w', gr, m⟩ := k u' a b rfl n r n.wf good
    exact ⟨w', n.toGrows.trans gr, n.signed ▸ m⟩
theorem Sim.bind (h : X.Sim S u c o R) (k : ∀ u' a b, o = some b → X.Next S u u' → R u' a b → X.Sim S u' (f a) (g b) R') :
    X.Sim S u (c >>= f) (o.bind g) R' := Ends.bind h fun u' a b e n r => n.signed ▸ k u' a b e n r
theorem Done.bind {S : δ → Term T → Prop} (h : X.Sim S₀ u c o R) (k : ∀ u' a b, o = some b → X.Next S₀ u u' → R u' a b → X.Done S₀ S u' (f a) (g b) R') :
    X.Done S₀ S u (c >>= f) (o.bind g) R' := fun w good => by
  rcases h.split w good with ⟨rfl, u', e, n⟩ | ⟨u', a, b, rfl, e, n, r⟩ <;> rw [e] at good ⊢
  · exact ⟨n.wf, n.toGrows, n.signed⟩
  · obtain ⟨w', m⟩ := k u' a b rfl n r n.wf good
    refine ⟨w', ?_⟩
    rw [Option.bind_some]
    revert m
    rcases (X.run (f a) u').1 with _ | a' <;> rcases g b with _ | b' <;> intro m
    exacts [⟨n.toGrows.trans m.1, m.2.trans n.signed⟩, m, m, ⟨(n.toGrows.mono fun _ => .inl).trans m.1, m.2⟩]
theorem Done.sure {S : β → Term T → Prop} {b : β} (h : X.Ends (fun σ => S₀ σ ∨ S b σ) u c (some b) R) : X.Done S₀ S u c (some b) R := fun w good => by
  obtain ⟨w', gr, m⟩ := h w good
  refine ⟨w', ?_⟩
  revert m; rcases (X.run c u).1 with _ | a <;> intro m
  exacts [m, ⟨gr, m⟩]
theorem Done.of {S : β → Term T → Prop} (h : X.Ends S₀ u c o R) : X.Done S₀ S u c o R := fun w good => by
  obtain ⟨w', gr, m⟩ := h w good
  refine ⟨w', ?_⟩
  revert m; rcases (X.run c u).1 with _ | a <;> rcases o with _ | b <;> intro m
  exacts [⟨gr, m⟩, m, m, ⟨gr.mono fun _ => .inl, m⟩]
theorem Ends.mono (h : X.Ends S u c o R) (i : ∀ u' a b, o = some b → X.Wf u' → X.Fine u'.book → X.Grows S u u' → R u' a b → R₁ u' a b) : X.Ends S u c o R₁ :=
  fun w good => by
  obtain ⟨w', gr, m⟩ := h w good
  refine ⟨w', gr, ?_⟩
  revert m; rcases (X.run c u).1 with _ | a <;> rcases o with _ | b <;> intro m
  exacts [m, m, m, i _ _ _ rfl w' ⟨good, w'.fit⟩ gr m]
theorem Sim.mono (h : X.Sim S u c o R) (i : ∀ u' a b, o = some b → X.Next S u u' → R u' a b → R₁ u' a b) : X.Sim S u c o R₁ :=
  Ends.mono h fun u' a b e w f gr r => ⟨r.1, i u' a b e ⟨gr, w, f, r.1⟩ r.2⟩
theorem Sim.ends (h : X.Sim S u c o R) (i : ∀ u' a b, o = some b → X.Next S u u' → R u' a b → R₁ u' a b) : X.Ends S u c o R₁ :=
  Ends.mono h fun u' a b e w f gr r => i u' a b e ⟨gr, w, f, r.1⟩ r.2
/-- The facts on the first store may be used. -/
theorem Ends.intro (h : X.Wf u → X.Fine u.book → X.Ends S u c o R) : X.Ends S u c o R := fun w g => h w (w.before g) w g
theorem Done.intro {S : β → Term T → Prop} (h : X.Wf u → X.Fine u.book → X.Done S₀ S u c o R) : X.Done S₀ S u c o R := fun w g => h w (w.before g) w g
theorem Ends.pure {a : α} {b : β} (h : R u a b) : X.Ends S u (pure a) (some b) R := fun w _ => ⟨w, .refl, h⟩
theorem Sim.pure {a : α} {b : β} (h : R u a b) : X.Sim S u (pure a) (some b) R := Ends.pure ⟨rfl, h⟩
theorem Ends.failure : X.Ends S u failure none R := fun w _ => ⟨w, .refl, rfl⟩
theorem Sim.need {x : Option α} {P : α → β → Prop} (h : Option.Rel P x o) : X.Sim S u (need x) o fun _ => P := by
  cases h with
  | some h => exact Sim.pure h
  | none => exact Ends.failure
theorem Sim.guard {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : X.Sim S u (guard p) (if q then some () else none) fun _ _ _ => p ∧ q := by
  unfold _root_.guard
  by_cases c : p
  · rw [if_pos c, if_pos (h.1 c)]; exact Sim.pure ⟨c, h.1 c⟩
  · rw [if_neg c, if_neg (mt h.2 c)]; exact Ends.failure
end Case

end KeyMoves.Bytes
