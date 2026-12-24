import Refine.Yedoma.Proof.Batch.Base
import Refine.SeedEngine.Proof.Keys
/-! # Steps that only read, and loops that append -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

section
variable {α β γ : Type}
/-- The step leaves the run as it is. -/
def Still (x : Plays α) : Prop := ∀ r a t, x r = some (a, t) → t = r
theorem Still.pure (a : α) : Still (pure a) := fun _ _ _ e => by cases e; rfl
theorem Still.bind {x : Plays α} {f : α → Plays β} (hx : Still x) (hf : ∀ a, Still (f a)) : Still (x >>= f) := fun r _ _ e => by
  obtain ⟨a, t, e1, e2⟩ := run_bind.1 e
  rw [hf _ _ _ _ e2, hx _ _ _ e1]
theorem Still.map {x : Plays α} {f : α → β} (hx : Still x) : Still (f <$> x) := by
  rw [← bind_pure_comp]; exact hx.bind fun _ => .pure _
theorem Still.may (o : Option α) : Still (may o) := fun _ _ _ e => (run_may.1 e).2
theorem Still.need (p : Prop) : Still (need p) := fun _ _ _ e => by cases (run_need.1 e).2; rfl
theorem Still.entry (l : List α) (i : ℕ) : Still (entry l i) := fun _ _ _ e => by obtain ⟨_, e⟩ := run_entry.1 e; cases e; rfl
theorem Still.reads (f : X.Run → Result β) (g : β → Option α) : Still (reads f g) := fun _ _ _ e => (run_reads.1 e).choose_spec.2.2
theorem Still.look (x : Plays α) : Still (Mind.look x) := fun _ _ _ e => (run_look.1 e).2
theorem Still.shown : Still shown := fun _ _ _ e => by cases e; rfl
theorem Still.ite {p : Prop} [Decidable p] {x y : Plays α} (hx : Still x) (hy : Still y) : Still (if p then x else y) := by split <;> assumption
theorem Still.foldlM {f : α → γ → Plays α} (h : ∀ a c, Still (f a c)) (l : List γ) (a : α) : Still (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact .pure _
  | cons c l ih => rw [List.foldlM_cons]; exact (h a c).bind ih
theorem Still.mapM {g : γ → Plays β} (h : ∀ c, Still (g c)) (l : List γ) : Still (l.mapM g) := by
  rw [mapM_as_fold]; exact .foldlM (fun _ c => (h c).map) _ _
theorem Still.optM {g : γ → Plays β} (h : ∀ c, Still (g c)) (o : Option γ) : Still (o.mapM g) := by
  cases o with
  | none => exact .pure _
  | some c => exact (h c).map
theorem Still.elim {x : Plays β} {g : γ → Plays β} (hx : Still x) (h : ∀ c, Still (g c)) (o : Option γ) : Still (o.elim x g) := by
  cases o <;> simp [*]
theorem Still.run {x : Plays α} {f : α → Plays β} (hx : Still x) {r y} (e : (x >>= f) r = some y) : ∃ a, x r = some (a, r) ∧ f a r = some y := by
  obtain ⟨a, t, e1, e2⟩ := run_bind.1 e
  obtain rfl := hx _ _ _ e1
  exact ⟨a, e1, e2⟩
theorem Still.all {g : γ → Plays β} (h : ∀ c, Still (g c)) {l : List γ} {r m t} (e : l.mapM g r = some (m, t)) :
    List.Forall₂ (fun c z => g c r = some (z, r)) l m := by
  induction l generalizing m with
  | nil => cases e; exact .nil
  | cons c l ih =>
    obtain ⟨z, u, e1, m', t', e2, e3⟩ := run_mapM_cons.1 e
    obtain rfl := h _ _ _ _ e1
    cases e3
    exact .cons e1 (ih e2)
omit X in
theorem all_some {g : γ → Option β} {l : List γ} {m} (e : l.mapM g = some m) : List.Forall₂ (fun c z => g c = some z) l m := by
  induction l generalizing m with
  | nil => cases e; exact .nil
  | cons c l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨z, e1, m', e2, rfl⟩ := e
    exact .cons e1 (ih e2)
omit X in
theorem some_all {g : γ → Option β} {P : γ → β → Prop} {l : List γ} (h : ∀ c ∈ l, ∃ z ∈ g c, P c z) : ∃ m ∈ l.mapM g, List.Forall₂ P l m := by
  induction l with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons c l ih =>
    obtain ⟨z, e, hz⟩ := h c (by simp)
    obtain ⟨m, e', hm⟩ := ih fun c h' => h c (by simp [h'])
    exact ⟨z :: m, by simp [List.mapM_cons, Option.mem_def.1 e, Option.mem_def.1 e'], .cons hz hm⟩
omit X in
theorem at_range {P : ℕ → β → Prop} {n : ℕ} {m : List β} (h : List.Forall₂ P (List.range n) m) :
    m.length = n ∧ ∀ i (hi : i < m.length), P i m[i] := by
  have hl := h.length_eq
  refine ⟨by simpa using hl.symm, fun i hi => ?_⟩
  simpa using (List.forall₂_iff_get.1 h).2 i (by omega) hi
omit X in
/-- A loop from 0 whose turn i appends piece i to the reading of its state. -/
theorem appends {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (abs : σ → List β) (m : List (List β)) (J : ℕ → σ → Prop)
    (n : Usize) (s : σ) (hn : n.val = m.length) (h0 : J 0 s)
    (hs : ∀ (i : Usize) it it' x (h : i.val < m.length), nextOf it = ok (some i, it') → J i.val x →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ abs x' = abs x ++ m[i.val] ∧ J (i.val + 1) x' ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => abs r = abs s ++ m.flatten ∧ J m.length r ⦄ := by
  refine index_loop body (fun i x => abs x = abs s ++ (m.take i).flatten ∧ J i x) _ 0#usize n s (by simp) ⟨by simp, h0⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' x (by omega) e h2) ?_
    rintro _ ⟨x', rfl, h3, h4⟩
    exact ⟨x', rfl, by rw [h3, h1, List.take_add_one, List.getElem?_eq_getElem (by omega), List.flatten_append]; simp, h4⟩
  · rintro it it' x e ⟨h1, h2⟩
    refine spec_mono (hd it it' x e) ?_
    rintro _ rfl
    exact ⟨x, rfl, by rw [h1, hn]; simp, hn ▸ h2⟩
omit X in
/-- A loop from 0 whose turn i pushes item i. -/
theorem pushes (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α))) (abs : α → β)
    (m : List β) (n : Usize) (s : alloc.vec.Vec α) (hn : n.val = m.length)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec α) (h : i.val < m.length), nextOf it = ok (some i, it') → x.val.length = s.val.length + i.val →
      body (it, x) ⦃ r => ∃ x' a, r = cont (it', x') ∧ x'.val = x.val ++ [a] ∧ abs a = m[i.val] ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => r.val.map abs = s.val.map abs ++ m ⦄ := by
  refine spec_mono (appends body (·.val.map abs) (m.map ([·])) (fun i x => x.val.length = s.val.length + i) n s (by simpa) rfl ?_ hd) ?_
  · intro i it it' x h e hx
    refine spec_mono (hs i it it' x (by simpa using h) e hx) ?_
    rintro _ ⟨x', a, rfl, h1, h2⟩
    exact ⟨x', rfl, by simp [h1, h2], by simp [h1, hx]; omega⟩
  · rintro r ⟨h, -⟩
    rw [h, ← List.flatMap_def, List.flatMap_singleton']
end

omit X in
theorem Below.max (B : Below) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, B.words]

/-! ## The reads -/
theorem still_rid : Still rid := .reads _ _
theorem still_preparers : Still preparers := .reads _ _
theorem still_terms : Still terms := .reads _ _
theorem still_count (w) : Still (count w) := .reads _ _
theorem still_bits (w) : Still (bits w) := .reads _ _
theorem still_residues (m w) : Still (residues m w) := .reads _ _
theorem bits_eq {w r l t} (e : bits w r = some (l, t)) : ∃ s, X.run_bits r w = ok s ∧ s.val = l ∧ l.length < lanes := by
  obtain ⟨s, e', g, -⟩ := run_reads.1 e
  unfold someWords at g
  split at g
  · cases g; exact ⟨s, e', rfl, ‹_›⟩
  · cases g
theorem residues_eq {m w r l t} (e : residues m w r = some (l, t)) : ∃ s, X.run_residues r w = ok s ∧ nats s.val = l := by
  obtain ⟨s, e', g, -⟩ := run_reads.1 e
  unfold someUnder at g
  split at g
  · cases g; exact ⟨s, e', rfl⟩
  · cases g
omit X in
theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {b} (e : (x >>= f) = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  induction x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using e⟩
  | vis i k => have := congrArg Result.match e; simp at this
  | div => have := congrArg Result.match e; simp at this
theorem terms_eq {r a t} (e : terms r = some (a, t)) : ∃ p, X.run_plan r = ok p ∧ X.plan_terms p = ok a := by
  obtain ⟨s, e, g, -⟩ := run_reads.1 e
  cases g; exact bind_ok e
theorem preparers_eq {r a t} (e : preparers r = some (a, t)) : ∃ p y, X.run_plan r = ok p ∧ X.plan_parties p = ok y ∧ y.preparers = a := by
  obtain ⟨s, e', g, -⟩ := run_reads.1 e
  cases g
  obtain ⟨p, e1, e2⟩ := bind_ok e'
  exact ⟨p, s, e1, e2, rfl⟩
theorem count_eq {w r a t} (e : count w r = some (a, t)) : ∃ p k, X.run_plan r = ok p ∧ X.plan_count p w = ok k ∧ k.val = a ∧ a < lanes := by
  obtain ⟨s, e, g, -⟩ := run_reads.1 e
  obtain ⟨p, e1, e2⟩ := bind_ok e
  exact ⟨p, s, e1, e2, under_eq.1 g⟩

end Refine.Yedoma.Proof.Batch
