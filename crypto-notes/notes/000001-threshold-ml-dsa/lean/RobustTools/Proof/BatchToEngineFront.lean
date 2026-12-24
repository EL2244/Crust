import RobustTools.Proof.BatchToPlan
import RobustTools.Proof.TalliesDefs
/-! Two cores under one order of acts: if each act of the one follows the act of the other up to a mark, so does each call. -/
noncomputable section
namespace RobustTools.Proof.Batch.Engine
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen] {E : Extra G}

/-- Equal up to the mark. -/
abbrev Upto {α β : Type} (bad : β → Prop) (P : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop := Coupled (fun a b => bad b ∨ P a b) 1 0 p p'

section General
variable {α β α' β' : Type} {bad : β → Prop} {bad' : β' → Prop} {P : α → β → Prop} {P' : α' → β' → Prop}
theorem Upto.bind {p : PMF α} {p' : PMF β} {f : α → PMF α'} {f' : β → PMF β'} (c : Upto bad P p p')
    (k : ∀ a b, P a b → Upto bad' P' (f a) (f' b)) (stay : ∀ b, bad b → ∀ y ∈ (f' b).support, bad' y) : Upto bad' P' (p.bind f) (p'.bind f') := by
  have := Coupled.bind (f := f) (f' := f') (Rel₂ := fun a b => bad' b ∨ P' a b) c fun a b e =>
    e.elim (fun h => .of_forall _ fun y hy _ => .inl (stay b h y hy)) (k a b)
  rwa [mul_one, add_zero] at this
theorem Upto.map {p : PMF α} {p' : PMF β} (f : α → α') (f' : β → β') (c : Upto bad P p p') (k : ∀ a b, P a b → bad' (f' b) ∨ P' (f a) (f' b))
    (stay : ∀ b, bad b → bad' (f' b)) : Upto bad' P' (p.map f) (p'.map f') :=
  Coupled.map (c.mono (fun a b e => e.elim (fun h => .inl (stay b h)) (k a b)) le_rfl le_rfl)
theorem Upto.mono {p : PMF α} {p' : PMF β} {P₂ : α → β → Prop} (c : Upto bad P p p') (k : ∀ a b, P a b → bad b ∨ P₂ a b) : Upto bad P₂ p p' :=
  Coupled.mono c (fun a b e => e.elim .inl (k a b)) le_rfl le_rfl
theorem Upto.one {a : α} {b : β} (k : bad b ∨ P a b) : Upto bad P (.pure a) (.pure b) := Coupled.pure k
/-- The left side stands still. -/
theorem Upto.still {a : α} {p' : PMF β} (k : ∀ b ∈ p'.support, bad b ∨ P a b) : Upto bad P (.pure a) p' := fun F F' h1 h => by
  rw [one_mul, add_zero, mean_pure]
  exact le_mean _ fun b hb => h a b (k b hb)
theorem Upto.all {p : PMF α} {p' : PMF β} (k : ∀ b ∈ p'.support, bad b) : Upto bad P p p' := .of_forall _ fun b hb _ => .inl (k b hb)
/-- Both sides are images of one distribution. -/
theorem Upto.joint {γ : Type} (μ : PMF γ) (f : γ → α) (g : γ → β) (k : ∀ z ∈ μ.support, bad (g z) ∨ P (f z) (g z)) :
    Upto bad P (μ.map f) (μ.map g) := fun F F' _ h => by
  rw [one_mul, add_zero, mean_map, mean_map]
  exact mean_mono _ fun z hz => h _ _ (k z hz)
theorem joint {γ : Type} (μ : PMF γ) (f : γ → α) (g : γ → β) (k : ∀ z ∈ μ.support, P (f z) (g z)) : Coupled P 1 0 (μ.map f) (μ.map g) :=
  Coupled.mono (Upto.joint (bad := fun _ => False) μ f g fun z hz => .inr (k z hz)) (fun _ _ e => e.resolve_left id) le_rfl le_rfl
end General

variable {Q Q' τ τ' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q') → σ' → PMF (R' x × σ'))
  (Rel : τ → σ → τ' → σ' → Prop) (bad : τ' → Prop) (Dead : Course G → τ' → Prop)
/-- An act with an answer and a new state. -/
def Act {A : Type} (x' : τ') (p : Prog Q R (A × τ)) (p' : Prog Q' R' (A × τ')) (s : σ) (s' : σ') : Prop :=
  Upto (fun r => bad r.1.2) (fun r r' => r.1.1 = r'.1.1 ∧ Rel r.1.2 r.2 r'.1.2 r'.2 ∧ ∀ u, Dead u x' → Dead u r'.1.2) (lawWith h p s) (lawWith h' p' s')
/-- A program that keeps the states of both cores. -/
def Same {A : Type} (x : τ) (x' : τ') (p : Prog Q R A) (p' : Prog Q' R' A) : Prop := ∀ s s', Rel x s x' s' →
  Coupled (fun r r' => r.1 = r'.1 ∧ Rel x r.2 x' r'.2) 1 0 (lawWith h p s) (lawWith h' p' s')

structure Follows (hash : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)) (hash' : E.Hash → Prog Q R G.Dg) (k : E.Core Q R τ)
    (hash₂ : (z : G.Hash) → Prog Q' R' (Setting.Hash.Ans G z)) (hash₂' : E.Hash → Prog Q' R' G.Dg) (k' : E.Core Q' R' τ') : Prop where
  hash : ∀ z x x', Same h h' Rel x x' (hash z) (hash₂ z)
  hash' : ∀ z x x', Same h h' Rel x x' (hash' z) (hash₂' z)
  result : ∀ i n x x', Same h h' Rel x x' (k.result i n x) (k'.result i n x')
  fix : ∀ a b x s x' s', Rel x s x' s' → Act h h' Rel bad Dead x' (((), ·) <$> k.fix a b x) (((), ·) <$> k'.fix a b x') s s'
  draw : ∀ i x s x' s', Rel x s x' s' → Act h h' Rel bad Dead x' (k.draw i x) (k'.draw i x') s s'
  start : ∀ i a b x s x' s', Rel x s x' s' → Act h h' Rel bad Dead x' (k.start i a b x) (k'.start i a b x') s s'
  go : ∀ i n x s x' s', Rel x s x' s' → Act h h' Rel bad Dead x' (k.go i n x) (k'.go i n x') s s'
  reply : ∀ i n e x s x' s', Rel x s x' s' → Act h h' Rel bad Dead x' (k.reply i n e x) (k'.reply i n e x') s s'
  entry : ∀ m i n c u x s x' s', Rel x s x' s' → Act h h' Rel bad Dead x' (k.entry m i n c u x) (k'.entry m i n c u x') s s'
  finish : ∀ i n x s x' s', Rel x s x' s' → Act h h' Rel bad Dead x' (((), ·) <$> k.finish i n x) (((), ·) <$> k'.finish i n x') s s'
  shows : ∀ m i n u x s x' s', Rel x s x' s' → Upto (fun r => bad r.1.2) (fun r r' => r.1.1 = r'.1.1 ∧ Rel r.1.2 r.2 r'.1.2 r'.2 ∧
    (∀ u, Dead u x' → Dead u r'.1.2) ∧ Dead { u with phase := .dead } r'.1.2) (lawWith h (k.shows m i n u x) s) (lawWith h' (k'.shows m i n u x') s')
  pads : ∀ i r g u x s x' s', Rel x s x' s' → Dead u x' → k.pads i r g u x = k'.pads i r g u x'
/-- Each act keeps the mark. -/
structure Keeps (k : E.Core Q' R' τ') : Prop where
  fix : ∀ a b x, bad x → Leaves bad (k.fix a b x)
  draw : ∀ i x, bad x → Leaves (bad ·.2) (k.draw i x)
  start : ∀ i a b x, bad x → Leaves (bad ·.2) (k.start i a b x)
  go : ∀ i n x, bad x → Leaves (bad ·.2) (k.go i n x)
  reply : ∀ i n e x, bad x → Leaves (bad ·.2) (k.reply i n e x)
  entry : ∀ m i n c u x, bad x → Leaves (bad ·.2) (k.entry m i n c u x)
  finish : ∀ i n x, bad x → Leaves bad (k.finish i n x)
  shows : ∀ m i n u x, bad x → Leaves (bad ·.2) (k.shows m i n u x)

section Leaves
variable {α β : Type} {P : α → Prop} {P' : β → Prop}
theorem leaves_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact fun b => ih b (hp b)
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_seq (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P' (f a)) : Leaves P' (p >>= f) :=
  leaves_bind (leaves_true p) fun a _ => hf a
theorem leaves_map {p : Prog Q R α} {f : α → β} (hp : Leaves P p) (hf : ∀ a, P a → P' (f a)) : Leaves P' (f <$> p) := by
  rw [← bind_pure_comp]; exact leaves_bind hp hf
theorem leaves_any (p : Prog Q R α) {f : α → β} (hf : ∀ a, P' (f a)) : Leaves P' (f <$> p) := leaves_map (leaves_true p) fun a _ => hf a
theorem leaves_ite {c : Prop} [Decidable c] {p q : Prog Q R α} (hp : Leaves P p) (hq : Leaves P q) : Leaves P (if c then p else q) := by
  split_ifs <;> assumption
end Leaves

variable {h h' Rel bad Dead} {X : G.Profile} {hash : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)} {hash' : E.Hash → Prog Q R G.Dg}
  {k : E.Core Q R τ} {hash₂ : (z : G.Hash) → Prog Q' R' (Setting.Hash.Ans G z)} {hash₂' : E.Hash → Prog Q' R' G.Dg} {k' : E.Core Q' R' τ'}

theorem Same.via {Z A : Type} {V : Z → Type} {a : (z : Z) → Prog Q R (V z)} {a' : (z : Z) → Prog Q' R' (V z)} {x x'}
    (e : ∀ z, Same h h' Rel x x' (a z) (a' z)) (p : Prog Z V A) : Same h h' Rel x x' (p.via a) (p.via a') := fun s s' hs => by
  rw [lawWith_via, lawWith_via]
  exact (Tallies.until_foul (bad := fun _ => False) (Rel := fun s s' => Rel x s x' s') (fun _ _ b => b.elim)
    (fun z s s' hs => (e z s s' hs).mono (fun _ _ => .inr) le_rfl le_rfl) p hs).mono (fun _ _ e => e.resolve_left id) le_rfl le_rfl

theorem keeps_commits (K : Keeps bad k') (m : E.Mem) (i n c u) {x} (b : bad x) : Leaves (bad ·.2.2) (commits' X hash₂' k' m i n c u x) := by
  unfold commits'
  dsimp only
  split_ifs
  · exact leaves_bind (K.entry m i n c u x b) fun y hy => leaves_seq _ fun _ => hy
  · exact b

theorem keeps_front (K : Keeps bad k') (strict : Prop) (c : E.Call) (m : E.Mem) {x} (b : bad x) :
    Leaves (bad ·.2.2) (Extra.front X hash₂ hash₂' k' strict c (m, x)) := by
  have run (i n) (f : Course G → Prog Q' R' (E.Answer × E.Mem × τ')) (hf : ∀ u, Leaves (bad ·.2.2) (f u)) :
      Leaves (bad ·.2.2) ((m.runs i n).elim (pure (.refused, m, x)) f) := by
    cases m.runs i n
    exacts [b, hf _]
  rcases c with (z | z) | c
  · exact leaves_any _ fun _ => b
  · exact leaves_any _ fun _ => b
  cases c with
  | fix a a' => exact leaves_map (K.fix a a' x b) fun _ => id
  | draw i => exact leaves_map (K.draw i x b) fun _ => id
  | start i a a' =>
    refine leaves_bind (K.start i a a' x b) ?_
    rintro ⟨_ | ⟨n, y, rid⟩, x⟩ b
    exacts [b, leaves_map (keeps_commits K _ _ _ _ _ b) fun _ => id]
  | root i n ρ => exact run i n _ fun u => leaves_ite b b
  | list i n l =>
    exact run i n _ fun u => leaves_ite (leaves_seq _ fun r => leaves_ite b (leaves_ite b (leaves_ite (leaves_any _ fun _ => b)
      (leaves_seq _ fun _ => leaves_bind (K.go i n x b) fun _ => id)))) b
  | reply i n e =>
    refine run i n _ fun u => leaves_ite (leaves_ite b (leaves_bind (K.reply i n e x b) ?_)) b
    rintro ⟨_ | ⟨v, _ | y⟩, x⟩ b
    exacts [b, leaves_map (keeps_commits K _ _ _ _ _ b) fun _ => id, b]
  | ready i n pre =>
    exact run i n _ fun u => leaves_ite (leaves_seq _ fun r => leaves_ite (leaves_map (K.finish i n x b) fun _ => id) b) b
  | «open» i n => exact run i n _ fun u => leaves_ite (leaves_map (K.shows m i n u x b) fun _ => id) b
  | pads i n r => exact run i n _ fun u => leaves_ite b b
  | entry i n => exact run i n _ fun u => leaves_ite b b
  | result i n => exact leaves_any _ fun _ => b

/-- Each course that has opened is marked. -/
def Marked (Dead : Course G → τ' → Prop) (m : E.Mem) (x' : τ') : Prop := ∀ i n u, m.runs i n = some u → u.phase = .dead → Dead u x'
theorem Marked.put {m : E.Mem} {x' y' : τ'} (d : Marked Dead m x') (e : ∀ u, Dead u x' → Dead u y') (i n) {u : Course G}
    (hu : u.phase = .dead → Dead u y') : Marked Dead (m.put i n u) y' := fun j k w hw hp => by
  by_cases q : j = i ∧ k = n
  · obtain ⟨rfl, rfl⟩ := q
    obtain rfl : u = w := by simpa [Mem.put, Setting.put] using hw
    exact hu hp
  · refine e _ (d j k w ?_ hp)
    rw [← hw]
    by_cases q' : j = i
    · subst q'; simp [Mem.put, Setting.put, update_of_ne (fun z => q ⟨rfl, z⟩ : k ≠ n)]
    · simp [Mem.put, Setting.put, update_of_ne q']

/-- A call gives equal answers and memories, up to the mark. -/
def Call' {A : Type} (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q') → σ' → PMF (R' x × σ')) (Rel : τ → σ → τ' → σ' → Prop) (bad : τ' → Prop)
    (Dead : Course G → τ' → Prop) (p : Prog Q R (A × E.Mem × τ)) (p' : Prog Q' R' (A × E.Mem × τ')) (s : σ) (s' : σ') : Prop :=
  Upto (fun r => bad r.1.2.2) (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2.1 = r'.1.2.1 ∧ Rel r.1.2.2 r.2 r'.1.2.2 r'.2 ∧ Marked Dead r'.1.2.1 r'.1.2.2)
    (lawWith h p s) (lawWith h' p' s')

section Calls
variable {A B : Type} {s : σ} {s' : σ'} {x : τ} {x' : τ'}
theorem Call'.pure {a : A} {m : E.Mem} (r : Rel x s x' s') (d : Marked Dead m x') : Call' h h' Rel bad Dead (pure (a, m, x)) (pure (a, m, x')) s s' :=
  Coupled.pure (.inr ⟨rfl, rfl, r, d⟩)
theorem Call'.ite {c : Prop} [Decidable c] {p q : Prog Q R (A × E.Mem × τ)} {p' q' : Prog Q' R' (A × E.Mem × τ')}
    (a : c → Call' h h' Rel bad Dead p p' s s') (b : ¬ c → Call' h h' Rel bad Dead q q' s s') :
    Call' h h' Rel bad Dead (if c then p else q) (if c then p' else q') s s' := by
  split_ifs with e
  exacts [a e, b e]
theorem Call'.same {p : Prog Q R B} {p' : Prog Q' R' B} (e : Same h h' Rel x x' p p') (r : Rel x s x' s') {f : B → Prog Q R (A × E.Mem × τ)}
    {f' : B → Prog Q' R' (A × E.Mem × τ')} (k : ∀ b s s', Rel x s x' s' → Call' h h' Rel bad Dead (f b) (f' b) s s') :
    Call' h h' Rel bad Dead (p >>= f) (p' >>= f') s s' := by
  unfold Call'
  rw [lawWith_seq, lawWith_seq]
  exact Upto.bind (bad := fun _ => False) ((e s s' r).mono (fun _ _ => .inr) le_rfl le_rfl)
    (fun a b e => by rw [← e.1]; exact k _ _ _ e.2) fun _ b => b.elim
theorem Call'.act {p : Prog Q R (B × τ)} {p' : Prog Q' R' (B × τ')} {D : B × τ' → Prop}
    (e : Upto (fun r => bad r.1.2) (fun r r' => r.1.1 = r'.1.1 ∧ Rel r.1.2 r.2 r'.1.2 r'.2 ∧ D r'.1) (lawWith h p s) (lawWith h' p' s'))
    {f : B × τ → Prog Q R (A × E.Mem × τ)} {f' : B × τ' → Prog Q' R' (A × E.Mem × τ')}
    (k : ∀ b y y' s s', Rel y s y' s' → D (b, y') → Call' h h' Rel bad Dead (f (b, y)) (f' (b, y')) s s')
    (stay : ∀ r, bad r.2 → Leaves (bad ·.2.2) (f' r)) : Call' h h' Rel bad Dead (p >>= f) (p' >>= f') s s' := by
  unfold Call'
  rw [lawWith_seq, lawWith_seq]
  refine Upto.bind e ?_ fun r b => lawWith_leaves (stay _ b) _
  rintro ⟨⟨b, y⟩, s⟩ ⟨⟨_, y'⟩, s'⟩ ⟨rfl, r, d⟩
  exact k b y y' s s' r d
theorem Call'.act' {p : Prog Q R (B × τ)} {p' : Prog Q' R' (B × τ')} (e : Act h h' Rel bad Dead x' p p' s s')
    {f : B × τ → Prog Q R (A × E.Mem × τ)} {f' : B × τ' → Prog Q' R' (A × E.Mem × τ')}
    (k : ∀ b y y' s s', Rel y s y' s' → (∀ u, Dead u x' → Dead u y') → Call' h h' Rel bad Dead (f (b, y)) (f' (b, y')) s s')
    (stay : ∀ r, bad r.2 → Leaves (bad ·.2.2) (f' r)) : Call' h h' Rel bad Dead (p >>= f) (p' >>= f') s s' :=
  .act (D := fun y => ∀ u, Dead u x' → Dead u y.2) e k stay
theorem Call'.map {p : Prog Q R (B × E.Mem × τ)} {p' : Prog Q' R' (B × E.Mem × τ')} (e : Call' h h' Rel bad Dead p p' s s') (f : B → A) :
    Call' h h' Rel bad Dead ((fun r => (f r.1, r.2)) <$> p) ((fun r => (f r.1, r.2)) <$> p') s s' := by
  unfold Call'
  rw [lawWith_map, lawWith_map]
  exact Upto.map _ _ e (fun a b k => .inr ⟨congrArg f k.1, k.2⟩) fun _ => id
end Calls

variable (F : Follows h h' Rel bad Dead hash hash' k hash₂ hash₂' k') (K : Keeps bad k') {s : σ} {s' : σ'} {x : τ} {x' : τ'} {m : E.Mem}
include F K
omit K in
theorem call_commits (r : Rel x s x' s') (d : Marked Dead m x') (i n c) {u : Course G} (hu : u.phase ≠ .dead) :
    Call' h h' Rel bad Dead (commits' X hash' k m i n c u x) (commits' X hash₂' k' m i n c u x') s s' :=
  .ite (fun _ => .act' (F.entry m i n c u x s x' s' r) (fun _ _ _ _ _ r e => .same (.via (fun z => F.hash' _ _ _) _) r
    fun _ _ _ r => .pure r (d.put e i n fun q => absurd q hu)) fun _ b => leaves_seq _ fun _ => b)
    fun _ => .pure r (d.put (fun _ => id) i n nofun)

theorem call_front (strict : Prop) (c : E.Call) (r : Rel x s x' s') (d : Marked Dead m x') :
    Call' h h' Rel bad Dead (Extra.front X hash hash' k strict c (m, x)) (Extra.front X hash₂ hash₂' k' strict c (m, x')) s s' := by
  have no : Call' h h' Rel bad Dead (pure (Answer.refused (E := E), m, x)) (pure (.refused, m, x')) s s' := .pure r d
  have run (i n) (f : Course G → Prog Q R (E.Answer × E.Mem × τ)) (f' : Course G → Prog Q' R' (E.Answer × E.Mem × τ'))
      (hf : ∀ u, m.runs i n = some u → Call' h h' Rel bad Dead (f u) (f' u) s s') :
      Call' h h' Rel bad Dead ((m.runs i n).elim (pure (.refused, m, x)) f) ((m.runs i n).elim (pure (.refused, m, x')) f') s s' := by
    cases e : m.runs i n
    exacts [no, hf _ e]
  rcases c with (z | z) | c
  · simp only [Extra.front, ← bind_pure_comp]; exact .same (F.hash z x x') r fun _ _ _ r => .pure r d
  · simp only [Extra.front, ← bind_pure_comp]; exact .same (F.hash' z x x') r fun _ _ _ r => .pure r d
  cases c with
  | fix a a' =>
    have := Call'.act' (A := E.Answer) (F.fix a a' x s x' s' r) (f := fun y => pure (.done, m, y.2)) (f' := fun y => pure (.done, m, y.2))
      (fun _ _ _ _ _ r e => .pure r fun i n u a b => e _ (d i n u a b)) fun _ => id
    simpa only [Extra.front, bind_map_left, bind_pure_comp, Functor.map_map] using this
  | draw i =>
    simp only [Extra.front, ← bind_pure_comp]
    exact .act' (F.draw i x s x' s' r) (fun _ _ _ _ _ r e => .pure r fun i n u a b => e _ (d i n u a b)) fun _ => id
  | start i a a' =>
    refine .act' (F.start i a a' x s x' s' r) ?_ ?_
    · rintro (_ | ⟨n, y, rid⟩) y y' s s' r e
      · exact .pure r fun i n u a b => e _ (d i n u a b)
      · exact (call_commits F r (fun i n u a b => e _ (d i n u a b)) i n false (by simp)).map (Answer.started rid)
    · rintro ⟨_ | ⟨n, y, rid⟩, x⟩ b
      exacts [b, leaves_map (keeps_commits K _ _ _ _ _ b) fun _ => id]
  | root i n ρ => exact run i n _ _ fun u _ => .ite (fun _ => .pure r d) fun _ => no
  | list i n l =>
    refine run i n _ _ fun u _ => .ite (fun _ => .same (.via (fun z => F.hash' _ _ _) _) r fun t s s' r => .ite (fun _ => .pure r d) fun _ =>
      .ite (fun _ => .pure r (Marked.put d (fun _ => id) i n fun q => ?_)) fun _ => .ite (fun _ => ?_) fun _ => ?_) fun _ => no
    · dsimp only at q; split_ifs at q
    · simp only [latches, Functor.map_map]
      simp only [← bind_pure_comp]
      exact .same (.via (fun z => F.hash' _ _ _) _) r fun _ _ _ r => .pure r (Marked.put d (fun _ => id) i n nofun)
    · simp only [latches, bind_map_left]
      exact .same (.via (fun z => F.hash' _ _ _) _) r fun _ _ _ r => .act' (F.go i n x _ x' _ r)
        (fun _ _ _ _ _ r e => .pure r (Marked.put d e i n nofun)) fun _ => id
  | reply i n e =>
    refine run i n _ _ fun u _ => .ite (fun hu => .ite (fun _ => .pure r (d.put (fun _ => id) i n nofun)) fun _ =>
      .act' (F.reply i n e x s x' s' r) ?_ ?_) fun _ => no
    · rintro (_ | ⟨v, _ | y⟩) y y' s s' r e
      · exact .pure r (d.put e i n nofun)
      · exact (call_commits F r (fun i n u a b => e _ (d i n u a b)) i n true (by simp)).map Answer.commit
      · exact .pure r (d.put e i n fun q => by rw [show u.phase = .dead from q] at hu; cases hu)
    · rintro ⟨_ | ⟨v, _ | y⟩, x⟩ b
      exacts [b, leaves_map (keeps_commits K _ _ _ _ _ b) fun _ => id, b]
  | ready i n pre =>
    refine run i n _ _ fun u _ => .ite (fun _ => ?_) fun _ => no
    simp only [latches, bind_map_left]
    refine .same (.via (fun z => F.hash' _ _ _) _) r fun t s s' r => .ite (fun _ => ?_) fun _ => .pure r d
    have := Call'.act' (A := E.Answer) (F.finish i n x s x' s' r)
      (f := fun y => pure (.done, Mem.put { m with locks := t.2 } i n { u with phase := .ready }, y.2))
      (f' := fun y => pure (.done, Mem.put { m with locks := t.2 } i n { u with phase := .ready }, y.2))
      (fun _ _ _ _ _ r e => .pure r (Marked.put d e i n nofun)) fun _ => id
    simpa only [bind_map_left, bind_pure_comp, Functor.map_map] using this
  | «open» i n =>
    refine run i n _ _ fun u _ => .ite (fun _ => ?_) fun _ => no
    simp only [← bind_pure_comp]
    exact .act (D := fun y => (∀ u, Dead u x' → Dead u y.2) ∧ Dead { u with phase := .dead } y.2) (F.shows m i n u x s x' s' r)
      (fun _ _ _ _ _ r e => .pure r (d.put e.1 i n fun _ => e.2)) fun _ => id
  | pads i n t =>
    refine run i n _ _ fun u hu => .ite (fun q => ?_) fun _ => no
    rw [F.pads i t _ u x s x' s' r (d i n u hu q.1)]
    exact .pure r d
  | entry i n => exact run i n _ _ fun u _ => .ite (fun _ => .pure r d) fun _ => no
  | result i n => simp only [Extra.front, ← bind_pure_comp]; exact .same (F.result i n x x') r fun _ _ _ r => .pure r d

omit F in
theorem stay_front (strict : Prop) (c : E.Call) (t : (E.Mem × τ') × σ') (b : bad t.1.2) :
    ∀ r ∈ (under h' (Extra.front X hash₂ hash₂' k' strict) c t).support, bad r.2.1.2 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves (keeps_front K strict c t.1.1 b) _ y hy

/-- The whole run. -/
theorem run_front (strict : Prop) {α : Type} (A : Prog E.Call (Call.Ans E) α) (r : Rel x s x' s') {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    mean (lawWith (under h (Extra.front X hash hash' k strict)) A ((.start, x), s)) (fun r => g r.1) ≤
      mean (lawWith (under h' (Extra.front X hash₂ hash₂' k' strict)) A ((.start, x'), s')) fun r => if bad r.2.1.2 then 1 else g r.1 := by
  have := Tallies.until_foul (bad := fun t : (E.Mem × τ') × σ' => bad t.1.2) (h := under h (Extra.front X hash hash' k strict))
    (Rel := fun (t : (E.Mem × τ) × σ) t' => t.1.1 = t'.1.1 ∧ Rel t.1.2 t.2 t'.1.2 t'.2 ∧ Marked Dead t'.1.1 t'.1.2)
    (stay_front K strict) (fun c ⟨⟨m, x⟩, s⟩ ⟨⟨_, x'⟩, s'⟩ ⟨e, r, d⟩ => by
      obtain rfl : m = _ := e
      exact Coupled.map (call_front F K strict c r d)) A (s := ((.start, x), s)) (t := ((.start, x'), s')) ⟨rfl, r, nofun⟩
  have := this (fun r => g r.1) (fun r => if bad r.2.1.2 then 1 else g r.1) (fun _ => hg _) fun a b e => by
    split_ifs with q
    exacts [hg _, by rw [(e.resolve_left q).1]]
  rwa [one_mul, add_zero] at this

end RobustTools.Proof.Batch.Engine
