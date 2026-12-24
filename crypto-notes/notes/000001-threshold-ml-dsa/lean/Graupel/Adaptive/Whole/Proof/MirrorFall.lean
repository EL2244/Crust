import Graupel.Adaptive.Whole.Proof.MirrorTidy
/-! # Oracle calls and corruptions -/
noncomputable section
namespace Graupel.Falls.Mirror.World
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Memory Content Fixed Grows)
variable {E : Evaluator} {G : World E} {l : List (HashInput E)} {A : Set (Digest × Attempt)} {m m' : Memory E} {γ : Gate.Record} {α : Type}

/-- Oracle calls get the values of the real game's table and leave the memory as it is. -/
theorem ora_run (keeps : Keeps) (reads : Reads) (apart : Apart G.F l) (calm : m.falling = none) (tidy : Tidy m) {p : Prog Query Query.Ans α}
    (n : NoDraw p) : ∀ {γ}, G.Low l A m γ → ∃ γ', go G.below (p.via fun z => wide (.ora z)) (m, γ) = (eval G.D.query p, m, γ') ∧
      G.Low l A m γ' := by
  induction p with
  | ret a => exact fun h => ⟨_, rfl, h⟩
  | draw p k ih => exact n.elim
  | ask z k ih =>
    intro γ h
    have a := keeps E G l A m γ (.ora z) apart h ⟨calm, tidy⟩
    obtain ⟨b, c⟩ := reads E G l A m γ z apart h
    rw [a.flags.2.1, ← h.flags.2.1] at c
    rw [c] at a
    obtain ⟨γ', d, e⟩ := ih (G.D.query z) (n _) a
    refine ⟨γ', ?_, e⟩
    refine (go_bind _ (wide (.ora z)) _ _).trans ?_
    rw [go_wide, b, ← Prod.eta (G.ask m γ (.ora z)).2, c]
    exact d
attribute [local irreducible] go ans
theorem bare_still (good : Wide.Good G.P m) (j z) : let m' := (G.ask m γ (.bare j z)).2.1
    Still m m' ∧ m'.settled = m.settled ∧ (m.falling = some j → ∀ y ∈ m.slot j z, ∀ h ∈ Wide.handle none y.no, m'.opened h) := by
  have g := good.grows (G.ask_step m γ (.bare j z))
  revert g; rw [ask, ans_bare]; split
  · rename_i y h e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨y, e1, h, e2, rfl, rfl⟩ := e
    split_ifs with f <;> intro g
    · exact ⟨⟨g, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ y' a h' b => by cases e1.symm.trans a; cases e2.symm.trans b; simp⟩
    · exact ⟨.refl m, rfl, fun c y' a h' b => by cases e1.symm.trans a; cases e2.symm.trans b; exact by_contra fun n => f ⟨c, n⟩⟩
  · rename_i e
    exact fun _ => ⟨.refl m, rfl, fun _ y a h b => by simp [Option.mem_def.1 a, Option.mem_def.1 b] at e⟩
/-- An input in use has a sender that committed on its attempt. -/
theorem origin (good : Wide.Good G.P m) {x} (h : x ∈ m.book.seen) : ∃ j, (m.tries j x.batch x.attempt).fixed.isSome ∧
    m.input G.P j x.batch x.attempt x.masked = some x ∧ G.T ≤ #x.set := by
  obtain ⟨j, u⟩ := good.pads.used x h
  have s := good.pads.sent x j u
  have of {u} (e : m.at' j x.batch x.attempt = some u) : (m.tries j x.batch x.attempt).fixed.isSome ∧ G.T ≤ #x.set :=
    ⟨Option.isSome_of_mem (Wide.at'_data e).2.2.2.2, (good.slots.signer (Wide.at'_data e).2.2.2.1).2⟩
  unfold Memory.Sent at s
  split_ifs at s with w
  · cases e : m.settled x.batch x.attempt with
    | none => simp [e] at s
    | some H =>
      obtain ⟨-, -, -, -, W, -, -, t⟩ := good.pads.settled e
      obtain ⟨y, t, -⟩ := Option.map_eq_some_iff.1 (t j (by simpa [e] using s))
      obtain ⟨-, -, -, ⟨u', e', -⟩, -⟩ := good.chain.asked t
      exact ⟨j, (of e').1, (by cases x <;> first | rfl | cases w), (of e').2⟩
  · obtain ⟨y, e⟩ : ∃ y, m.live j x.batch x.attempt = some y := by
      have := s.1
      generalize x.masked = k at this w
      cases k <;> simp only [Memory.input, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at this
      exacts [(w rfl).elim, this.imp fun _ h => h.1, this.imp fun _ h => h.1, this.imp fun _ h => h.1]
    obtain ⟨u', -, -, -, e', -⟩ := Memory.live_eq.1 e
    exact ⟨j, (of e').1, s.1, (of e').2⟩
theorem Still.input {m m' : Memory E} (g : Still m m') (j B a k) : m'.input G.P j B a k = m.input G.P j B a k := by
  cases k <;> simp only [Memory.input, g.live, g.tries]
theorem sync_still (low : G.Low l A m γ) {i} (f : m.falling = some i) (j B a k) : let m' := (G.ask m γ (.sync j B a k)).2.1
    Still m m' ∧ m'.settled = m.settled ∧ m'.book.seen = m.book.seen ∧ ∀ x ∈ m.input G.P j B a k, x ∈ m.book.seen →
      (k = .lock → ∀ z ∈ m.input G.P j B a .response, i ∉ m.book.honest Wide.Input.set z) → i ∉ m'.book.honest Wide.Input.set x := by
  have g := low.good.grows (G.ask_step m γ (.sync j B a k))
  revert g; rw [ask, ans_sync]; split
  · rename_i i' x e e'
    cases f.symm.trans e
    have gone : i ∉ (m.book.drop Wide.Input.set x i).honest Wide.Input.set x := by simp [Book.honest, Book.drop_out]
    dsimp only
    by_cases c : x ∈ m.book.seen ∧ i ∈ m.book.honest Wide.Input.set x ∧ ((m.book.honest Wide.Input.set x).erase i).Nonempty ∧
      (k = .lock → ∀ z ∈ m.input G.P j B a .response, i ∉ m.book.honest Wide.Input.set z)
    all_goals first | rw [if_pos c] | rw [if_neg c]
    all_goals intro g
    · have plain : ∀ fr, let m' : Memory E := { m with book := m.book.drop Wide.Input.set x i, freed := fr }; Grows m m' →
          Still m m' ∧ m'.settled = m.settled ∧ m'.book.seen = m.book.seen ∧ ∀ y ∈ m.input G.P j B a k, y ∈ m.book.seen →
          (k = .lock → ∀ z ∈ m.input G.P j B a .response, i ∉ m.book.honest Wide.Input.set z) → i ∉ m'.book.honest Wide.Input.set y :=
        fun fr g => ⟨⟨g, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, fun y u _ _ => by cases e'.symm.trans u; exact gone⟩
      revert g; dsimp only; split
      · split_ifs
        · obtain ⟨fr, -, q⟩ := Wide.note_eq (Wide.plain G.P G.κ tools) { m with book := m.book.drop Wide.Input.set _ i } B a _ _ _
          rw [note, q]; exact plain fr
        · exact plain _
      · exact plain _
    · refine ⟨.refl m, rfl, rfl, fun y u s p q => c ?_⟩
      cases e'.symm.trans u
      obtain ⟨-, -, -, n⟩ := origin low.good s
      obtain ⟨k', hk⟩ := low.honest n
      refine ⟨s, q, ⟨k', mem_erase.2 ⟨fun e => (mem_sdiff.1 hk).2 (e ▸ low.good.pads.falling i f), mem_sdiff.2 ⟨(mem_sdiff.1 hk).1,
        fun o => (mem_sdiff.1 hk).2 (mem_inter.1 (low.good.pads.out _ o)).1⟩⟩⟩, p⟩
  · rename_i n
    exact fun _ => ⟨.refl m, rfl, rfl, fun x u => (n _ _ f u).elim⟩
theorem honest_down (g : Grows m m') {x i} (s : x ∈ m.book.seen) (h : i ∉ m.book.honest Wide.Input.set x) :
    i ∉ m'.book.honest Wide.Input.set x := fun q => h (sdiff_subset_sdiff Subset.rfl (g.book.out x s) q)
/-- The four requests on the inputs of one attempt. -/
theorem sync_four (keeps : Keeps) (apart : Apart G.F l) (low : G.Low l A m γ) {i} (f : m.falling = some i) (j B a) :
    let r := (go G.below ([Masked.w, .value, .response, .lock].forM fun k => wide (.sync j B a k)) (m, γ)).2
    G.Low l A r.1 r.2 ∧ Still m r.1 ∧ r.1.settled = m.settled ∧ r.1.book.seen = m.book.seen ∧
      ∀ k, ∀ x ∈ m.input G.P j B a k, x ∈ m.book.seen → i ∉ r.1.book.honest Wide.Input.set x := by
  have := go_forM G.below (f := fun k => wide (.sync j B a k)) (fun left t => G.Low l A t.1 t.2 ∧ Still m t.1 ∧ t.1.settled = m.settled ∧
      t.1.book.seen = m.book.seen ∧ left <:+ [Masked.w, .value, .response, .lock] ∧
      ∀ k ∉ left, ∀ x ∈ m.input G.P j B a k, x ∈ m.book.seen → i ∉ t.1.book.honest Wide.Input.set x)
    (fun k left ⟨m₁, γ₁⟩ ⟨h1, h2, h3, h4, h5, h6⟩ => by
      obtain ⟨s1, s2, s3, s4⟩ := sync_still h1 (h2.falling.trans f) j B a k
      rw [go_wide]
      refine ⟨keeps _ G l A m₁ γ₁ _ apart h1 trivial, h2.trans s1, s2.trans h3, s3.trans h4, (List.suffix_cons ..).trans h5,
        fun k' n x u s => ?_⟩
      by_cases c : k' = k
      · subst c
        refine s4 x (Still.input h2 .. ▸ u) (h4 ▸ s) fun e z v => ?_
        subst e
        rw [Still.input h2] at v
        refine h6 .response (fun q => ?_) z v ?_
        · simp only [List.suffix_cons_iff, List.cons.injEq, reduceCtorEq, false_and, false_or, true_and, List.suffix_nil, or_false] at h5
          simp [h5] at q
        · simp only [Memory.input, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at v
          obtain ⟨y, a1, w, a2, rfl⟩ := v
          exact low.good.pads.seen (low.good.pads.closed a2 a1).2
      · exact honest_down s1.grows (h4 ▸ s) (h6 k' (fun q => (List.mem_cons.1 q).elim c n) x u s)) _ (s := (m, γ))
    ⟨low, .refl m, rfl, rfl, List.suffix_rfl, fun k n => absurd (by cases k <;> simp) n⟩
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, fun k => this.2.2.2.2.2 k nofun⟩
variable {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N}
theorem noDraw_falling (g : Notes E) (p : Secrets) : NoDraw (falling G.F g p) :=
  noDraw_bind (noDraw_map _ (noDraw_call _)) fun _ => noDraw_bind (noDraw_forM (fun _ => noDraw_call _) _) fun _ =>
    noDraw_bind (noDraw_forM (fun _ => noDraw_call _) _) fun _ => noDraw_bind (noDraw_forM noDraw_tidy _) fun _ =>
    noDraw_bind (noDraw_forM (fun _ => noDraw_forM (fun _ => noDraw_call _) _) _) fun _ => noDraw_bind (noDraw_map _ (noDraw_call _)) fun _ =>
      noDraw_via (noDraw_history ..) fun x => noDraw_via (by cases x <;> first | exact noDraw_call _ | trivial) fun _ => noDraw_call _
theorem via_twice {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (p : Prog Q R α) (f : (x : Q) → Prog Q' R' (R x))
    (g : (x : Q') → Prog Q'' R'' (R' x)) : (p.via f).via g = p.via fun x => (f x).via g := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (Hop.via_bind g (f x) _).trans (congrArg _ (funext ih))
theorem go_step {Q σ β : Type} {R : Q → Type} {f : (x : Q) → σ → R x × σ} {p : Prog Q R α} {k : α → Prog Q R β} {s a t}
    (e : go f p s = (a, t)) : go f (p >>= k) s = go f (k a) t := by rw [go_bind, e]
theorem Opens.keep (o : Opens m fun _ _ _ => False) (g : Still m m') (s : m'.settled = m.settled) : Opens m' fun _ _ _ => False :=
  o.step g s fun _ _ _ _ _ _ _ c => c.elim
section
variable (keeps : Keeps) (apart : Apart G.F l) (low : G.Low l A m γ) {i : Party} (f : m.falling = some i)
include keeps apart low f
/-- The commitments of the corrupted party are opened. -/
theorem bare_all (o : Opens m fun _ _ _ => False) {L : List (ℕ × Input × Seed)} (all : ∀ z, (m.slot i z).isSome → ∃ y ∈ L, y.2.2 = z) :
    ∃ t, go G.below (L.forM fun y => wide (.bare i y.2.2)) (m, γ) = ((), t) ∧ G.Low l A t.1 t.2 ∧ Still m t.1 ∧
      (Opens t.1 fun _ _ _ => False) ∧ ∀ z, ∀ y ∈ m.slot i z, ∀ k ∈ Wide.handle none y.no, t.1.opened k := by
  have b := go_forM G.below (f := fun y : ℕ × Input × Seed => wide (.bare i y.2.2)) (fun rest t => G.Low l A t.1 t.2 ∧ Still m t.1 ∧
      (Opens t.1 fun _ _ _ => False) ∧ ∀ z, ∀ y ∈ m.slot i z, ∀ k ∈ Wide.handle none y.no, t.1.opened k ∨ ∃ e ∈ rest, e.2.2 = z)
    (fun e rest ⟨m₂, γ₂⟩ ⟨h1, h2, h3, h4⟩ => by
      obtain ⟨s1, s2, s3⟩ := bare_still (γ := γ₂) h1.good i e.2.2
      rw [go_wide]
      refine ⟨keeps _ G l A _ _ _ apart h1 trivial, h2.trans s1, h3.keep s1 s2, fun z y u k v => ?_⟩
      rcases h4 z y u k v with q | ⟨e', q, rfl⟩
      · exact .inl (s1.grows.opened _ q)
      rcases List.mem_cons.1 q with rfl | q
      exacts [.inl (s3 (h2.falling.trans f) y (h2.slot ▸ u) k v), .inr ⟨e', q, rfl⟩]) L (s := (m, γ))
    ⟨low, .refl _, o, fun z y u _ _ => .inr (all z (Option.isSome_of_mem u))⟩
  exact ⟨_, rfl, b.1, b.2.1, b.2.2.1, fun z y u k v => (b.2.2.2 z y u k v).resolve_right nofun⟩
theorem unseal_all (o : Opens m fun _ _ _ => False) {L : List (Party × Fixed E × Attempt)}
    (all : ∀ B a, (m.tries i B a).fixed.isSome → (i, B, a) ∈ L) :
    ∃ t, go G.below (L.forM fun y => wide (.unseal i y.2.1 y.2.2)) (m, γ) = ((), t) ∧ G.Low l A t.1 t.2 ∧ Still m t.1 ∧
      (Opens t.1 fun _ _ _ => False) ∧ ∀ B a, ∀ u ∈ m.at' i B a, t.1.opened u.2.1 := by
  have b := go_forM G.below (f := fun y : Party × Fixed E × Attempt => wide (.unseal i y.2.1 y.2.2)) (fun rest t => G.Low l A t.1 t.2 ∧
      Still m t.1 ∧ (Opens t.1 fun _ _ _ => False) ∧ ∀ B a, ∀ u ∈ m.at' i B a, t.1.opened u.2.1 ∨ (i, B, a) ∈ rest)
    (fun e rest ⟨m₃, γ₃⟩ ⟨h1, h2, h3, h4⟩ => by
      obtain ⟨s1, s2, -, -, s3⟩ := unseal_still (γ := γ₃) h1.good i e.2.1 e.2.2
      rw [go_wide]
      refine ⟨keeps _ G l A _ _ _ apart h1 trivial, h2.trans s1, h3.keep s1 s2, fun B a u v => ?_⟩
      rcases h4 B a u v with q | q
      · exact .inl (s1.grows.opened _ q)
      rcases List.mem_cons.1 q with rfl | q
      exacts [.inl (s3 u (h2.at' .. ▸ v) (.inr (h2.falling.trans f))), .inr q]) L (s := (m, γ))
    ⟨low, .refl _, o, fun B a u v => .inr (all B a (Option.isSome_of_mem (Wide.at'_data v).2.2.2.2))⟩
  exact ⟨_, rfl, b.1, b.2.1, b.2.2.1, fun B a u v => (b.2.2.2 B a u v).resolve_right nofun⟩
/-- The views that the corruption closes become tidy. -/
theorem views_all (cap : A.ncard ≤ 2 ^ 60) (o : Opens m fun _ _ _ => False) (bare : m.Bare i) {L : List (Content E)}
    (all : ∀ j B a, ∀ W ∈ took m j B a, W ∈ L) :
    ∃ t, go G.below (L.forM Falls.tidy) (m, γ) = ((), t) ∧ G.Low l A t.1 t.2 ∧ Still m t.1 ∧ Tidy t.1 := by
  have b := go_forM G.below (f := Falls.tidy) (fun rest t => G.Low l A t.1 t.2 ∧ Still m t.1 ∧ Fixes t.1 (· ∈ rest) ∧ Opens t.1 fun _ _ _ => False)
    (fun W rest ⟨m₄, γ₄⟩ ⟨h1, h2, h3, h4⟩ => by
      obtain ⟨u1, u2, u3, u4⟩ := tidy_run keeps apart cap h1 (fun j v => by
        cases (h2.falling.trans f).symm.trans v; exact h2.bare bare) h4 W (V := (· ∈ rest))
        fun W' n => h3 W' fun q => n (List.mem_cons.1 q).symm
      exact ⟨u1, h2.trans u2, u3, u4⟩) L (s := (m, γ)) ⟨low, .refl _, fun W n ⟨j, a, e⟩ => (n (all j _ a W e)).elim, o⟩
  exact ⟨_, rfl, b.1, b.2.1, fun W _ => b.2.2.1 W nofun, b.2.2.2⟩
/-- The corrupted party goes out on each input in use. -/
theorem sync_all {L : List (Party × Fixed E × Attempt)} (all : ∀ j B a, (m.tries j B a).fixed.isSome → (j, B, a) ∈ L) :
    ∃ t, go G.below (L.forM fun y => [Masked.w, .value, .response, .lock].forM fun k => wide (.sync y.1 y.2.1 y.2.2 k)) (m, γ) = ((), t) ∧
      G.Low l A t.1 t.2 ∧ Still m t.1 ∧ t.1.settled = m.settled ∧ ∀ x ∈ t.1.book.seen, i ∉ t.1.book.honest Wide.Input.set x := by
  have b := go_forM G.below (f := fun y : Party × Fixed E × Attempt => [Masked.w, .value, .response, .lock].forM fun k =>
      wide (.sync y.1 y.2.1 y.2.2 k)) (fun rest t => G.Low l A t.1 t.2 ∧ Still m t.1 ∧ t.1.settled = m.settled ∧
      t.1.book.seen = m.book.seen ∧ ∀ x ∈ m.book.seen, i ∉ t.1.book.honest Wide.Input.set x ∨
        ∃ e ∈ rest, ∃ k, x ∈ m.input G.P e.1 e.2.1 e.2.2 k)
    (fun e rest ⟨m₅, γ₅⟩ ⟨h1, h2, h3, h4, h5⟩ => by
      obtain ⟨u1, u2, u3, u4, u5⟩ := sync_four keeps apart h1 (h2.falling.trans f) e.1 e.2.1 e.2.2
      refine ⟨u1, h2.trans u2, u3.trans h3, u4.trans h4, fun x v => ?_⟩
      rcases h5 x v with q | ⟨e', q, k, w⟩
      · exact .inl (honest_down u2.grows (h4 ▸ v) q)
      rcases List.mem_cons.1 q with rfl | q
      exacts [.inl (u5 k x (Still.input h2 .. ▸ w) (h4 ▸ v)), .inr ⟨e', q, k, w⟩]) L (s := (m, γ))
    ⟨low, .refl _, rfl, rfl, fun x v => by
      obtain ⟨j, u1, u2, -⟩ := origin low.good v
      exact .inr ⟨(j, x.batch, x.attempt), all _ _ _ u1, _, u2⟩⟩
  exact ⟨_, rfl, b.1, b.2.1, b.2.2.1, fun x v => (b.2.2.2.2 x (b.2.2.2.1 ▸ v)).resolve_right nofun⟩
end
/-- The requests of a corruption. -/
theorem Rel.falling (r : G.Rel s h m γ) (keeps : Keeps) (reads : Reads) (apart : Apart G.F s.hashed) {i : Party}
    (room : m.Free i ∧ #m.book.marked + 1 < G.T) : ∃ m' γ', go G.below (falling G.F h.notes (h.state i).secrets) (m, γ) = (s.g.state i, m', γ') ∧
      G.Low s.hashed (Adaptive.attempts G.F G.T G.N h.log) m' γ' ∧ Tidy m' ∧ m'.slot = m.slot ∧ m'.bound = m.bound ∧ m'.tries = m.tries ∧
      m'.next = m.next ∧ m'.falling = none ∧ m'.book.marked = insert i m.book.marked := by
  have l₁ := keeps E G _ _ m γ (.mark i) apart r.low trivial
  have e₁ := ans_mark G.D G.κ G.P m γ i room
  rw [ask, e₁] at l₁
  obtain ⟨t₂, e₂, l₂, s₂, o₂, c₂⟩ := bare_all keeps apart l₁ rfl r.tidy.2 fun z u => (r.strings i z u).2
  obtain ⟨t₃, e₃, l₃, s₃', o₃, c₃⟩ := unseal_all keeps apart l₂ s₂.falling o₂ fun B a u => r.tries i B a (by rwa [s₂.tries] at u)
  have s₃ := s₂.trans s₃'
  have bare : t₃.1.Bare i := ⟨fun z y u k v => s₃'.grows.opened _ (c₂ z y (s₃.slot ▸ u) k v), fun B a u v => c₃ B a u (s₃'.at' .. ▸ v)⟩
  obtain ⟨t₄, e₄, l₄, s₄', tidy₄⟩ := views_all keeps apart l₃ s₃.falling r.cap o₃ bare fun j B a W e => r.views j B a W (by
    rwa [s₃.took] at e)
  have s₄ := s₃.trans s₄'
  obtain ⟨⟨m₅, γ₅⟩, e₅, l₅, s₅', c₅, c₅'⟩ := sync_all keeps apart l₄ s₄.falling fun j B a u => r.tries j B a (by rwa [s₄.tries] at u)
  have s₅ := s₄.trans s₅'
  have tidy₅ : Tidy m₅ := ⟨tidy₄.1.still s₅', tidy₄.2.keep s₅' c₅⟩
  have e₆ := ans_finish G.D G.κ G.P m₅ γ₅ s₅.falling ⟨(s₄'.trans s₅').bare bare, c₅'⟩ l₅.keys
  have l₆ := keeps E G _ _ m₅ γ₅ .finish apart l₅ trivial
  have g₆ := l₅.good.grows (G.ask_step m₅ γ₅ .finish)
  rw [ask, e₆] at l₆ g₆
  have tidy₆ := tidy₅.keep l₅.good g₆ rfl rfl fun _ _ _ => rfl
  obtain ⟨γ₇, run, l₇⟩ := ora_run keeps reads apart rfl tidy₆ (p := (history (G.sec i) (h.notes.past i)).via (answers G.F (G.sec i).keys))
    (noDraw_via (noDraw_history ..) fun x => by cases x <;> first | exact noDraw_call _ | trivial) l₆
  rw [via_twice, eval_via] at run
  refine ⟨_, γ₇, ?_, l₇, tidy₆, s₅.slot, s₅.bound, s₅.tries, s₅.next, rfl, s₅.marked⟩
  rw [r.open' i, r.past i]
  refine (go_step (a := G.κ.2 i) ((go_map ..).trans ?_)).trans ((go_step e₂).trans ((go_step e₃).trans ((go_step e₄).trans
    ((go_step e₅).trans ((go_step (a := (G.sec i).keys) ((go_map ..).trans ?_)).trans run)))))
  · rw [go_wide, ask]; erw [e₁]; rfl
  · rw [go_wide, ask, e₆]; rfl
/-- A corruption shows the party's history, and the relation holds again. -/
theorem Rel.fall (r : G.Rel s h m γ) (keeps : Keeps) (reads : Reads) (apart : Apart G.F s.hashed) {i : Party}
    (may : (Adaptive.model G.F G.T G.N).corruptible h.log i) (new : ¬ h.log.Corrupt i) :
    let t := go G.below (Falls.falling G.F h.notes (h.state i).secrets) (m, γ)
    t.1 = s.g.state i ∧ G.Rel { s with g := { s.g with log := s.g.log.add (.corrupt i) } } { h with log := h.log.add (.corrupt i) } t.2.1 t.2.2 := by
  obtain ⟨m₆, γ₇, run, l₇, tidy₆, b1, b2, b3, b4, b5, b6⟩ := r.falling keeps reads apart (i := i) ⟨⟨r.calm, fun c => new ((r.marked i).1 c)⟩, by
    rw [show m.book.marked = univ.filter fun j => h.log.Corrupt j from Finset.ext fun j => by simp [r.marked]]; exact may⟩
  rw [run]
  have sub : h.log.events ⊆ (h.log.add (.corrupt i)).events := List.subset_cons_self ..
  have old {j n x o k} (e : Event.step j n x o k ∈ (h.log.add (.corrupt i)).events) : Event.step j n x o k ∈ h.log.events :=
    (List.mem_cons.1 e).resolve_left nofun
  have same : Adaptive.attempts G.F G.T G.N (h.log.add (.corrupt i)) = Adaptive.attempts G.F G.T G.N h.log :=
    Set.Subset.antisymm (fun _ ⟨j, n, q, I, ⟨_, _, e⟩, a⟩ => ⟨j, n, q, I, ⟨_, _, old e⟩, a⟩) (attempts_mono sub)
  have bad (j) : (h.log.add (.corrupt i)).Corrupt j ↔ j = i ∨ h.log.Corrupt j := by simp [Log.Corrupt, Log.add]
  have live (j B a) : m₆.live j B a = m.live j B a := (at_congr (congrFun b1 j) (congrFun b2 j) (congrFun b3 j) B a).2
  refine ⟨rfl, congrArg (Log.add · _) r.log, r.pub, same ▸ l₇, tidy₆, b5, fun j => ?_, r.state, r.open', r.past,
    ?_, same ▸ r.cap, b1 ▸ r.strings, b3 ▸ r.tries, fun j B a W e => r.views j B a W (by rw [took, ← b3]; exact e),
    fun j n => (r.link j fun c => n ((bad j).2 (.inr c))).frame sub (List.Subset.refl _) (congrFun b1 j) (congrFun b2 j) (congrFun b3 j),
    fun j B a y u => ?_, fun j B a v u y q => ?_, fun j n x o k e => r.logged.noted j n x o k (old e),
    fun j n t t' ⟨_, _, a⟩ ⟨_, _, b⟩ => r.logged.once j n t t' ⟨_, _, old a⟩ ⟨_, _, old b⟩⟩
  · rw [b6, mem_insert, bad, r.marked]
  · rw [b4]; simpa [Adaptive.blocks, Log.add] using r.next
  · rw [b3] at u ⊢; exact (r.logged.asked j B a y u).imp id (Exists.imp fun _ e => e.mono sub)
  · rw [b3] at u ⊢; rw [live] at q
    obtain ⟨n, msg, e1, e2, ⟨x1, e3⟩, ⟨x2, e4⟩, e5⟩ := r.logged.closed j B a v u y q
    exact ⟨n, msg, e1, e2.mono sub, ⟨x1, sub e3⟩, ⟨x2, sub e4⟩, e5⟩
end Graupel.Falls.Mirror.World
