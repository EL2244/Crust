import Refine.GlazeLasting.Statement.SetupLoads
/-! # The store of a set-up is one that loads -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Loading
open Classical Rust
open Common (Bytes)
open Refine.MoulinUnaided.Wire (Calls Chan Engine Landed)
variable {α β : Type}

/-- Each value that x gives meets Q. -/
def Only (x : Go α) (Q : α → Prop) : Prop := ∀ a, x.run = some (.ok a) → Q a
theorem Only.bind {x : Go α} {f : α → Go β} {P : α → Prop} {Q} (h : Only x P) (h' : ∀ a, P a → Only (f a) Q) : Only (x >>= f) Q := fun b e => by
  cases c : x.run with
  | none => rw [show x = ExceptT.mk none from c] at e; cases e
  | some y => rw [show x = ExceptT.mk (some y) from c] at e; cases y with
    | error => cases e
    | ok a => exact h' a (h a c) b e
theorem skip {x : Go α} {f : α → Go β} {Q} (h : ∀ a, Only (f a) Q) : Only (x >>= f) Q := Only.bind (P := fun _ => True) (fun _ _ => trivial) fun a _ => h a
theorem ret {a : α} {Q : α → Prop} (h : Q a) : Only (pure a) Q := fun _ e => by cases e; exact h
theorem refused {e} {Q : α → Prop} : Only (throw e) Q := fun _ e => by cases e
theorem Only.map {x : Go α} {f : α → β} {P : α → Prop} {Q} (h : Only x P) (h' : ∀ a, P a → Q (f a)) : Only (f <$> x) Q := by
  rw [map_eq_pure_bind]; exact h.bind fun a p => ret (h' a p)
theorem Only.ite {p : Prop} [Decidable p] {x y : Go α} {Q} (h : Only x Q) (h' : Only y Q) : Only (if p then x else y) Q := by split <;> assumption
theorem owed_is (x : Option α) : Only (owed x) (x = some ·) := fun a e => by cases x <;> cases e; rfl
theorem tested_is (x : Except glaze_lasting.error.Abort α) : Only (tested x) (x = .ok ·) := fun a e => by cases e; rfl
theorem engined_is (x : Except MoulinUnaided.Wire.Abort α) : Only (engined x) (x = .ok ·) := fun a e => by cases x <;> cases e; rfl
theorem Only.when {p : Prop} [Decidable p] {x y : Go α} {Q} (h : p → Only x Q) (h' : Only y Q) : Only (if p then x else y) Q := by split; exacts [h ‹_›, h']
theorem all_some {l : List (Option α)} {v} (h : l.mapM id = some v) (k : ℕ) (x) (hx : x ∈ v[k]?) : some x ∈ l[k]? := by
  induction l generalizing v k with
  | nil => cases h; cases hx
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b, e1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, e2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; cases (show a = some b from e1)
    cases k with
    | zero => cases hx; rfl
    | succ k => exact ih e2 k hx
theorem set_keeps {l : List α} {k a} {Q : ℕ → α → Prop} (h : ∀ j, ∀ x ∈ l[j]?, Q j x) (ha : Q k a) : ∀ j, ∀ x ∈ (l.set k a)[j]?, Q j x := fun j x hx => by
  rw [List.getElem?_set] at hx
  split at hx
  · next e => subst e; split at hx <;> cases hx; exact ha
  · exact h j x hx

theorem Only.run {x : Go α} {Q} (h : Only x Q) (a) (e : x.run = some (.ok a)) : Q a := h a e
attribute [local irreducible] Only
variable [moulin_core.Ext] {ε ω : Type} {O : Calls} {E : Engine ε ω} {plan : Plan ω} {G : Trees.Grown} {X : Trees.Fns} {μ : Member} {r : Run' ε ω}
/-- A named run whose sid is fixed. -/
def Fixed (μ : Member) (r : Run' ε ω) : Prop := Named μ r ∧ r.ch.task = none
omit [moulin_core.Ext] in
theorem fixed {s : Run' ε ω} (h : Fixed μ r) (e : s.ask = r.ask ∧ s.π = r.π ∧ s.own = r.own ∧ s.ch.sid = r.ch.sid ∧ s.ch.task = r.ch.task)
    (a : ∀ k, ∀ x ∈ s.proving[k]?, ∀ p ∈ x, p.names = Trees.names r.ch.sid μ.party (partner μ.party k) 0)
    (b : ∀ k, ∀ x ∈ s.holding[k]?, ∀ v ∈ x, v.names = Trees.names r.ch.sid (partner μ.party k) μ.party 0)
    (c : ∀ k, ∀ p ∈ s.provers[k]?, p.names = Trees.names r.ch.sid μ.party (partner μ.party k) 0)
    (d : ∀ k, ∀ v ∈ s.verifiers[k]?, v.names = Trees.names r.ch.sid (partner μ.party k) μ.party 0) : Fixed μ s := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  exact ⟨⟨by rw [e1, e2, e3]; exact h.1.member, fun t => absurd (e5.trans h.2) t, e4 ▸ a, e4 ▸ b, e4 ▸ c, e4 ▸ d⟩, e5.trans h.2⟩
omit [moulin_core.Ext] in
theorem same {s : Run' ε ω} (h : Fixed μ r) (e : s.ask = r.ask ∧ s.π = r.π ∧ s.own = r.own ∧ s.ch.sid = r.ch.sid ∧ s.ch.task = r.ch.task)
    (e' : s.proving = r.proving ∧ s.holding = r.holding ∧ s.provers = r.provers ∧ s.verifiers = r.verifiers) : Fixed μ s :=
  fixed h e (e'.1 ▸ h.1.proving) (e'.2.1 ▸ h.1.holding) (e'.2.2.1 ▸ h.1.provers) (e'.2.2.2 ▸ h.1.verifiers)
theorem five {s : Run' ε ω} : s.ask = s.ask ∧ s.π = s.π ∧ s.own = s.own ∧ s.ch.sid = s.ch.sid ∧ s.ch.task = s.ch.task := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem kept (h : Fixed μ r) {s : Run' ε ω} {y : Bytes} (e : s.ask = r.ask ∧ s.π = r.π ∧ s.own = r.own ∧ s.ch.sid = r.ch.sid ∧ s.ch.task = r.ch.task := by exact five)
    (e' : s.proving = r.proving ∧ s.holding = r.holding ∧ s.provers = r.provers ∧ s.verifiers = r.verifiers := by exact ⟨rfl, rfl, rfl, rfl⟩) :
    Only (pure (y, s)) fun x => Fixed μ x.2 := ret (same h e e')
variable (h : Fixed μ r)
include h
theorem toward (k round turn) : Only (r.toward G X k round turn) fun x => Fixed μ x.2 := by
  unfold Run'.toward
  refine skip fun key => ?_
  dsimp only
  split
  swap; exact refused
  refine skip fun out => Only.ite (skip fun s => skip fun m => ret ?_) (ret (same h five ⟨rfl, rfl, rfl, rfl⟩))
  exact fixed h five (set_keeps h.1.proving (by rintro _ ⟨⟩; rw [← h.1.member.2.1]; rfl)) h.1.holding h.1.provers h.1.verifiers
omit h in
theorem each {out step} (hs : ∀ s k, Fixed μ s → Only (step s k) fun x => Fixed μ x.2) (h : Fixed μ r) : Only (r.each out step) fun x => Fixed μ x.2 := by
  unfold Run'.each
  generalize List.range _ = l
  induction l generalizing r out with
  | nil => exact ret h
  | cons k l ih => rw [List.foldlM_cons]; exact ((hs r k h).map (Q := fun x => Fixed μ x.2) fun _ p => p).bind fun x p => ih p
theorem answer (k inner) : Only (r.answer G X k inner) fun x => Fixed μ x.2 := by
  have next {s : Run' ε ω} (p : Fixed μ s) {t} : Only (if s.round < 18 then s.toward G X k (s.round + 1) t else pure ([], s)) fun x => Fixed μ x.2 :=
    Only.ite (toward p _ _ _) (ret p)
  unfold Run'.answer
  dsimp only
  split
  swap; exact next h
  split
  swap; exact refused
  refine skip fun p => (tested_is _).bind fun v e => next ?_
  refine fixed h five h.1.proving (set_keeps h.1.holding ?_) h.1.provers h.1.verifiers
  rintro _ ⟨⟩
  unfold hold at e
  split at e
  swap; cases e
  simp only [need] at e; split_ifs at e <;> cases e
  rw [← h.1.member.2.1]
theorem onLinks (y) : Only (r.onLinks O E G X y) fun x => Fixed μ x.2 := by
  have next {s : Run' ε ω} (p : Fixed μ s) {opened : List Bytes} : Only (do
      let (out, r) ← s.each [] fun r k => r.answer G X k opened[k]!
      if r.round < 18 then pure (out, r) else
        let provers ← owed (r.proving.mapM id); let verifiers ← owed (r.holding.mapM id)
        pure ({ r with ends := [], proving := [], holding := [], provers, verifiers }.send O E 19 [r.rnds.getD 0 []])) fun x => Fixed μ x.2 :=
    (each (fun _ _ q => answer q _ _) p).bind fun ⟨_, t⟩ q => Only.ite (ret q) ((owed_is _).bind fun a ea => (owed_is _).bind fun b eb => ret
      (fixed q five nofun nofun (fun k x hx => q.1.proving k _ (all_some ea k x hx) x rfl) fun k x hx => q.1.holding k _ (all_some eb k x hx) x rfl))
  unfold Run'.onLinks
  dsimp only
  split
  swap; exact refused
  refine Only.ite (skip fun _ => skip fun _ => skip fun _ => skip fun _ => next ?_) (next h)
  exact same h five ⟨rfl, rfl, rfl, rfl⟩
theorem deal (l sums) : Only (r.deal G X l sums) fun x => Fixed μ x.2 := by
  unfold Run'.deal
  refine skip fun _ => skip fun ⟨_, _⟩ => skip fun _ => skip fun ends => each (fun _ _ q => toward q _ _ _) ?_
  have none {T} {Q : ℕ → T → Prop} : ∀ k, ∀ x ∈ (ends.map fun _ => (none : Option T))[k]?, ∀ p ∈ x, Q k p := fun k x hx p hp => by
    obtain ⟨_, -, e⟩ := List.mem_map.1 (List.mem_of_getElem? hx); rw [← e] at hp; cases hp
  exact fixed h five none none h.1.provers h.1.verifiers
theorem engine (ready l) : Only (r.engine O E plan ready l) fun x => Fixed μ x.2 := by
  unfold Run'.engine
  refine skip fun _ => Only.ite (skip fun _ => skip fun ⟨_, _⟩ => skip fun ⟨_, _⟩ => kept h) (Only.ite (skip fun ⟨_, _⟩ => kept h)
    (Only.ite (skip fun ⟨_, _⟩ => kept h) (Only.ite (skip fun _ => skip fun ⟨_, _⟩ => kept h) ?_)))
  refine Only.ite (Only.bind (P := Fixed μ) ((owed_is _).map fun _ _ => same h five ⟨rfl, rfl, rfl, rfl⟩) fun s p => ?_) ?_
  · exact skip fun _ => skip fun ⟨_, _, _⟩ => kept p
  · exact Only.bind (P := Fixed μ) (ret h) fun s p => skip fun _ => skip fun ⟨_, _, _⟩ => kept p
theorem rest (b l) : (Only (r.handOver O E) fun x => Fixed μ x.2) ∧ (Only (r.claim O E l) fun x => Fixed μ x.2) ∧ (Only (r.claimed O E b l) fun x => Fixed μ x.2) ∧
    (Only (r.tie O E l) fun x => Fixed μ x.2) ∧ Only (r.tied O E b l) fun x => Fixed μ x.2 :=
  ⟨skip fun _ => skip fun _ => skip fun ⟨_, _⟩ => skip fun ⟨_, _⟩ => kept h, skip fun _ => skip fun _ => skip fun _ => skip fun _ => kept h,
    skip fun _ => skip fun _ => skip fun _ => skip fun _ => kept h,
    skip fun _ => skip fun _ => skip fun _ => skip fun _ => skip fun _ => skip fun ⟨_, _⟩ => kept h,
    skip fun _ => skip fun _ => skip fun _ => skip fun _ => kept h⟩
theorem store (l) : Only (r.store O l) fun σ => ∀ s, IsStore s σ → σ.Of μ := by
  refine skip fun _ => skip fun _ => ret fun s g => ?_
  have both {α β} {R : α → β → Prop} {x y} (h : List.Forall₂ R x y) {b} (hb : b ∈ y) : ∃ a, R a b := by
    induction h with
    | nil => cases hb
    | cons a _ ih => rcases List.mem_cons.1 hb with rfl | hb; exacts [⟨_, a⟩, ih hb]
  have m := h.1.member
  refine ⟨g.fine, ⟨by rw [← g.strings.1]; simp, by rw [← g.strings.2.1]; simp, by rw [← g.strings.2.2.1]; simp⟩, m, fun k p hp => ?_, fun k v hv => ?_⟩
  · obtain ⟨_, q⟩ := both g.provers (List.mem_of_getElem? hp)
    refine ⟨?_, q.roots.2⟩
    rw [List.getElem?_map] at hp
    obtain ⟨p', e, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact m.2.1 ▸ h.1.provers k p' e
  · obtain ⟨_, q⟩ := both g.verifiers (List.mem_of_getElem? hv)
    have d := (g.fine.verifiers v (List.mem_of_getElem? hv)).1
    refine ⟨?_, by rw [q.paths.2, d], q.digits.2.1, d ▸ q.digits.2.2⟩
    rw [List.getElem?_map] at hv
    obtain ⟨v', e, rfl⟩ := Option.map_eq_some_iff.1 hv
    exact m.2.1 ▸ h.1.verifiers k v' e
omit h in
theorem begun {ready a task count fresh y} (sized : μ.Sized) (e : Run'.start O E ready μ a task count fresh = .ok y) : Named μ y.2 := by
  unfold Run'.start at e
  simp only [need] at e
  split_ifs at e with c1 c2 c3 c4 <;> try cases e
  refine ⟨⟨c1.2.2.symm, ?_, c2.1.symm, c2.2.symm, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, nofun, nofun, nofun, nofun⟩
  have := List.nodup_range.idxOf_getElem (xs := List.range a.N) μ.party (by simpa [← c2.2] using sized.2.2.2.2)
  rwa [List.getElem_range] at this
omit h [moulin_core.Ext] in
theorem received {ch ch' : Chan} {R y l} (q : ch.receive O R y = .ok (l, ch')) : ch' = ch.absorb O l := by
  unfold Chan.receive at q
  split at q
  swap; cases q
  simp only [MoulinUnaided.Wire.check] at q
  split_ifs at q <;> cases q
  rfl
omit h [moulin_core.Ext] in
theorem absorbed (h : Named μ r) (l) : Fixed μ { r with ch := r.ch.absorb O l } := by
  have e : (r.ch.absorb O l).task = none ∧ (r.ch.task = none → (r.ch.absorb O l).sid = r.ch.sid) := by
    cases t : r.ch.task <;> simp [Chan.absorb, t]
  by_cases t : r.ch.task = none
  · exact ⟨⟨h.member, fun n => absurd e.1 n, e.2 t ▸ h.proving, e.2 t ▸ h.holding, e.2 t ▸ h.provers, e.2 t ▸ h.verifiers⟩, e.1⟩
  · obtain ⟨-, a, b, c, d⟩ := h.early t
    exact ⟨⟨h.member, fun n => absurd e.1 n, by simp [a], by simp [b], by simp [c], by simp [d]⟩, e.1⟩
omit h in
theorem taken {ready y} (h : Named μ r) :
    Only (r.take O E plan G X ready y) fun z => (∀ s ∈ z.2, Named μ s) ∧ ∀ σ s, z.1 = .done σ → IsStore s σ → σ.Of μ := by
  have next {x : Go (Bytes × Run' ε ω)} (p : Only x fun x => Fixed μ x.2) : Only ((fun x => (Step.send x.1, some { x.2 with round := r.round + 1 })) <$> x)
      fun z => (∀ s ∈ z.2, Named μ s) ∧ ∀ σ s, z.1 = .done σ → IsStore s σ → σ.Of μ :=
    p.map fun x q => ⟨by rintro _ ⟨⟩; exact ⟨q.1.member, fun n => absurd q.2 n, q.1.proving, q.1.holding, q.1.provers, q.1.verifiers⟩, fun _ _ e => Step.noConfusion e⟩
  unfold Run'.take
  refine skip fun _ => Only.when (fun c => next (onLinks ⟨h, by by_contra t; have := (h.early t).1; omega⟩ _)) ((engined_is _).bind fun ⟨l, ch⟩ e => ?_)
  have p : Fixed μ { r with ch } := by rw [received e]; exact absorbed h l
  clear e
  obtain ⟨a, b, c, d, f⟩ := rest (O := O) (E := E) p r.ch.dg l
  dsimp only
  refine Only.ite (next (engine p ready l)) ?_
  refine Only.ite (next a) ?_
  refine Only.ite (next (deal p l _)) ?_
  refine Only.ite (next b) ?_
  refine Only.ite (next c) ?_
  refine Only.ite (next d) ?_
  refine Only.ite (next f) ?_
  exact (store p l).map fun σ q => ⟨fun _ e => Option.noConfusion rfl (heq_of_eq e), fun _ s e => Step.done.inj e ▸ q s⟩
omit h [moulin_core.Ext] in
theorem loads : Loads := fun _ _ _ _ _ _ _ _ _ => ⟨fun _ _ _ _ _ => begun, fun _ _ z h => (taken h).run z⟩
end Refine.GlazeLasting.Setup.Loading
