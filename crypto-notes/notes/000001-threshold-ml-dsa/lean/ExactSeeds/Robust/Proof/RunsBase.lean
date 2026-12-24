import ExactSeeds.Robust.Statement.Completes
import Common.Tools.Same
/-! # Steps of the honest coordinator that draw nothing

A step ends in one state, so its effect is a relation between two states. This file has the rules for sequences and loops. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Runs
open Classical Finset Function Common Robust.Completes
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open LowerBounds.Exact (law fixedHash)

/-- The fixed data of a game: hash, profile, rule, corrupt set, bound on attempts, matrix and key. -/
structure Scene where
  (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat) (s : Pair)
namespace Scene
variable (E : Scene)
abbrev pk : Online.Key := (E.a, image E.a.2 E.s)
abbrev St := State E.Γ (Held E.ρ)
abbrev vals := trueValues (Q := Empty) (R := fun _ => Unit) E.Γ.N E.ρ E.Γ.σ E.a.2 E.s
abbrev host := Robust.host E.Γ E.ρ E.C E.cap (fun y => call (R := fun _ : Empty => Unit) y) (fixedHash E.H) E.pk E.vals
/-- From the state `st` the program draws nothing, and its result and last state meet `Post`. -/
def Ends {α : Type} (P : Driver E.Γ E.ρ α) (st : E.St) (Post : α → E.St → Prop) : Prop :=
  ∃ x st', P.serve E.host st = pure (x, st') ∧ Post x st'
/-- The state in which each party `j` of `D` has applied `f j` to its memory. -/
def putAll (st : E.St) (D : Finset (Fin E.Γ.N)) (f : Fin E.Γ.N → Local E.Γ → Local E.Γ) : E.St :=
  { st with party := fun j => if j ∈ D then f j (st.party j) else st.party j }
end Scene

variable {E : Scene} {α β : Type} {st : E.St}
theorem ends_pure {x : α} {Post : α → E.St → Prop} (h : Post x st) : E.Ends (pure x) st Post := ⟨x, st, rfl, h⟩
theorem ends_mono {P : Driver E.Γ E.ρ α} {A B : α → E.St → Prop} (h : E.Ends P st A) (i : ∀ x s, A x s → B x s) :
    E.Ends P st B := by
  obtain ⟨x, s, e, a⟩ := h
  exact ⟨x, s, e, i x s a⟩
theorem ends_bind {P : Driver E.Γ E.ρ α} {f : α → Driver E.Γ E.ρ β} {A : α → E.St → Prop} {B : β → E.St → Prop}
    (h : E.Ends P st A) (k : ∀ x s, A x s → E.Ends (f x) s B) : E.Ends (P >>= f) st B := by
  obtain ⟨x, s, e, a⟩ := h
  obtain ⟨y, s', e', b⟩ := k x s a
  exact ⟨y, s', by rw [serve_seq, e, pure_bind]; exact e', b⟩
theorem ends_map {P : Driver E.Γ E.ρ α} {f : α → β} {B : β → E.St → Prop} (h : E.Ends P st fun x => B (f x)) :
    E.Ends (f <$> P) st B := by
  rw [map_eq_pure_bind]
  exact ends_bind h fun _ _ a => ends_pure a
theorem ends_ask {x : Ask E.Γ E.ρ} {o : Answer E.ρ} {st' : E.St} {Post : Answer E.ρ → E.St → Prop}
    (e : E.host (.inr x) st = pure (o, st')) (h : Post o st') : E.Ends (ask E.Γ E.ρ x) st Post :=
  ⟨o, st', (serve_call _ _ _).trans e, h⟩

theorem ends_list (U : Finset (Fin E.Γ.N)) (x : Fin E.Γ.N → Ask E.Γ E.ρ)
    (Inv : Finset (Fin E.Γ.N) → Answer E.ρ → E.St → Prop)
    (next : ∀ D ⊆ U, ∀ j ∈ U, j ∉ D → ∀ o s, Inv D o s → E.Ends (ask E.Γ E.ρ (x j)) s (Inv (insert j D))) :
    ∀ (l : List (Fin E.Γ.N)) (D : Finset (Fin E.Γ.N)) (o : Answer E.ρ) (s : E.St), l.Nodup → D ⊆ U → (∀ j ∈ l, j ∈ U ∧ j ∉ D) →
      Inv D o s → E.Ends (l.foldlM (fun _ j => ask E.Γ E.ρ (x j)) o) s (Inv (D ∪ l.toFinset))
  | [], D, o, s, _, _, _, h => ends_pure (by simpa using h)
  | j :: l, D, o, s, nd, hD, hl, h => by
    rw [List.foldlM_cons]
    have hj := hl j (by simp)
    obtain ⟨nj, nd⟩ := List.nodup_cons.1 nd
    refine ends_bind (next D hD j hj.1 hj.2 o s h) fun o' s' h' => ?_
    have := ends_list U x Inv next l (insert j D) o' s' nd (insert_subset hj.1 hD) (fun i hi =>
      ⟨(hl i (by simp [hi])).1, by
        rw [mem_insert, not_or]; exact ⟨fun e => nj (e ▸ hi), (hl i (by simp [hi])).2⟩⟩) h'
    rwa [show insert j D ∪ l.toFinset = D ∪ (j :: l).toFinset by ext; simp] at this
/-- A loop over the honest members of `P`, with an invariant on the set of those that have been asked. -/
theorem ends_toAll (P : Finset (Fin E.Γ.N)) (x : Fin E.Γ.N → Ask E.Γ E.ρ)
    (Inv : Finset (Fin E.Γ.N) → Answer E.ρ → E.St → Prop) (h : Inv ∅ .done st)
    (next : ∀ D ⊆ P \ E.C, ∀ j ∈ P \ E.C, j ∉ D → ∀ o s, Inv D o s → E.Ends (ask E.Γ E.ρ (x j)) s (Inv (insert j D))) :
    E.Ends (toAll E.Γ E.ρ E.C P x) st (Inv (P \ E.C)) := by
  have := ends_list (P \ E.C) x Inv next (P \ E.C).toList ∅ .done st (nodup_toList _) (empty_subset _)
    (fun j hj => ⟨mem_toList.1 hj, notMem_empty j⟩) h
  rwa [toList_toFinset, empty_union] at this

@[simp] theorem putAll_empty (f) : E.putAll st ∅ f = st := by simp [Scene.putAll]
theorem putAll_in {D f j} (h : j ∈ D) : (E.putAll st D f).party j = f j (st.party j) := if_pos h
theorem putAll_out {D f j} (h : j ∉ D) : (E.putAll st D f).party j = st.party j := if_neg h
theorem update_putAll {D f j} : update (E.putAll st D f).party j (f j (st.party j)) = (E.putAll st (insert j D) f).party := by
  funext i
  by_cases e : i = j
  · subst e; simp [Scene.putAll]
  · simp [Scene.putAll, e]
/-- A loop whose asks each change the memory of one party and nothing else. -/
theorem ends_put_done (P : Finset (Fin E.Γ.N)) (x : Fin E.Γ.N → Ask E.Γ E.ρ) (f : Fin E.Γ.N → Local E.Γ → Local E.Γ)
    (h : ∀ j ∈ P \ E.C, ∀ s : E.St, s.party j = st.party j → s.batches = st.batches →
      E.host (.inr (x j)) s = pure (.done, { s with party := update s.party j (f j (st.party j)) })) :
    E.Ends (toAll E.Γ E.ρ E.C P x) st fun o s => s = E.putAll st (P \ E.C) f ∧ o = .done :=
  ends_toAll P x (fun D o s => s = E.putAll st D f ∧ o = .done) ⟨(putAll_empty f).symm, rfl⟩ fun D _ j hj nj _ s e => by
    obtain ⟨rfl, -⟩ := e
    exact ends_ask (h j hj _ (putAll_out nj) rfl) ⟨by rw [update_putAll]; rfl, rfl⟩
theorem ends_put (P : Finset (Fin E.Γ.N)) (x : Fin E.Γ.N → Ask E.Γ E.ρ) (f : Fin E.Γ.N → Local E.Γ → Local E.Γ)
    (h : ∀ j ∈ P \ E.C, ∀ s : E.St, s.party j = st.party j → s.batches = st.batches →
      E.host (.inr (x j)) s = pure (.done, { s with party := update s.party j (f j (st.party j)) })) :
    E.Ends (toAll E.Γ E.ρ E.C P x) st fun _ s => s = E.putAll st (P \ E.C) f :=
  ends_mono (ends_put_done P x f h) fun _ _ e => e.1

theorem ends_each : ∀ (n : ℕ) (f : Fin n → Driver E.Γ E.ρ α) (Got : Fin n → α → Prop) (Inv : ℕ → E.St → Prop) (s : E.St),
    (∀ i : Fin n, ∀ s, Inv i s → E.Ends (f i) s fun x s' => Got i x ∧ Inv (i + 1) s') → Inv 0 s →
      E.Ends (each n f) s fun v s' => (∀ i, Got i (v i)) ∧ Inv n s'
  | 0, _, _, _, _, _, h => ends_pure ⟨fun i => i.elim0, h⟩
  | n + 1, f, Got, Inv, s, next, h => by
    rw [each_succ]
    refine ends_bind (next 0 s h) fun x s' h' => ?_
    refine ends_bind (ends_each n (fun i => f i.succ) (fun i => Got i.succ) (fun i => Inv (i + 1)) s'
      (fun i s hs => next i.succ s hs) h'.2) fun v s'' h'' => ?_
    exact ends_pure ⟨fun i => Fin.cases h'.1 h''.1 i, h''.2⟩

/-! ## Asks that read places -/

/-- No error has been named at Fetch. -/
def Clean (s : E.St) : Prop := ∀ a side, (s.errors a side).getD 0 = 0
/-- Places have been read with no error, and nothing else has changed. -/
structure Grows (s s' : E.St) : Prop where
  same : s' = { s with seen := s'.seen, errors := s'.errors }
  seen : s.seen ⊆ s'.seen
  clean : Clean s'
  errors : ∀ a side, s.errors a side = some 0 → s'.errors a side = some 0
theorem Grows.refl (h : Clean st) : Grows st st := ⟨rfl, List.Subset.refl _, h, fun _ _ => id⟩
theorem Grows.trans {s s' s'' : E.St} (h : Grows s s') (h' : Grows s' s'') : Grows s s'' :=
  ⟨by rw [h'.same, h.same], List.Subset.trans h.seen h'.seen, h'.clean, fun a d e => h'.errors a d (h.errors a d e)⟩
theorem Grows.party {s s' : E.St} (h : Grows s s') : s'.party = s.party := by rw [h.same]
theorem Grows.values {s s' : E.St} (h : Grows s s') : s'.values = s.values := by rw [h.same]
theorem Grows.owner {s s' : E.St} (h : Grows s s') : s'.owner = s.owner := by rw [h.same]
theorem Grows.settled {s s' : E.St} (h : Grows s s') : s'.settled = s.settled := by rw [h.same]
/-- One ask for each attempt, where each answer gives a known value and leaves a lasting fact `Got`. -/
theorem ends_forAttempts [Zero α] (r : Request E.Γ) (x : ℕ → Ask E.Γ E.ρ) (get : Answer E.ρ → α) (val : ℕ → α)
    (Got : ℕ → E.St → Prop) (hc : Clean st) (lasts : ∀ a s s', Grows s s' → Got a s → Got a s')
    (next : ∀ a < r.attempts.length, ∀ s, Grows st s →
      E.Ends (ask E.Γ E.ρ (x a)) s fun o s' => get o = val a ∧ Grows s s' ∧ Got a s') :
    E.Ends (forAttempts E.Γ E.ρ r x get) st fun f s =>
      f = (fun a => if a < r.attempts.length then val a else 0) ∧ Grows st s ∧ ∀ a < r.attempts.length, Got a s := by
  refine ends_map (ends_mono (ends_each r.attempts.length (fun a => ask E.Γ E.ρ (x a)) (fun a o => get o = val a)
    (fun i s => Grows st s ∧ ∀ a < i, Got a s) st (fun i s h => ?_) ⟨.refl hc, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    fun v s h => ⟨?_, h.2⟩)
  · refine ends_mono (next i i.2 s h.1) fun o s' h' => ⟨h'.1, h.1.trans h'.2.1, fun a ha => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
    exacts [lasts a s s' h'.2.1 (h.2 a ha), h'.2.2]
  · funext a
    split_ifs with ha
    exacts [h.1 ⟨a, ha⟩, rfl]

/-! ## Settling -/

/-- Attempts have settled on `msg`, which is signed if one of them was not settled before. -/
structure Settles (msg : Bytes) (s s' : E.St) : Prop where
  keeps : ∀ a, s.settled a ≠ none → s'.settled a ≠ none
  only : ∀ m ∈ s'.signed, m ∈ s.signed ∨ m = msg
  more : s.signed ⊆ s'.signed
  new : ∀ a, s.settled a = none → s'.settled a ≠ none → msg ∈ s'.signed
theorem Settles.of_eq {msg} {s s' : E.St} (e : s'.settled = s.settled) (e' : s'.signed = s.signed) : Settles msg s s' :=
  ⟨fun _ h => e ▸ h, fun _ h => .inl (e' ▸ h), fun _ h => e' ▸ h, fun _ h h' => absurd (e ▸ h) h'⟩
theorem Settles.trans {msg} {s s' s'' : E.St} (h : Settles msg s s') (h' : Settles msg s' s'') : Settles msg s s'' :=
  ⟨fun a e => h'.keeps a (h.keeps a e), fun m e => (h'.only m e).elim (h.only m) .inr, List.Subset.trans h.more h'.more, fun a e e' => by
    by_cases c : s'.settled a = none
    exacts [h'.new a c e', h'.more (h.new a e c)]⟩
theorem settle_list (msg : Bytes) : ∀ (l : List Name) (s : E.St), ∃ s' : E.St,
    l.foldlM (fun (st : E.St) a => if st.settled a = none then do
      pure { st with
        settled := update st.settled a (some msg), signed := msg :: st.signed, values := ← E.vals.settle a msg st.values }
      else pure st) s = pure s' ∧ s' = { s with settled := s'.settled, signed := s'.signed } ∧ Settles msg s s' ∧
      ∀ a ∈ l, s'.settled a ≠ none
  | [], s => ⟨s, rfl, rfl, .of_eq rfl rfl, by simp⟩
  | a :: l, s => by
    rw [List.foldlM_cons]
    split_ifs with c
    · obtain ⟨s', e, e', h, h'⟩ := settle_list msg l { s with settled := update s.settled a (some msg), signed := msg :: s.signed }
      have one : Settles msg s { s with settled := update s.settled a (some msg), signed := msg :: s.signed } :=
        ⟨fun b hb => by by_cases i : b = a <;> simp [i, hb], fun m hm => by simpa [or_comm] using hm,
          List.subset_cons_self _ _, fun _ _ _ => by simp⟩
      refine ⟨s', e, by rw [e'], one.trans h, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      exacts [h.keeps _ (by simp), h' b hb]
    · obtain ⟨s', e, e', h, h'⟩ := settle_list msg l s
      refine ⟨s', e, e', h, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      exacts [h.keeps _ c, h' b hb]
theorem settle_eq (r : Request E.Γ) (s : E.St) : ∃ s' : E.St, settle E.Γ E.ρ E.vals r s = pure s' ∧
    s' = { s with settled := s'.settled, signed := s'.signed } ∧ Settles r.msg s s' ∧ ∀ a ∈ r.attempts, s'.settled a ≠ none :=
  settle_list r.msg r.attempts s
end ExactSeeds.Robust.Proof.Runs
