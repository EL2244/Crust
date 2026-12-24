import Graupel.Resets.Proof.MirrorInv
/-! # Graupel under copies: the order of steps in one process -/
noncomputable section
namespace Graupel.Resets.Mirror
open Classical Finset Function Common Common.Hop
variable {E : Evaluator}
attribute [local irreducible] Common.each

/-- What a step does to the state, on an input that starts no batch. -/
inductive Went (s : State E) (r : ℕ) : Input → Output × State E → Prop
  | refused (x) : Went s r x (.refused, s)
  | stop {x} (no : ∀ S rid I m, x ≠ .sign S rid I m) : Went s r x (.dropped, s.put r .idle)
  | drop {x rid} (no : ∀ S rid I m, x ≠ .sign S rid I m) (had : (s.batch rid).isSome) :
      Went s r x (.dropped, (s.put r .idle).store rid .dropped)
  | keep {t z tid o c L} (run : s.run r = .coinCommitted t z tid o c) (own : L s.secrets.id = some c) :
      Went s r (.coinCommitments L) (.coinOpener o, s.put r (.coinOpened t z tid o L))
  | bind {t z tid own L o rid y kept} (run : s.run r = .coinOpened t z tid own L) (new : s.batch rid = none) :
      Went s r (.coinOpeners o) (.commitments rid y, (s.put r (.bound rid)).store rid (.committed t kept))
  | ready {rid t kept x view kept'} (had : s.batch rid = some (.committed t kept)) :
      Went s r (.bodies x) (.done, (s.put r .idle).store rid (.ready t view x kept'))
  | take {S rid I m t view x kept d μ u v taken} (had : s.batch rid = some (.ready t view x kept)) (free : ∀ a ∈ I, (kept a).isSome) :
      Went s r (.sign S rid I m) (.openers d u v, (s.put r (.opened t rid d μ x taken)).store rid
        (.ready t view x fun a => if a ∈ I then none else kept a))
  | tell {t rid view μ x kept o y view' live} (run : s.run r = .opened t rid view μ x kept) :
      Went s r (.openers o) (.valueShares y, s.put r (.told t rid view' live))
  | shut {t rid view live v y} (run : s.run r = .told t rid view live) : Went s r (.values v) (.responseShares y, s.put r .idle)
theorem went (g : (x : Call E) → x.Ans) (s : State E) (r : ℕ) {x : Input} (h : ∀ t, x ≠ .start t) :
    Went s r x (eval g (step s r x)) := by
  have alive {rid} (a : ¬ ¬ s.Alive rid) : (s.batch rid).isSome := by
    obtain ⟨_, _, _, _, e⟩ := not_not.1 a
    rw [e]; rfl
  have cond {c : Prop} {_ : Decidable c} {x} {a b : Code E _} (u : c → Went s r x (eval g a)) (v : ¬ c → Went s r x (eval g b)) :
      Went s r x (eval g (ite c a b)) := by split_ifs with c; exacts [u c, v c]
  unfold step
  dsimp only
  split
  · exact (h _ rfl).elim
  · rename_i e
    exact cond (fun c => .keep e c.2) fun _ => .stop nofun
  · rename_i e
    refine cond (fun _ => .stop nofun) fun _ => ?_
    rw [eval_bind]
    split
    · exact .stop nofun
    iterate 5 rw [eval_bind]
    exact cond (fun c => by rw [eval_bind]; exact .bind e c.2) fun _ => .stop nofun
  · split
    · rename_i e
      exact cond (fun _ => by rw [eval_map]; exact .ready e) fun _ => .drop nofun (by rw [e]; rfl)
    · exact .refused _
  · split
    · rename_i e
      exact cond (fun c => by iterate 3 rw [eval_bind]
                              exact .take e c.2.2) fun _ => .refused _
    · exact .refused _
  · rename_i e
    refine cond (fun _ => .refused _) fun a => cond (fun _ => .drop nofun (alive a)) fun _ => ?_
    rw [eval_bind]
    exact cond (fun _ => .drop nofun (alive a)) fun _ => by rw [eval_bind, eval_map]; exact .tell e
  · rename_i e
    exact cond (fun _ => .refused _) fun a => cond (fun _ => .drop nofun (alive a)) fun _ => by rw [eval_bind, eval_map]; exact .shut e
  · exact .refused _

/-- The batch is dropped, or it is ready and keeps no attempt of I. -/
def Spent (s : State E) (rid : Digest) (I : Finset Attempt) : Prop :=
  s.batch rid = some .dropped ∨ ∃ t view x kept, s.batch rid = some (.ready t view x kept) ∧ ∀ a ∈ I, kept a = none
namespace Went
variable {s : State E} {r : ℕ} {x : Input} {y : Output × State E} (h : Went s r x y)
include h
theorem secrets : y.2.secrets = s.secrets := by cases h <;> rfl
theorem other {r'} (n : r' ≠ r) : y.2.run r' = s.run r' := by cases h <;> first | rfl | exact update_of_ne n ..
theorem fresh (n : y.1 ≠ .refused) {t z tid o c} : y.2.run r ≠ .coinCommitted t z tid o c := by
  cases h <;> first | exact (n rfl).elim | simp [State.put, State.store]
theorem early (a : Early (y.2.run r)) : Early (s.run r) ∧ y.2.batch = s.batch := by
  cases h
  case refused => exact ⟨a, rfl⟩
  case keep e _ => exact ⟨by rw [e]; trivial, rfl⟩
  all_goals simp [State.put, State.store, Early] at a
theorem batch : y.2.batch = s.batch ∨ ∃ rid b, y.2.batch = update s.batch rid (some b) ∧ (Early (s.run r) ∨ (s.batch rid).isSome) := by
  cases h
  case drop _ a _ => exact .inr ⟨_, _, rfl, .inr a⟩
  case bind e _ => exact .inr ⟨_, _, rfl, .inl (by rw [e]; trivial)⟩
  case ready e => exact .inr ⟨_, _, rfl, .inr (by rw [e]; rfl)⟩
  case take e _ => exact .inr ⟨_, _, rfl, .inr (by rw [e]; rfl)⟩
  all_goals exact .inl rfl
theorem opener {o} (e : y.1 = .coinOpener o) :
    ∃ t z tid c L, s.run r = .coinCommitted t z tid o c ∧ x = .coinCommitments L ∧ L s.secrets.id = some c := by
  cases h <;> cases e
  exact ⟨_, _, _, _, _, ‹_›, rfl, ‹_›⟩
theorem value {u} (e : y.1 = .valueShares u) : ∃ t rid view μ x kept, s.run r = .opened t rid view μ x kept := by
  cases h <;> cases e
  exact ⟨_, _, _, _, _, _, ‹_›⟩
theorem response {u} (e : y.1 = .responseShares u) : ∃ t rid view live, s.run r = .told t rid view live := by
  cases h <;> cases e
  exact ⟨_, _, _, _, ‹_›⟩
theorem opened (n : y.1 ≠ .refused) {t rid view μ b kept} (e : y.2.run r = .opened t rid view μ b kept) :
    (∃ S rid I m, x = .sign S rid I m) ∧ ∃ d u v, y.1 = .openers d u v := by
  cases h
  case refused => exact (n rfl).elim
  case take => exact ⟨⟨_, _, _, _, rfl⟩, _, _, _, rfl⟩
  all_goals simp [State.put, State.store] at e
theorem told (n : y.1 ≠ .refused) {t rid view live} (e : y.2.run r = .told t rid view live) : ∃ u, y.1 = .valueShares u := by
  cases h
  case refused => exact (n rfl).elim
  case tell => exact ⟨_, rfl⟩
  all_goals simp [State.put, State.store] at e
theorem spent {rid I} (a : Spent s rid I) : Spent y.2 rid I := by
  have far {rid' b} {s' : State E} (n : rid ≠ rid') (e : s'.batch = update s.batch rid' b) : Spent s' rid I := by
    simpa only [Spent, e, update_of_ne n] using a
  cases h
  case drop rid' _ _ =>
    by_cases n : rid = rid'
    exacts [.inl (n ▸ update_self ..), far n rfl]
  case bind e => exact far (by rintro rfl; simp [Spent, e] at a) rfl
  case ready e => exact far (by rintro rfl; simp [Spent, e] at a) rfl
  case take rid' _ _ _ _ _ _ _ _ _ _ _ e _ =>
    by_cases n : rid = rid'
    swap; · exact far n rfl
    subst n
    refine .inr ⟨_, _, _, _, update_self .., fun b m => ?_⟩
    rcases a with a | ⟨_, _, _, _, a, k⟩ <;> cases e.symm.trans a
    simp [k b m]
  all_goals exact a
theorem sign (n : y.1 ≠ .refused) {S rid I m} (e : x = .sign S rid I m) : Spent y.2 rid I ∧
    ∃ t view b kept, s.batch rid = some (.ready t view b kept) ∧ ∀ a ∈ I, (kept a).isSome := by
  cases h
  case refused => exact (n rfl).elim
  case stop no => exact (no _ _ _ _ e).elim
  case drop no => exact (no _ _ _ _ e).elim
  all_goals cases e
  exact ⟨.inr ⟨_, _, _, _, update_self .., fun a m => if_pos m⟩, _, _, _, _, ‹_›, ‹_›⟩
end Went

theorem Orderly.mono {l l' : List (Event E)} (h : Orderly l') (s : l ⊆ l') : Orderly l :=
  ⟨fun e a e' b => h.keeps e (s a) e' (s b), fun e a e' b => h.takes e (s a) e' (s b), fun e a e' b => h.tells e (s a) e' (s b),
    fun e a e' b => h.shuts e (s a) e' (s b)⟩
theorem pairs_cons {α : Type} {P : α → α → Prop} {a : α} {l : List α} (old : ∀ e ∈ l, ∀ e' ∈ l, P e e') (self : P a a)
    (new : ∀ e ∈ l, P a e ∧ P e a) : ∀ e ∈ a :: l, ∀ e' ∈ a :: l, P e e' := by
  simp only [List.forall_mem_cons]
  exact ⟨⟨self, fun e m => (new e m).1⟩, fun e m => ⟨(new e m).2, old e m⟩⟩
/-- What holds of the state and the past of a process of party j that sent the commitment c. -/
structure Tidy (j : Party) (c : Digest) (s : State E) (l : List (Event E)) : Prop where
  id : s.secrets.id = j
  early : ∀ r, Early (s.run r) → r = 0 ∧ ∀ rid, s.batch rid = none
  first : ∀ r t z tid o c', s.run r = .coinCommitted t z tid o c' → c' = c ∧ ∀ e ∈ l, ∀ o, e.output ≠ .coinOpener o
  one : ∀ rid rid', (s.batch rid).isSome → (s.batch rid').isSome → rid = rid'
  taken : ∀ e ∈ l, ∀ S rid I m, e.input = .sign S rid I m → Spent s rid I
  opened : ∀ r t rid view μ x kept, s.run r = .opened t rid view μ x kept → ∀ e ∈ l, e.run = r →
    (∀ u, e.output ≠ .valueShares u) ∧ ∀ u, e.output ≠ .responseShares u
  told : ∀ r t rid view live, s.run r = .told t rid view live → ∀ e ∈ l, e.run = r → ∀ u, e.output ≠ .responseShares u
  own : ∀ e ∈ l, ∀ L, e.input = .coinCommitments L → (∃ o, e.output = .coinOpener o) → L j = some c
  orderly : Orderly l
theorem Tidy.step {j c} {s : State E} {l r x y} (h : Tidy j c s l) (t : Takes (l.map (·.run)) r x) (w : Went s r x y)
    (n : y.1 ≠ .refused) : Tidy j c y.2 (⟨r, s.run r, x, y.1⟩ :: l) := by
  have new {S rid I m} (e : x = .sign S rid I m) : ∀ e' ∈ l, e'.run ≠ r := by
    subst e
    exact fun e' m q => t.2 (List.mem_map.2 ⟨e', m, q⟩)
  have values {u} (e : y.1 = .valueShares u) := let ⟨_, _, _, _, _, _, q⟩ := w.value e; h.opened _ _ _ _ _ _ _ q
  have responses {u} (e : y.1 = .responseShares u) := let ⟨_, _, _, _, q⟩ := w.response e; h.told _ _ _ _ _ q
  have openers {o} (e : y.1 = .coinOpener o) := let ⟨_, _, _, _, _, q, _⟩ := w.opener e; (h.first _ _ _ _ _ _ q).2
  have apart {S rid I m} (e : x = .sign S rid I m) (e') (n' : e' ∈ l) {S' rid' I' m'} (q : e'.input = .sign S' rid' I' m') :
      ∀ a ∈ I, a ∉ I' := fun a u v => by
    obtain ⟨-, _, _, _, kept, b, k⟩ := w.sign n e
    have sp := h.taken e' n' _ _ _ _ q
    obtain rfl : rid = rid' := h.one _ _ (by rw [b]; rfl) (by rcases sp with z | ⟨_, _, _, _, z, -⟩ <;> rw [z] <;> rfl)
    rcases sp with z | ⟨_, _, _, _, z, k'⟩ <;> cases b.symm.trans z
    simpa [k' a v] using k a u
  refine ⟨w.secrets ▸ h.id, fun r' a => ?_, fun r' _ _ _ _ _ a => ?_, fun d d' a a' => ?_, ?_, fun r' _ _ _ _ _ _ a => ?_,
    fun r' _ _ _ _ a => ?_, ?_, pairs_cons h.orderly.keeps (fun _ _ => rfl) fun e m => ?_,
    pairs_cons h.orderly.takes (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) fun e m => ?_,
    pairs_cons h.orderly.tells (fun _ _ _ => rfl) fun e m => ?_, pairs_cons h.orderly.shuts (fun _ _ _ => rfl) fun e m => ?_⟩
  · by_cases q : r' = r
    · subst q
      obtain ⟨b, e⟩ := w.early a
      exact e ▸ h.early _ b
    obtain ⟨rfl, b⟩ := h.early r' (w.other q ▸ a)
    rcases w.batch with e | ⟨d, _, -, e | e⟩
    · exact ⟨rfl, e ▸ b⟩
    · exact (q (h.early _ e).1.symm).elim
    · simp [b] at e
  · have q : r' ≠ r := by rintro rfl; exact w.fresh n a
    rw [w.other q] at a
    obtain ⟨b, k⟩ := h.first _ _ _ _ _ _ a
    refine ⟨b, List.forall_mem_cons.2 ⟨fun o e => ?_, k⟩⟩
    obtain ⟨_, _, _, _, _, e', -⟩ := w.opener e
    exact q ((h.early _ (by rw [a]; trivial)).1.trans (h.early _ (by rw [e']; trivial)).1.symm)
  · rcases w.batch with e | ⟨d₀, b₀, e, b | b⟩ <;> rw [e] at a a'
    · exact h.one _ _ a a'
    · have z {d} (a : (update s.batch d₀ (some b₀) d).isSome) : d = d₀ := by
        by_contra q; simp [update_of_ne q, (h.early _ b).2] at a
      exact (z a).trans (z a').symm
    · have z {d} (a : (update s.batch d₀ (some b₀) d).isSome) : (s.batch d).isSome := by
        by_cases q : d = d₀
        exacts [q ▸ b, update_of_ne q _ s.batch ▸ a]
      exact h.one _ _ (z a) (z a')
  · exact List.forall_mem_cons.2 ⟨fun _ _ _ _ e => (w.sign n e).1, fun e m _ _ _ _ q => w.spent (h.taken e m _ _ _ _ q)⟩
  · by_cases q : r' = r
    · subst q
      obtain ⟨⟨_, _, _, _, e⟩, _, _, _, o⟩ := w.opened n a
      exact List.forall_mem_cons.2 ⟨fun _ => by simp [o], fun e' m q => (new e e' m q).elim⟩
    · exact List.forall_mem_cons.2 ⟨fun e => (q e.symm).elim, h.opened _ _ _ _ _ _ _ (w.other q ▸ a)⟩
  · by_cases q : r' = r
    · subst q
      obtain ⟨_, o⟩ := w.told n a
      exact List.forall_mem_cons.2 ⟨fun _ => by simp [o], fun e' m q => (values o e' m q).2⟩
    · exact List.forall_mem_cons.2 ⟨fun e => (q e.symm).elim, h.told _ _ _ _ _ (w.other q ▸ a)⟩
  · refine List.forall_mem_cons.2 ⟨fun L e ⟨o, q⟩ => ?_, h.own⟩
    obtain ⟨_, _, _, _, _, a, rfl, b⟩ := w.opener q
    cases e
    exact h.id ▸ (h.first _ _ _ _ _ _ a).1 ▸ b
  · exact ⟨fun ⟨_, a⟩ ⟨_, b⟩ => (openers a e m _ b).elim, fun ⟨_, b⟩ ⟨_, a⟩ => (openers a e m _ b).elim⟩
  · exact ⟨fun _ _ _ _ _ _ _ _ a b => Or.rec (fun q => (new a e m q.symm).elim) fun ⟨k, u, v⟩ => (apart a e m b k u v).elim,
      fun _ _ _ _ _ _ _ _ b a => Or.rec (fun q => (new a e m q).elim) fun ⟨k, u, v⟩ => (apart a e m b k v u).elim⟩
  · exact ⟨fun q ⟨_, a⟩ ⟨_, b⟩ => ((values a e m q.symm).1 _ b).elim, fun q ⟨_, b⟩ ⟨_, a⟩ => ((values a e m q).1 _ b).elim⟩
  · exact ⟨fun q ⟨_, a⟩ ⟨_, b⟩ => (responses a e m q.symm _ b).elim, fun q ⟨_, b⟩ ⟨_, a⟩ => (responses a e m q _ b).elim⟩
end Graupel.Resets.Mirror
