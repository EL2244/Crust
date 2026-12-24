import ExactSeeds.SlotBatch.Proof.Joined.UsableMoved
/-! # At a pass, what gives no output is closed and dropped -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open Protocol (Local Item partsOf newOf)
open ExactSeeds.Proof (dropAt)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {i : G.H} {p : Local Γ.N}

theorem sweep_hold (p : Local Γ.N) (y k x) : (sweep p y).hold k x = p.hold k x ∨ (sweep p y).hold k x = .gone ∨
    ((sweep p y).hold k x = .free ∧ ∃ a, p.hold k x = .bound a) := by
  unfold sweep
  split
  · split_ifs
    · simp only [Local.close]
      split_ifs with c
      · obtain ⟨a, -, e⟩ := c; exact .inr (.inr ⟨rfl, a, e⟩)
      · exact .inr (.inl rfl)
      · exact .inl rfl
    · exact .inl rfl
  · rename_i k' x'
    split_ifs
    · by_cases c : k = k'
      · subst c
        by_cases d : x = x'
        · subst d; simp [dropAt]
        · simp [dropAt, update_of_ne d]
      · simp [dropAt, update_of_ne c]
    · exact .inl rfl
  · exact .inl rfl
theorem sweeps_keep {I : Local Γ.N → Prop} (hI : ∀ p y, I p → I (sweep p y)) (l : List _) (h : I p) : I (l.foldl sweep p) := by
  induction l generalizing p with
  | nil => exact h
  | cons y l ih => exact ih (hI _ _ h)
theorem sweeps_reach {I D : Local Γ.N → Prop} (hI : ∀ p y, I p → I (sweep p y)) (hD : ∀ p y, D p → D (sweep p y)) {y}
    (go : ∀ p, I p → D (sweep p y)) {l : List _} (m : y ∈ l) (h : I p) : D (l.foldl sweep p) := by
  induction l generalizing p with
  | nil => cases m
  | cons z l ih =>
    rcases List.mem_cons.1 m with rfl | m
    exacts [sweeps_keep hD l (go _ h), ih m (hI _ _ h)]
/-- No item is bound to the attempt. -/
def Unbound (a : Name) (p : Local Γ.N) : Prop := ∀ k x, p.hold k x ≠ .bound a
theorem Unbound.sweep {a} (h : Unbound a p) (y) : Unbound a (sweep p y) := fun k x e => by
  rcases sweep_hold p y k x with c | c | ⟨c, -⟩ <;> rw [c] at e
  exacts [h k x e, (nomatch e), (nomatch e)]
theorem unbound_close (p : Local Γ.N) (a) : Unbound a (p.close Γ [a]) := fun k x e => by
  simp only [Local.close] at e
  split_ifs at e with c
  exact c ⟨a, List.mem_singleton_self a, e⟩
/-- A ready attempt that the list closes ends closed, with nothing bound to it. -/
theorem sweeps_close {a} {l : List (Protocol.Ask Γ.N noRule)} (m : .closeAttempt i a ∈ l) (h : p.ready a = true) :
    (l.foldl sweep p).ready a = false ∧ Unbound a (l.foldl sweep p) := by
  refine sweeps_reach (I := fun p => p.ready a = true ∨ Unbound a p) (D := fun p => p.ready a = false ∧ Unbound a p)
    (fun p y h => h.elim (fun r => ?_) fun u => .inr (u.sweep y)) (fun p y h => ⟨?_, h.2.sweep y⟩) (fun p h => ?_) m (.inl h)
  · unfold sweep
    split
    · rename_i x
      split_ifs
      · by_cases c : a = x
        · subst c; exact .inr (unbound_close p a)
        · exact .inl (by simp [Local.close, c, r])
      · exact .inl r
    · split_ifs <;> exact .inl r
    · exact .inl r
  · exact Bool.eq_false_iff.2 fun e => by simpa [h.1] using (fades_sweep (E := 0) p y).ready a e
  · simp only [sweep]
    split_ifs with r
    exacts [⟨by simp [Local.close], unbound_close p a⟩, ⟨by simpa using r, h.resolve_left r⟩]
/-- An item that is free or gone, and that the list drops, ends gone. -/
theorem sweeps_drop {k x} {l : List (Protocol.Ask Γ.N noRule)} (m : .drop i k x ∈ l) (h : p.hold k x = .free ∨ p.hold k x = .gone) :
    (l.foldl sweep p).hold k x = .gone := by
  refine sweeps_reach (I := fun p => p.hold k x = .free ∨ p.hold k x = .gone) (D := fun p => p.hold k x = .gone)
    (fun p y h => ?_) (fun p y h => by_contra fun e => (fades_sweep (E := 0) p y).hold k x e h) (fun p h => ?_) m h
  · rcases sweep_hold p y k x with c | c | ⟨c, -⟩
    exacts [c ▸ h, .inr c, .inl c]
  · simp only [sweep]
    split_ifs with r
    exacts [by simp [dropAt], h.resolve_left r]
theorem sweeps_bound {k x a} (l : List (Protocol.Ask Γ.N noRule)) (h : p.hold k x = .bound a ∨ p.hold k x = .free) :
    let q := l.foldl sweep p
    q.hold k x = .bound a ∨ q.hold k x = .free ∨ q.hold k x = .gone := by
  refine sweeps_keep (I := fun p => p.hold k x = .bound a ∨ p.hold k x = .free ∨ p.hold k x = .gone) (fun p y h => ?_) l
    (h.imp_right .inl)
  rcases sweep_hold p y k x with c | c | ⟨c, -⟩
  exacts [c ▸ h, .inr (.inr c), .inr (.inl c)]

/-- The part of a kind of item. -/
def partOf : Item → Part | .kept => .kept | .fresh => .fresh | .gate => .low
variable {b : ℕ} {r : BatchReq Γ.N} {gives : Part → ℕ → Prop}
theorem unused_ready {a} (l : a < r.attempts.length)
    (h : ((unused i b r gives).foldl sweep (p.verdict b r true)).ready (b, a) = true) : gives .low a := by
  by_contra n
  have m : Protocol.Ask.closeAttempt i (b, a) ∈ unused (ρ := noRule) i b r gives := by simp [unused, l, n]
  rw [(sweeps_close m (by simp [Local.verdict, l])).1] at h
  cases h
theorem unused_part {k j} (g : k ≠ .gate) (l : j < newOf r k)
    (parts : ∀ a, gives .low a → (partsOf r k)[a]? = some (b, j) → gives (partOf k) j)
    (h : ((unused i b r gives).foldl sweep (p.verdict b r true)).hold k (b, j) ≠ .gone) : gives (partOf k) j := by
  by_contra n
  refine h ?_
  unfold unused
  simp only [List.append_assoc]
  rw [List.foldl_append]
  refine sweeps_drop (i := i) (by cases k <;> simp_all [newOf, partOf]) ?_
  by_cases m : (b, j) ∈ partsOf r k
  · have e : (partsOf r k)[(partsOf r k).idxOf (b, j)]? = some (b, j) := List.getElem?_idxOf m
    have lt : (partsOf r k).idxOf (b, j) < r.attempts.length := by
      have := List.idxOf_lt_length_of_mem m
      cases k <;> simp_all [partsOf]
    refine (sweeps_bound (a := (b, (partsOf r k).idxOf (b, j))) _ (.inl (by simp [Local.verdict, l, m]))).resolve_left ?_
    exact (sweeps_close (i := i) (by simpa [lt] using fun c => n (parts _ c e)) (by simp [Local.verdict, lt])).2 _ _
  · refine sweeps_keep (I := fun p => p.hold k (b, j) = .free ∨ p.hold k (b, j) = .gone) (fun p y h => ?_) _
      (.inl (by simp [Local.verdict, l, m]))
    rcases sweep_hold p y k (b, j) with c | c | ⟨c, -⟩
    exacts [c ▸ h, .inr c, .inl c]

theorem mapM_get {α β : Type} {f : α → Option β} {l : List α} {l' : List β} (h : l.mapM f = some l') {n : ℕ} {q}
    (e : l'[n]? = some q) : ∃ p, l[n]? = some p ∧ f p = some q := by
  induction l generalizing l' n with
  | nil => cases h; cases e
  | cons x l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    cases n with
    | zero => cases e; exact ⟨x, rfl, hy⟩
    | succ n => exact ih hys e
/-- An attempt that gives output has new parts that give output. -/
theorem gives_parts {x n number shown a q} (lt : ∀ rid, ∀ m ∈ number rid, m < n) (h : J.request x n number = some r)
    (g : J.gives x shown .low a) (e : r.attempts[a]? = some q) :
    (q.1.1 = n → J.gives x shown .kept q.1.2) ∧ (q.2.1 = n → J.gives x shown .fresh q.2.2) := by
  simp only [request, order, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨y, ⟨z, hz, hy⟩, as, has, rfl⟩ := h
  obtain ⟨t, ht, f⟩ := mapM_get has e
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at f
  obtain ⟨q₁, f₁, q₂, f₂, rfl⟩ := f
  have new {u w : Name} (f : (if u.1 = 0 then some (n, u.2) else (·, u.2) <$> number (y.source u.1)) = some w) (c : w.1 = n) :
      u.1 = 0 ∧ u.2 = w.2 := by
    split_ifs at f with d
    · cases f; exact ⟨d, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 f
      exact absurd c (lt _ m hm).ne
  simp only [Setup.gives, hz, Option.elim_some, Prep.Design.Picker.reading, hy, Batch.Opened.Gives, List.getD_eq_getElem?_getD, ht,
    Option.getD_some, reduceCtorEq, false_imp_iff, and_true, forall_const] at g ⊢
  exact ⟨fun c => (new f₁ c).2 ▸ g.2.1 (new f₁ c).1, fun c => (new f₂ c).2 ▸ g.2.2 (new f₂ c).1⟩
end ExactSeeds.SlotBatch.Joined.Proof
