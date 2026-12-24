import Sylvanite.Spec.Uc.Functionality
/-! The tickets of the functionality are covered by answered requests that no session made. -/
namespace Sylvanite.Final.Uc.Fn
variable (pre : Bytes → Bytes) (n : ℕ) {f g : Fn} {l : List Triple} {b : ℕ → Bytes → ℕ}

/-- The prefixes of the requests in `l` under key `i` and `tag` that no session under that key has. -/
def owed (f : Fn) (l : List Triple) (i : ℕ) (tag : Bytes) : Finset Bytes :=
  ((l.filter fun a => (a.1, a.2.1) = (i, tag)).map fun a => pre a.2.2).toFinset.filter
    fun p => ¬ f.keys[i]?.join.any fun r => f.started pre r tag p

/-- `l` lists the accepted requests and `b` counts tickets that were spent. -/
structure Paid (f : Fn) (l : List Triple) (b : ℕ → Bytes → ℕ) : Prop where
  le : ∀ i tag, b i tag + f.tickets i tag ≤ n * (owed pre f l i tag).card
  known : ∀ a ∈ l, a.1 < f.keys.length
  nodup : f.keys.reduceOption.Nodup

theorem mem_owed {i tag p} : p ∈ owed pre f l i tag ↔ (∃ req, (i, tag, req) ∈ l ∧ pre req = p) ∧
    ∀ r, f.keys[i]? = some (some r) → f.started pre r tag p = false := by
  simp only [owed, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq]
  refine and_congr ⟨?_, ?_⟩ ?_
  · rintro ⟨⟨_, _, q⟩, ⟨h, rfl, rfl⟩, e⟩; exact ⟨q, h, e⟩
  · rintro ⟨q, h, e⟩; exact ⟨_, ⟨h, rfl, rfl⟩, e⟩
  · rcases f.keys[i]? with _ | _ | r <;> simp

variable {pre n}
namespace Paid

theorem init : Paid pre n {} [] fun _ _ => 0 := ⟨fun _ _ => Nat.zero_le _, by simp, by simp⟩

/-- A step that keeps the keys, starts nothing and gives no ticket. -/
theorem of_le (h : Paid pre n f l b) {b'} (hk : g.keys = f.keys)
    (hs : ∀ r t p, g.started pre r t p → f.started pre r t p)
    (ht : ∀ i t, b' i t + g.tickets i t ≤ b i t + f.tickets i t) : Paid pre n g l b' := by
  refine ⟨fun i t => (ht i t).trans ((h.le i t).trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun p hp => ?_))),
    hk ▸ h.known, hk ▸ h.nodup⟩
  rw [mem_owed] at hp ⊢
  exact ⟨hp.1, fun r e => Bool.eq_false_iff.2 fun s => by simpa [hs _ _ _ s] using hp.2 r (hk ▸ e)⟩

theorem congr (h : Paid pre n f l b) (hk : g.keys = f.keys) (hs : g.sessions = f.sessions)
    (ht : g.tickets = f.tickets) : Paid pre n g l b :=
  h.of_le hk (fun _ _ _ => by simp [started, hs]) fun _ _ => by rw [ht]

/-- Tickets spent under a key that is not corrupt are counted. -/
theorem spend (h : Paid pre n f l b) {i t k} (e : f.spend i t k = some g) :
    Paid pre n g l fun j u => b j u + if (j, u) = (i, t) ∧ i ∉ f.corrupt then k else 0 := by
  unfold Fn.spend at e
  split_ifs at e with c c' <;> cases e
  · simpa [c] using h
  · refine h.of_le rfl (fun _ _ _ => id) fun j u => ?_
    by_cases e : (j, u) = (i, t)
    · cases e; simp [c]; omega
    · simp [e]

theorem forget (h : Paid pre n f l b) {b'} (e : ∀ i t, b' i t ≤ b i t) : Paid pre n f l b' :=
  h.of_le rfl (fun _ _ _ => id) fun i t => Nat.add_le_add_right (e i t) _

theorem settle (h : Paid pre n f l b) {v s r o is} (e : f.settle pre v s r o = some (is, g)) : Paid pre n g l b := by
  simp only [Fn.settle, Option.bind_eq_bind] at e
  split_ifs at e
  all_goals
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨ls, -, _, -, e⟩ := e
    split at e
    · split_ifs at e
      · simp at e; exact e.2 ▸ h
      · simp only [Option.bind_eq_some_iff] at e
        obtain ⟨g', e', e⟩ := e
        simp at e; exact e.2 ▸ (h.spend e').forget fun _ _ => Nat.le_add_right ..
    · simp at e; exact e.2 ▸ h

theorem grant (h : Paid pre n f (f.answers.map Prod.fst) b) {i} (hi : i < f.keys.length) (tag req) :
    Paid pre n (f.grant pre n i tag req) ((i, tag, req) :: f.answers.map Prod.fst) b := by
  have sub : ∀ j u, owed pre f (f.answers.map Prod.fst) j u ⊆ owed pre f ((i, tag, req) :: f.answers.map Prod.fst) j u :=
    fun j u p hp => by
      rw [mem_owed] at hp ⊢
      obtain ⟨⟨q, a, e⟩, c⟩ := hp
      exact ⟨⟨q, .tail _ a, e⟩, c⟩
  have kn : ∀ a ∈ (i, tag, req) :: f.answers.map Prod.fst, a.1 < f.keys.length := List.forall_mem_cons.2 ⟨hi, h.known⟩
  unfold Fn.grant
  split_ifs with c
  · exact ⟨fun j u => (h.le j u).trans (Nat.mul_le_mul_left _ (Finset.card_le_card (sub j u))), kn, h.nodup⟩
  · refine ⟨fun j u => ?_, kn, h.nodup⟩
    change b j u + (f.tickets j u + _) ≤ n * (owed pre f _ j u).card
    split_ifs with e
    · cases e
      simp only [Bool.or_eq_true, not_or] at c
      have : (owed pre f (f.answers.map Prod.fst) i tag).card + 1 ≤ _ :=
        Finset.card_lt_card (Finset.ssubset_iff_of_subset (sub i tag) |>.2 ⟨pre req, (mem_owed _).2
          ⟨⟨req, .head _, rfl⟩, fun r e => by simpa [e] using c.2⟩, fun hm => by
            obtain ⟨⟨q, a, e⟩, -⟩ := (mem_owed _).1 hm
            obtain ⟨x, hx, e'⟩ := List.mem_map.1 a
            exact c.1 (List.any_eq_true.2 ⟨x, hx, by simp [e', e]⟩)⟩)
      have := Nat.mul_le_mul_left n this
      have := h.le i tag
      rw [mul_add] at *
      omega
    · exact (h.le j u).trans (Nat.mul_le_mul_left _ (Finset.card_le_card (sub j u)))

theorem owner (h : Paid pre n f l b) {i r} (e : f.keys[i]? = some (some r)) : f.owner r = some i := by
  have := h.nodup
  unfold Fn.owner
  generalize f.keys = ks at *
  induction ks generalizing i with
  | nil => simp at e
  | cons k ks ih =>
    cases i with
    | zero => simp at e; simp [e, List.idxOf?_cons]
    | succ i =>
      have e' : ks[i]? = some (some r) := by simpa using e
      have hk : k ≠ some r := by
        rintro rfl
        exact (List.nodup_cons.1 this).1 (List.reduceOption_mem_iff.2 (List.mem_of_getElem? e'))
      have hn : ks.reduceOption.Nodup := by cases k <;> simp_all
      simp [List.idxOf?_cons, hk, ih e' hn]

/-- A new session with a fresh prefix, or a start that failed. -/
theorem start (h : Paid pre n f (f.answers.map Prod.fst) b) (s : Option Session)
    (hs : ∀ x ∈ s, f.fresh pre x.ref x.tag x.req) :
    Paid pre n { f with sessions := f.sessions ++ [s] } (f.answers.map Prod.fst) b := by
  refine ⟨fun i t => (h.le i t).trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun p hp => ?_)), h.known, h.nodup⟩
  rw [mem_owed] at hp ⊢
  refine ⟨hp.1, fun r e => ?_⟩
  have := hp.2 r e
  simp only [started, List.any_append, Bool.or_eq_false_iff] at this ⊢
  refine ⟨this, ?_⟩
  rcases s with _ | x
  · rfl
  · obtain ⟨q, a, rfl⟩ := hp.1
    obtain ⟨y, hy, e'⟩ := List.mem_map.1 a
    simp only [List.any_cons, Option.any_some, List.any_nil, Bool.or_false, decide_eq_false_iff_not, Prod.mk.injEq]
    rintro ⟨rfl, rfl, e''⟩
    have := hs x rfl
    simp only [fresh, h.owner e, Option.any_some, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact Bool.eq_false_iff.1 this.2 (List.any_eq_true.2 ⟨y, hy, by simp [e', e'']⟩)

theorem close (h : Paid pre n f l b) {j s} (e : f.sessions[j]?.join = some s) :
    Paid pre n { f with sessions := f.sessions.set j (some { s with isOpen := false }) } l b := by
  refine h.of_le rfl (fun r t p hp => ?_) fun _ _ => le_rfl
  obtain ⟨x, hx, c⟩ := List.any_eq_true.1 hp
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact List.any_eq_true.2 ⟨x, hx, c⟩
  · exact List.any_eq_true.2 ⟨some s, List.mem_of_getElem? (Option.join_eq_some_iff.1 e), c⟩

theorem key (h : Paid pre n f l b) (k : Option Bytes) (hk : ∀ r ∈ k, some r ∉ f.keys) :
    Paid pre n { f with keys := f.keys ++ [k] } l b := by
  refine ⟨fun i t => (h.le i t).trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun p hp => ?_)),
    fun a ha => by simpa using Nat.lt_succ_of_lt (h.known a ha), ?_⟩
  · rw [mem_owed] at hp ⊢
    obtain ⟨⟨q, a, e⟩, c⟩ := hp
    exact ⟨⟨q, a, e⟩, fun r e => c r (by rwa [List.getElem?_append_left (h.known _ a)] at e)⟩
  · rw [List.reduceOption_append]
    cases k with
    | none => simpa using h.nodup
    | some r =>
      exact List.nodup_append.2 ⟨h.nodup, by simp, fun x hx y hy e => by
        simp at hy; exact hk r rfl (hy ▸ e ▸ List.reduceOption_mem_iff.1 hx)⟩

/-- **Tickets against a game's counters.** `log` holds the reference, tag and request of each accepted request and
`mine` only requests of sessions. The tickets spent under the pairs `P` are at most `n` for each distinct logged
request outside `mine` that `q` selects. -/
theorem sum_le (h : Paid pre n f l b) {log mine : List (Bytes × Bytes × Bytes)} (P : Finset (ℕ × Bytes))
    (q : Bytes × Bytes × Bytes → Prop) [DecidablePred q]
    (hlog : ∀ a ∈ l, ∃ r, f.keys[a.1]? = some (some r) ∧ (r, a.2) ∈ log)
    (hmine : ∀ m ∈ mine, f.started pre m.1 m.2.1 (pre m.2.2))
    (hq : ∀ x ∈ P, ∀ r, f.keys[x.1]? = some (some r) → ∀ req, q (r, x.2, req)) :
    ∑ x ∈ P, b x.1 x.2 ≤ n * (log.dedup.filter fun a => a ∉ mine ∧ q a).length := by
  classical
  refine (Finset.sum_le_sum fun x _ => (Nat.le_add_right ..).trans (h.le x.1 x.2)).trans ?_
  rw [← Finset.mul_sum, ← Finset.card_sigma, ← List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _)]
  refine Nat.mul_le_mul_left _ (Finset.card_le_card_of_surjOn
    (fun a => ⟨((f.owner a.1).getD 0, a.2.1), pre a.2.2⟩) ?_)
  rintro ⟨x, p⟩ hx
  obtain ⟨hx, hp⟩ := Finset.mem_sigma.1 hx
  obtain ⟨⟨req, a, rfl⟩, c⟩ := (mem_owed _).1 hp
  obtain ⟨r, e, hl⟩ := hlog _ a
  refine ⟨(r, x.2, req), ?_, by simp [h.owner e]⟩
  simp only [List.coe_toFinset, List.mem_filter, List.mem_dedup, Set.mem_ofPred_eq, decide_eq_true_eq]
  exact ⟨hl, fun hm => by simpa [c r e] using hmine _ hm, hq x hx r e req⟩
end Paid

end Sylvanite.Final.Uc.Fn
