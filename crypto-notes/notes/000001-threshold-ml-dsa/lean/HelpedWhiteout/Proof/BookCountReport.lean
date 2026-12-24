import HelpedWhiteout.Proof.BookCountLine
/-! # A report at Close covers the loads of all requests that its party bound -/
noncomputable section
namespace HelpedWhiteout.Book.Count
open Classical Finset Function
variable {n : ℕ} {D ι X Y : Type} {B : Board n} {s : State n D ι X Y}

/-- Party `i` has bound the request. -/
def Bound (l : List (Event n D ι X Y)) (i : Fin n) (rq : Request n D X) : Prop := ∃ b msg, .bound i b msg rq ∈ l
section
variable (B) (j : ι) (F : Finset (Request n D X)) (w : Request n D X → ℕ) (bd : Fin n → Request n D X → Prop)
/-- The sums of a process cover the requests whose tokens it has erased. -/
def Spent (i : Fin n) (rid : D) (h : Held n D ι X) : Prop :=
  ∑ rq ∈ F with rq.rid = rid ∧ bd i rq ∧ h.token rq.k = none, w rq ≤ h.report j
/-- A report covers all requests that its party bound. -/
def Told (i : Fin n) (rid : D) (rep : ι → ℕ) : Prop := ∑ rq ∈ F with rq.rid = rid ∧ bd i rq, w rq ≤ B.u * rep j
structure Covers (s : State n D ι X Y) : Prop where
  held : ∀ p a rid h, s.procs p = some a → a.held rid = some h → Spent j F w (Bound s.log) a.i rid h
  closed : ∀ i rid rep, .closed i rid rep ∈ s.log → Told B j F w (Bound s.log) i rid rep
end
variable {j : ι} {F : Finset (Request n D X)} {w : Request n D X → ℕ}

theorem bound_append {es l : List (Event n D ι X Y)} (h : ∀ i b msg rq, .bound i b msg rq ∉ es) : Bound (es ++ l) = Bound l := by
  funext i rq
  simp [Bound, h]
theorem Covers.put (c : Covers B j F w s) (p : ℕ) (a : Proc n D ι X) (es : List (Event n D ι X Y))
    (nb : ∀ i b msg rq, .bound i b msg rq ∉ es)
    (hc : ∀ i rid rep, .closed i rid rep ∈ es → Told B j F w (Bound s.log) i rid rep)
    (ha : ∀ rid h, a.held rid = some h → Spent j F w (Bound s.log) a.i rid h) : Covers B j F w (s.put p a es) := by
  have e : Bound (s.put p a es).log = Bound s.log := bound_append nb
  refine ⟨fun p' a' rid h hp hh => e ▸ ?_, fun i rid rep h => e ▸ (List.mem_append.1 h).elim (hc i rid rep) (c.closed i rid rep)⟩
  by_cases q : p' = p
  · subst q
    obtain rfl : a = a' := by simpa [State.put] using hp
    exact ha rid h hh
  · exact c.held p' a' rid h (by simpa [State.put, q] using hp) hh
theorem Covers.write (c : Covers B j F w s) (p : ℕ) (a : Proc n D ι X) (l : Ledger n D ι) (e : Saved n D ι → Event n D ι X Y)
    (he : ∀ sv, saved (e sv) = some sv)
    (ha : s.disk a.i = a.last → ∀ rid h, a.held rid = some h → Spent j F w (Bound s.log) a.i rid h) :
    Covers B j F w (s.write all p a l e) := by
  unfold State.write
  split_ifs with hd
  · have q := c.put p { a with last := l :: a.last } [e (l :: a.last)]
      (fun i b msg rq h => by have := he (l :: a.last); rw [← List.mem_singleton.1 h] at this; simp [saved] at this)
      (fun i rid rep h => by have := he (l :: a.last); rw [← List.mem_singleton.1 h] at this; simp [saved] at this) (ha (hd rfl))
    exact ⟨q.held, q.closed⟩
  · refine ⟨fun p' a' rid h hp hh => ?_, c.closed⟩
    by_cases q : p' = p
    · subst q
      simp at hp
    · exact c.held p' a' rid h (by simpa [q] using hp) hh
/-- A change of what a process keeps of one batch. -/
theorem Covers.hold (c : Covers B j F w s) {p : ℕ} {a : Proc n D ι X} (hp : s.procs p = some a) (rid : D) (o : Option (Held n D ι X))
    (ho : ∀ h, o = some h → Spent j F w (Bound s.log) a.i rid h) (rid' : D) (h : Held n D ι X) (hh : (a.hold rid o).held rid' = some h) :
    Spent j F w (Bound s.log) a.i rid' h := by
  by_cases q : rid' = rid
  · subst q
    exact ho h (by simpa [Proc.hold] using hh)
  · exact c.held p a rid' h hp (by simpa [Proc.hold, q] using hh)

/-- A party binds one request at each place. -/
theorem bound_inj (v : Inv B s) {i : Fin n} {rq rq' : Request n D X} (h : Bound s.log i rq) (h' : Bound s.log i rq')
    (hr : rq'.rid = rq.rid) (hk : rq'.k = rq.k) : rq' = rq := by
  obtain ⟨b, msg, h⟩ := h
  obtain ⟨b', msg', h'⟩ := h'
  exact (v.bound i b msg rq h).2.2.2.2.2 b' msg' rq' h' hr hk
/-- Requests at distinct places of a set weigh at most the peak for each place. -/
theorem sum_le_places (v : Inv B s) (hE : ∀ rq, w rq ≤ B.E) (i : Fin n) (rid : D) (G : Finset (Request n D X)) (A : Finset ℕ)
    (hG : ∀ rq ∈ G, rq.rid = rid ∧ Bound s.log i rq ∧ rq.k ∈ A) : ∑ rq ∈ G, w rq ≤ B.E * #A := by
  have : #G ≤ #A := card_le_card_of_injOn (·.k) (fun rq h => (hG rq h).2.2) fun rq h rq' h' e =>
    bound_inj v (hG rq' h').2.1 (hG rq h).2.1 ((hG rq h).1.trans (hG rq' h').1.symm) e
  calc ∑ rq ∈ G, w rq ≤ #G • B.E := sum_le_card_nsmul _ _ _ fun rq _ => hE rq
    _ ≤ B.E * #A := by rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ this

theorem Covers.close (v : Inv B s) (hu : 0 < B.u) (hE : ∀ rq, w rq ≤ B.E) {p : ℕ} {a : Proc n D ι X} {rid : D} {h : Held n D ι X}
    (hp : s.procs p = some a) (hh : a.held rid = some h) (c : Spent j F w (Bound s.log) a.i rid h) :
    Told B j F w (Bound s.log) a.i rid (h.closing B all) := by
  obtain ⟨-, -, -, -, -, ht⟩ := v.held p a rid h hp hh
  have hb := sum_le_places v hE a.i rid (F.filter fun rq => (rq.rid = rid ∧ Bound s.log a.i rq) ∧ ¬ h.token rq.k = none)
    {k ∈ range h.b.K | ∃ t ∈ h.token k, t.bound ≠ none} fun rq hq => by
      obtain ⟨-, ⟨hr, hb⟩, hk⟩ := mem_filter.1 hq
      obtain ⟨t, e⟩ := Option.ne_none_iff_exists'.1 hk
      obtain ⟨-, hK, hn, -⟩ := ht rq.k t e
      obtain ⟨b, msg, hb'⟩ := hb
      exact ⟨hr, ⟨b, msg, hb'⟩, mem_filter.2 ⟨mem_range.2 hK, t, e, fun z => hn z b msg rq hb' hr rfl⟩⟩
  unfold Told
  refine le_trans ?_ (le_smul_ceilDiv hu)
  rw [← sum_filter_add_sum_filter_not _ fun rq => h.token rq.k = none, filter_filter, filter_filter]
  refine Nat.add_le_add (le_trans (le_of_eq ?_) c) hb
  exact sum_congr (filter_congr fun rq _ => and_assoc) fun _ _ => rfl

theorem Covers.answer (v : Inv B s) {p k : ℕ} {a : Proc n D ι X} {rid : D} {h : Held n D ι X} {rq : Request n D X} {e : ι → ℕ}
    (hp : s.procs p = some a) (hh : a.held rid = some h) (hq : (h.token k).bind (·.bound) = some rq) (he : w rq ≤ e j)
    (c : Spent j F w (Bound s.log) a.i rid h) :
    Spent j F w (Bound s.log) a.i rid { h with token := update h.token k none, report := h.report + e } := by
  obtain ⟨t, ht, hq⟩ := Option.bind_eq_some_iff.1 hq
  obtain ⟨hr, hk, -, msg, hb⟩ := ((v.held p a rid h hp hh).2.2.2.2.2 k t ht).2.2.2 rq hq
  unfold Spent at *
  refine le_trans (sum_le_sum_of_subset (t := insert rq (F.filter fun rq => rq.rid = rid ∧ Bound s.log a.i rq ∧ h.token rq.k = none))
    fun x hx => ?_) ?_
  · obtain ⟨hF, xr, xb, xt⟩ := mem_filter.1 hx
    by_cases q : x.k = k
    · exact mem_insert.2 (.inl (bound_inj v ⟨_, msg, hb⟩ xb (xr.trans hr.symm) (q.trans hk.symm)))
    · exact mem_insert_of_mem (mem_filter.2 ⟨hF, xr, xb, by simpa [q] using xt⟩)
  · rw [sum_insert fun z => by simp [hk, ht] at z, add_comm]
    exact Nat.add_le_add c he

theorem Covers.reveal (c : Covers B j F w s) (v : Inv B s) {p : ℕ} {a : Proc n D ι X} {h : Held n D ι X} {rq : Request n D X}
    {t' : Token n D X} (msg : Y) (hp : s.procs p = some a) (hh : a.held rq.rid = some h) :
    Covers B j F w (s.put p (a.hold rq.rid (some { h with token := update h.token rq.k (some t') })) [.bound a.i h.b msg rq]) := by
  obtain ⟨-, -, one, -, nc, -⟩ := v.held p a _ h hp hh
  have old : ∀ i x, Bound (.bound a.i h.b msg rq :: s.log) i x → (i = a.i → x ≠ rq) → Bound s.log i x := by
    rintro i x ⟨b, m, hx⟩ hn
    rcases List.mem_cons.1 hx with e | hx
    · injection e with e1 _ _ e2
      exact absurd e2 (hn e1)
    · exact ⟨b, m, hx⟩
  refine ⟨fun p' a' rid h' hp' hh' => ?_, fun i rid rep hc => ?_⟩
  · have far : ∀ (i : Fin n) (g : Held n D ι X), (i = a.i → rid ≠ rq.rid) → Spent j F w (Bound s.log) i rid g →
        Spent j F w (Bound (.bound a.i h.b msg rq :: s.log)) i rid g := fun i g hn hs =>
      le_trans (sum_le_sum_of_subset fun x hx => by
        obtain ⟨hF, xr, xb, xt⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨hF, xr, old i x xb fun e q => hn e (by rw [← xr, q]), xt⟩) hs
    by_cases q : p' = p
    · subst q
      obtain rfl : a.hold rq.rid (some { h with token := update h.token rq.k (some t') }) = a' := by simpa [State.put] using hp'
      by_cases r : rid = rq.rid
      · subst r
        obtain rfl : { h with token := update h.token rq.k (some t') } = h' := by simpa [Proc.hold] using hh'
        refine le_trans (sum_le_sum_of_subset fun x hx => ?_) (c.held p' a _ h hp hh)
        obtain ⟨hF, xr, xb, xt⟩ := mem_filter.1 hx
        have xk : x.k ≠ rq.k := fun e => by simp [e] at xt
        exact mem_filter.2 ⟨hF, xr, old _ x xb fun _ e => xk (by rw [e]), by simpa [xk] using xt⟩
      · exact far _ _ (fun _ => r) (c.held p' a rid h' hp (by simpa [Proc.hold, r] using hh'))
    · have hp' : s.procs p' = some a' := by simpa [State.put, q] using hp'
      exact far _ _ (fun e r => q (one p' a' hp' e (by rw [← r, hh']; simp))) (c.held p' a' rid h' hp' hh')
  · have hc : .closed i rid rep ∈ s.log := by simpa [State.put] using hc
    refine le_trans (sum_le_sum_of_subset fun x hx => ?_) (c.closed i rid rep hc)
    obtain ⟨hF, xr, xb⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨hF, xr, old i x xb fun e q => nc rep (by rw [← e, ← q, xr]; exact hc)⟩

theorem Covers.next (c : Covers B j F w s) (v : Inv B s) (hu : 0 < B.u) (hE : ∀ rq, w rq ≤ B.E) (x : Move n D ι X Y)
    (ok : Ok B all s x) (id : Ideal B all s x) (hA : ∀ i rq e, .answered i rq e ∈ (next B all s x).log → w rq ≤ e j) :
    Covers B j F w (next B all s x) := by
  cases x with
  | start p i => exact c.put _ _ _ (by simp) (by simp) (by simp)
  | restore i sv =>
    have e : Bound (Book.next B all s (.restore i sv)).log = Bound s.log := bound_append (es := [.restore i]) (by simp)
    refine ⟨fun p a rid h hp hh => e ▸ ?_, fun i rid rep h => e ▸ c.closed i rid rep (by simpa [Book.next] using h)⟩
    obtain ⟨a', e', rfl⟩ := Option.map_eq_some_iff.1 hp
    exact c.held p a' rid h e' hh
  | hello p x =>
    simp only [Book.next]
    rcases hp : s.procs p with _ | a
    · exact c
    · exact c.put _ _ _ (by simp) (by simp) fun rid h => c.held p a rid h hp
  | deal p b keep cm =>
    obtain ⟨a, hp, -, -, hn, -, -⟩ := ok
    have hp : s.procs p = some a := hp
    simp only [Book.next, hp, Option.elim_some]
    split
    · rename_i room
      refine c.write _ _ _ _ (fun _ => rfl) fun hd => c.hold (a := a) hp b.rid _ fun h e => ?_
      refine le_trans (le_of_eq (sum_eq_zero fun rq hq => ?_)) (Nat.zero_le _)
      obtain ⟨-, hr, ⟨b', msg, hb⟩, -⟩ := mem_filter.1 hq
      obtain ⟨⟨sv, o, hd'⟩, -, hr', -⟩ := v.bound _ b' msg rq hb
      obtain rfl := id rfl ⟨fun _ => room trivial, fun a' e _ => by obtain rfl := Option.some.inj (hp.symm.trans e); exact hd⟩ _ b' sv o hd'
        (hr'.symm.trans hr)
      exact absurd rfl ((v.nonce p a _ hp hn).2.1 b' ⟨sv, o, hd'⟩)
    · split
      · exact c.write _ _ _ _ (fun _ => rfl) fun _ rid h => c.held p a rid h hp
      · exact c.put _ _ _ (by simp) (by simp) fun rid h => c.held p a rid h hp
  | admit p rid al =>
    obtain ⟨a, hp, hh⟩ := ok
    have hp : s.procs p = some a := hp
    obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 hh
    simp only [Book.next, State.onHeld, hp, hh, Option.elim_some]
    refine c.put _ _ _ (by cases al <;> simp) (by cases al <;> simp) (c.hold hp rid _ fun h' e => ?_)
    obtain rfl := Option.some.inj e
    exact c.held p a rid h hp hh
  | reveal p msg rq =>
    obtain ⟨a, hp, h, hh, -⟩ := ok
    have hp : s.procs p = some a := hp
    have hh : a.held rq.rid = some h := hh
    simp only [Book.next, State.onHeld, hp, hh, Option.elim_some]
    exact c.reveal v msg hp hh
  | answer p rid k e =>
    obtain ⟨a, hp, h, hh, -⟩ := ok
    have hp : s.procs p = some a := hp
    have hh : a.held rid = some h := hh
    simp only [Book.next, State.onHeld, hp, hh, Option.elim_some] at hA ⊢
    rcases hq : (h.token k).bind (·.bound) with _ | rq
    · exact c
    · rw [hq] at hA
      refine c.put _ _ _ (by simp) (by simp) (c.hold hp rid _ fun h' e' => ?_)
      obtain rfl := Option.some.inj e'
      refine Covers.answer v hp hh hq ?_ (c.held p a rid h hp hh)
      rcases e with _ | e
      · exact hE rq
      · exact hA a.i rq e (by simp [State.put])
  | close p rid =>
    obtain ⟨a, hp, h, hh, -⟩ := ok
    have hp : s.procs p = some a := hp
    have hh : a.held rid = some h := hh
    simp only [Book.next, State.onHeld, hp, hh, Option.elim_some, if_true]
    refine c.put _ _ _ (by simp) (fun i r rep e => ?_) (c.hold hp rid _ (by simp))
    injection List.mem_singleton.1 e with e1 e2 e3
    subst e1 e2 e3
    exact Covers.close v hu hE hp hh (c.held p a _ h hp hh)
  | settle p t R =>
    simp only [Book.next]
    rcases hp : s.procs p with _ | a
    · exact c
    · exact c.write _ _ _ _ (fun _ => rfl) fun _ rid h => c.held p a rid h hp

theorem covers (f : Facts) (hu : 0 < B.u) (hE : ∀ rq, w rq ≤ B.E) (r : Reach B all s)
    (hA : ∀ i rq e, .answered i rq e ∈ s.log → w rq ≤ e j) : Covers B j F w s := by
  induction r with
  | start => exact ⟨fun p a _ _ e => by simp [State.start] at e, fun _ _ _ e => by simp [State.start] at e⟩
  | step x r ok id ih => exact (ih fun i rq e h => hA i rq e (log_next x h)).next (f _ _ _ _ _ B _ r) hu hE x ok id hA
end HelpedWhiteout.Book.Count
