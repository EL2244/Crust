import ExactSeeds.Shares.Proof.FactsFrame
/-! Steps that keep the order of acts while no party sends a new message. -/
noncomputable section
namespace ExactSeeds.Shares.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (hintOf HasSent Has Keeps Going Passed Reach Extends going_set)
open Protocol (Started Batch Run)
variable {X : Setup} {u u' v : X.G.Sight} {m m' : X.Mem} {st st' st'' : X.St} {p p' : X.Pub} {pend pend' : X.Pend} {i j : X.G.H}
  {g : X.G.Dg} {n b : ℕ} {B : Batch X.Γ.N}

theorem keeps_refl (st : X.St) : Keeps st st :=
  ⟨fun h => ⟨_, h, rfl, id, id, id⟩, id, fun h => ⟨_, h, .refl _⟩, id, id, id, id, id, id⟩
theorem keeps_trans (k : Keeps st st') (k' : Keeps st' st'') : Keeps st st'' :=
  ⟨fun h => let ⟨_, h, a⟩ := k.batch h; let ⟨_, h, b⟩ := k'.batch h
      ⟨_, h, b.1.trans a.1, b.2.1 ∘ a.2.1, b.2.2.1 ∘ a.2.2.1, b.2.2.2 ∘ a.2.2.2⟩,
    k'.approves ∘ k.approves,
    fun h => let ⟨_, h, a⟩ := k.runs h; let ⟨_, h, b⟩ := k'.runs h
      ⟨_, h, b.1.trans a.1, b.2.1 ∘ a.2.1, a.2.2.1.trans b.2.2.1, a.2.2.2 ∘ b.2.2.2⟩,
    k'.joined ∘ k.joined, k'.done ∘ k.done, k'.settled ∘ k.settled, k'.errors ∘ k.errors, k'.seen ∘ k.seen, k'.signed ∘ k.signed⟩
theorem hasSent_mono (k : Keeps st st') {r w} (h : HasSent X.Γ st j r w) : HasSent X.Γ st' j r w :=
  let ⟨_, hx, e⟩ := h; let ⟨x', h', q⟩ := k.mem_runs hx; ⟨x', h', q.1.trans e.1, q.2.1 e.2.1, e.2.2.trans q.2.2.1⟩
/-- A step that starts no run. -/
theorem has_back (k : Keeps st st') (l : (st'.party j).runs.length = (st.party j).runs.length) {r} (h : Has st' j r) : Has st j r := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨n, hx⟩ := List.getElem?_of_mem hx
  have lt := l ▸ (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨x', h', q⟩ := k.runs (List.getElem?_eq_getElem lt)
  cases hx.symm.trans h'
  exact ⟨_, List.getElem_mem lt, q.1.symm⟩

/-! ## The record of batches -/

/-- The public memory on batches agrees with the ideal engine. -/
structure Books (m : X.Mem) (st : X.St) : Prop where
  reqs : m.reqs = st.batches.map (·.req)
  going : ∀ b, m.digest b ≠ none ↔ Going st b
  passed : ∀ b, m.passed b ↔ Passed st b
  known : m.known = none → (∀ g, m.offers g = none) ∧ ∀ b, ¬ Going st b
theorem Order.books (o : Order p pend) : Books p.m p.st := ⟨o.reqs, o.going, o.passed, o.known⟩
namespace Books
variable (h : Books m st)
include h
theorem lt (b) (k : m.digest b ≠ none) : b < m.reqs.length := by
  obtain ⟨B, e, -⟩ := (h.going b).1 k
  simpa [h.reqs] using (List.getElem?_eq_some_iff.1 e).1
theorem same (e : st'.batches = st.batches) (r : m'.reqs = m.reqs) (d : m'.digest = m.digest) (q : m'.passed = m.passed)
    (k : m'.known = none → m.known = none ∧ ∀ g, m.offers g = none → m'.offers g = none) : Books m' st' :=
  ⟨by rw [r, e, h.reqs], fun b => by rw [d, h.going, Going, Going, e], fun b => by rw [q, h.passed, Passed, Passed, e],
    fun n => ⟨fun g => (k n).2 g ((h.known (k n).1).1 g), fun b => by rw [Going, e]; exact (h.known (k n).1).2 b⟩⟩
theorem state (e : st'.batches = st.batches) : Books m st' := h.same e rfl rfl rfl fun k => ⟨k, fun _ => id⟩
theorem put (e : st'.batches = st.batches) (i n x) : Books (m.put i n x) st' := h.same e rfl rfl rfl fun k => ⟨k, fun _ => id⟩
theorem runs (e : st'.batches = st.batches) (x) : Books { m with runs := x } st' := h.same e rfl rfl rfl fun k => ⟨k, fun _ => id⟩
theorem join (e : st'.batches = st.batches) (b : ℕ) : Books { m with offers := fun g => (m.offers g).filter (·.b ≠ b) } st' :=
  h.same e rfl rfl rfl fun k => ⟨k, fun _ q => by simp [q]⟩
theorem fix (known key) : Books { m.name none key with known := some known } st := h.same rfl rfl rfl rfl fun k => by cases k
theorem offer (g y) : Books (m.offer g y) st := h.same rfl rfl rfl rfl fun k => by cases k
theorem request (r) (e : st'.batches = st.batches ++ [⟨r, false, false, false⟩]) : Books { m with reqs := m.reqs ++ [r] } st' := by
  have at' (b : ℕ) (f : Batch X.Γ.N → Bool) (n : f ⟨r, false, false, false⟩ = false) :
      (∃ B, st'.batches[b]? = some B ∧ f B = true) ↔ ∃ B, st.batches[b]? = some B ∧ f B = true := by
    rw [e]
    refine ⟨fun ⟨B, k, q⟩ => ⟨B, ?_, q⟩, fun ⟨B, k, q⟩ => ⟨B, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 k).1], q⟩⟩
    rw [List.getElem?_append] at k
    split_ifs at k
    · exact k
    · obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? k); simp [n] at q
  exact ⟨by simp [e, h.reqs], fun b => (h.going b).trans (at' b (·.going) rfl).symm, fun b => (h.passed b).trans (at' b (·.passed) rfl).symm,
    fun k => ⟨(h.known k).1, fun b q => (h.known k).2 b ((at' b (·.going) rfl).1 q)⟩⟩
omit h in
/-- A flag of the batches after one batch has changed. -/
theorem flag_set {B'} (k : st.batches[b]? = some B) (e : st'.batches = st.batches.set b B') (f : Batch X.Γ.N → Bool) (c : ℕ) :
    (∃ D, st'.batches[c]? = some D ∧ f D = true) ↔ if c = b then f B' = true else ∃ D, st.batches[c]? = some D ∧ f D = true := by
  rw [e]
  split_ifs with q
  · subst q; simp [List.getElem?_set_self (List.getElem?_eq_some_iff.1 k).1]
  · rw [List.getElem?_set_ne (Ne.symm q)]
omit h in
theorem flag_same {B'} (k : st.batches[b]? = some B) (e : st'.batches = st.batches.set b B') (f : Batch X.Γ.N → Bool) (q : f B' = f B)
    (c : ℕ) : (∃ D, st'.batches[c]? = some D ∧ f D = true) ↔ ∃ D, st.batches[c]? = some D ∧ f D = true := by
  rw [flag_set k e]
  split_ifs with q'
  · subst q'; simp [k, q]
  · rfl
omit h in
theorem reqs_set {B'} (k : st.batches[b]? = some B) (e : st'.batches = st.batches.set b B') (q : B'.req = B.req) :
    st'.batches.map (·.req) = st.batches.map (·.req) := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 k
  rw [e, List.map_set, q, ← List.map_set, List.set_getElem_self]
theorem spoil {r} (k : st.batches[b]? = some ⟨r, true, false, false⟩) (e : st'.batches = st.batches.set b ⟨r, true, true, false⟩) :
    Books m st' :=
  ⟨h.reqs.trans (reqs_set k e rfl).symm, fun c => (h.going c).trans (flag_same k e (·.going) rfl c).symm,
    fun c => (h.passed c).trans (flag_same k e (·.passed) rfl c).symm,
    fun n => ⟨(h.known n).1, fun c q => (h.known n).2 c ((flag_same k e (·.going) rfl c).1 q)⟩⟩
theorem go {y} (o : m.offers g = some y) (k : st.batches[b]? = some B) (e : st'.batches = st.batches.set b { B with going := true }) :
    Books { m with digest := update m.digest b (some g) } st' := by
  refine ⟨h.reqs.trans (reqs_set k e rfl).symm, fun c => ?_, fun c => (h.passed c).trans (flag_same k e (·.passed) rfl c).symm,
    fun n => by simp [(h.known n).1 g] at o⟩
  refine Iff.trans ?_ (flag_set k e (·.going) c).symm
  split_ifs with q
  · simp [q]
  · simp only [update_of_ne q]; exact h.going c
theorem verdict (pass : Bool) (points) (k : st.batches[b]? = some B)
    (e : st'.batches = st.batches.set b { B with passed := B.passed || pass }) :
    Books (if pass ∧ ¬ m.passed b then { m.name (some b) points with passed := update m.passed b True } else m) st' := by
  have go := flag_same k e (·.going) rfl
  have ps := fun c => (flag_set k e (·.passed) c).symm
  have hb : m.passed b ↔ B.passed = true := (h.passed b).trans (by simp [Passed, k])
  split_ifs with q
  all_goals refine ⟨h.reqs.trans (reqs_set k e rfl).symm, fun c => (h.going c).trans (go c).symm, fun c => Iff.trans ?_ (ps c),
    fun n => ⟨(h.known n).1, fun c q => (h.known n).2 c ((go c).1 q)⟩⟩
  all_goals split_ifs with q'
  · simp [q', q.1]
  · simp only [update_of_ne q']; exact h.passed c
  · subst q'; rw [hb] at q ⊢; cases pass <;> simp_all
  · exact h.passed c
end Books

/-! ## The order -/

/-- What a step does to run `n` of party `i`: it stays, it is closed, it waits for its round of approval, or it is about to send. -/
def Fate (p p' : X.Pub) (pend pend' : X.Pend) (i : X.G.H) (n : ℕ) : Prop :=
  ((p'.m.runs i)[n]? = (p.m.runs i)[n]? ∧ (p'.st.party i).runs[n]? = (p.st.party i).runs[n]? ∧
    ∀ v, pend' = some (i, n, v) ↔ pend = some (i, n, v)) ∨
  ((p'.m.runs i)[n]? = some none ∧ (∃ z, (p'.st.party i).runs[n]? = some z ∧ z.live = false) ∧ ∀ v, pend' ≠ some (i, n, v)) ∨
  (∃ u, (p'.m.runs i)[n]? = some (some (false, u)) ∧ (p'.st.party i).runs[n]? = some ⟨u.req, false, [], true⟩ ∧ p'.Leads u ∧
    u.round = 0 ∧ (∀ u', p'.Leads u' → u'.req = u.req → ¬ p'.said u'.g i) ∧ ∀ v, pend' ≠ some (i, n, v)) ∨
  ∃ v x, pend' = some (i, n, v) ∧ (p'.m.runs i)[n]? = some (some x) ∧ i ∉ X.C ∧ p'.Leads v ∧ v.step X.t ≠ .stop ∧ ¬ p'.said v.g i ∧
    p'.Came i v ∧ p'.Newest i v ∧ ∃ live : Bool, (p'.st.party i).runs[n]? = some ⟨v.req, true, v.view, live⟩ ∧ (live ↔ v.Goes X.t)
/-- A step in which no party sends a message of a round. -/
structure Mute (p p' : X.Pub) : Prop where
  later : Later p.m p.T p'.m p'.T
  keeps : Keeps p.st p'.st
  reach : Reach X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf p'.st
  books : Books p'.m p'.st
  said : ∀ g j, p'.said g j ↔ p.said g j
/-- The general step. -/
theorem Order.move (o : Order p pend) (s : Mute p p') (length : ∀ i, (p'.m.runs i).length = (p'.st.party i).runs.length)
    (corrupt : ∀ i ∈ X.C, p'.m.runs i = [])
    (named : ∀ j r, Has p'.st j r → Has p.st j r ∨ (X.Named p'.m r ∧ p'.T (.name (p'.m.naming r)) ≠ none))
    (fate : ∀ i n, Fate p p' pend pend' i n)
    (maced : ∀ g j, p'.maced g j ↔ ∃ r, Has p'.st j r ∧ p'.T (.name (p'.m.naming r)) = some g ∧ X.Γ.approval = true ∧ r.again = false)
    (tokens : ∀ j y, y ∈ (p'.st.party j).tokens → y ∈ (p.st.party j).tokens ∨
      ∃ r : RunReq X.Γ.N, (r.msg, r.O, r.S) = y ∧ Started X.Γ X.C p'.st r.S r) : Order p' pend' := by
  have l := s.later
  have up g j := (s.said g j).2
  have down g j := (s.said g j).1
  refine ⟨s.reach, s.books.reqs, s.books.going, s.books.passed, s.books.known, l.tidy, length, corrupt, fun j r h => ?_,
    fun i n h => ?_, fun i n u h q => ?_, fun i n u h q => ?_, fun i n v e => ?_, fun g j h => ?_, fun j u u' h h' c c' e => ?_, maced,
    fun j y h => ?_⟩
  · refine (named j r h).elim (fun h => ?_) id
    obtain ⟨a, b⟩ := o.named j r h
    obtain ⟨d, b⟩ := Option.ne_none_iff_exists'.1 b
    exact ⟨(l.named a).1, by rw [(l.named a).2.1, l.table _ _ b]; simp⟩
  · rcases fate i n with ⟨a, b, -⟩ | ⟨-, b, -⟩ | ⟨_, a, -⟩ | ⟨_, _, -, a, -⟩
    exacts [b ▸ o.shut i n (a ▸ h), b, by simp [h] at a, by simp [h] at a]
  · rcases fate i n with ⟨a, b, c⟩ | ⟨a, -⟩ | ⟨_, a, b⟩ | ⟨_, _, a, -⟩
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := o.waits i n u (a ▸ h) fun v e => q v ((c v).2 e)
      exact ⟨b ▸ k₁, l.leads k₂, k₃, fun u' h' e d => k₄ u' (o.old l h' (down _ _ d)) e (down _ _ d)⟩
    · simp [h] at a
    · cases h.symm.trans a; exact ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1⟩
    · exact (q _ a).elim
  · rcases fate i n with ⟨a, b, c⟩ | ⟨a, -⟩ | ⟨_, a, b⟩ | ⟨_, _, a, -⟩
    · obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := o.runs i n u (a ▸ h) fun v e => q v ((c v).2 e)
      exact ⟨b ▸ k₁, l.leads k₂, k₃, up _ _ k₄, k₅.later l o fun _ => down _ _⟩
    · simp [h] at a
    · simp [h] at a
    · exact (q _ a).elim
  · rcases fate i n with ⟨a, b, c⟩ | ⟨-, -, a⟩ | ⟨_, -, -, -, -, -, a⟩ | ⟨_, _, a, b, c, d⟩
    · obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ := o.pend i n v ((c v).1 e)
      refine ⟨k₁, ?_, l.leads k₃, k₄, fun d => k₅ (down _ _ d), k₆.later l up k₃, k₇.later l o fun _ => down _ _, b ▸ k₈⟩
      exact not_le.1 fun q => by simp [List.getElem?_eq_none q, List.getElem?_eq_getElem k₂] at a
    · exact (a v e).elim
    · exact (a v e).elim
    · cases e.symm.trans a
      exact ⟨c, (List.getElem?_eq_some_iff.1 b).1, d⟩
  · obtain ⟨u, k₁, k₂, k₃, k₄, k₅, k₆⟩ := o.said g j (down _ _ h)
    exact ⟨u, l.leads k₁, k₂, k₃, hasSent_mono s.keeps k₄, k₅, k₆.later l up k₁⟩
  · exact (o.line j u u' (o.old l h (down _ _ c)) (o.old l h' (down _ _ c')) (down _ _ c) (down _ _ c') e).imp l.path l.path
  · exact (tokens j y h).elim (fun h => let ⟨r, a, b⟩ := o.tokens j y h; ⟨r, a, s.keeps.started b⟩) id
/-- The general step that starts no run and sends no MACs. -/
theorem Order.shift (o : Order p pend) (s : Mute p p') (maced : ∀ g j, p'.maced g j ↔ p.maced g j)
    (length : ∀ i, (p'.m.runs i).length = (p.m.runs i).length ∧ (p'.st.party i).runs.length = (p.st.party i).runs.length)
    (fate : ∀ i n, Fate p p' pend pend' i n)
    (tokens : ∀ j y, y ∈ (p'.st.party j).tokens → y ∈ (p.st.party j).tokens ∨
      ∃ r : RunReq X.Γ.N, (r.msg, r.O, r.S) = y ∧ Started X.Γ X.C p'.st r.S r) : Order p' pend' := by
  refine o.move s (fun i => by rw [(length i).1, (length i).2, o.length]) (fun i h => ?_)
    (fun j r h => .inl (has_back s.keeps (length j).2 h)) fate (fun g j => ?_) tokens
  · exact List.length_eq_zero_iff.1 (by rw [(length i).1, o.corrupt i h]; rfl)
  · rw [maced, o.maced]
    refine exists_congr fun r => ⟨fun ⟨a, b, c⟩ => ⟨a.mono s.keeps, ?_, c⟩, fun ⟨a, b, c⟩ => ?_⟩
    · rw [(s.later.named (o.named j r a).1).2.1]; exact s.later.table _ _ b
    · have a := has_back s.keeps (length j).2 a
      obtain ⟨d, k⟩ := Option.ne_none_iff_exists'.1 (o.named j r a).2
      rw [(s.later.named (o.named j r a).1).2.1, s.later.table _ _ k] at b
      exact ⟨a, b ▸ k, c⟩
/-- A step that moves no run keeps the order. -/
theorem Order.frame (o : Order p pend) (s : Mute p p') (maced : ∀ g j, p'.maced g j ↔ p.maced g j) (mem : p'.m.runs = p.m.runs)
    (runs : ∀ i, (p'.st.party i).runs = (p.st.party i).runs) (tokens : ∀ j y, y ∈ (p'.st.party j).tokens → y ∈ (p.st.party j).tokens) :
    Order p' pend :=
  o.shift s maced (fun i => ⟨by rw [mem], by rw [runs]⟩) (fun i n => .inl ⟨by rw [mem], by rw [runs], fun _ => Iff.rfl⟩)
    fun j y h => .inl (tokens j y h)
/-- The table and the public memory grow beside the same state of the ideal engine. -/
theorem Order.grow (o : Order p pend) {T'} (l : Later p.m p.T m' T') (b : Books m' p.st) (mem : m'.runs = p.m.runs) :
    Order { p with m := m', T := T' } pend :=
  o.frame ⟨l, keeps_refl _, o.reach, b, fun _ _ => Iff.rfl⟩ (fun _ _ => Iff.rfl) mem (fun _ => rfl) fun _ _ => id
end ExactSeeds.Shares.Proof.Setup
