import ExactSeeds.Robust.Proof.FactsFrame
import ExactSeeds.Robust.Proof.Rules
/-! The public record of batches agrees with the ideal engine after each step. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Protocol (Batch)
variable {X : Setup} {m m' : X.Mem} {st st' st'' : X.St} {p : X.Pub} {pend : X.Pend} {j : X.G.H} {g : X.G.Dg} {b : ℕ} {B : Batch X.Γ.N}

theorem keeps_refl (st : X.St) : Keeps st st :=
  ⟨fun h => ⟨_, h, rfl, id, id, id⟩, id, fun h => ⟨_, h, .refl _⟩, id, id, id, id, id, id, id⟩
theorem keeps_trans (k : Keeps st st') (k' : Keeps st' st'') : Keeps st st'' :=
  ⟨fun h => let ⟨_, h, a⟩ := k.batch h; let ⟨_, h, b⟩ := k'.batch h
      ⟨_, h, b.1.trans a.1, b.2.1 ∘ a.2.1, b.2.2.1 ∘ a.2.2.1, b.2.2.2 ∘ a.2.2.2⟩,
    k'.approves ∘ k.approves,
    fun h => let ⟨_, h, a⟩ := k.runs h; let ⟨_, h, b⟩ := k'.runs h; ⟨_, h, b.1.trans a.1, a.2.1.trans b.2.1, a.2.2 ∘ b.2.2⟩,
    k'.joined ∘ k.joined, k'.done ∘ k.done, k'.audits ∘ k.audits, k'.settled ∘ k.settled, k'.errors ∘ k.errors, k'.seen ∘ k.seen,
    k'.signed ∘ k.signed⟩
/-- A step that starts no run. -/
theorem has_back (k : Keeps st st') (l : (st'.party j).runs.length = (st.party j).runs.length) {r} (h : Has st' j r) : Has st j r := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨n, hx⟩ := List.getElem?_of_mem hx
  have lt := l ▸ (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨x', h', q⟩ := k.runs (List.getElem?_eq_getElem lt)
  cases hx.symm.trans h'
  exact ⟨_, List.getElem_mem lt, q.1.symm⟩

/-- The public memory on batches agrees with the ideal engine. -/
structure Books (m : X.Mem) (st : X.St) : Prop where
  reqs : m.reqs = st.batches.map (·.req)
  going : ∀ b, m.digest b ≠ none ↔ Going st b
  passed : ∀ b, m.passed b ↔ Passed st b
  known : m.known = none → (∀ g, m.offers g = none) ∧ ∀ b, ¬ Going st b
  shown : ∀ g, (m.offers g ≠ none ∨ ∃ b, m.digest b = some g) → m.shown g
theorem Order.books (o : Order p pend) : Books p.m p.st := ⟨o.reqs, o.going, o.passed, o.known, o.shown⟩
namespace Books
variable (h : Books m st)
include h
theorem lt (b) (k : m.digest b ≠ none) : b < m.reqs.length := by
  obtain ⟨B, e, -⟩ := (h.going b).1 k
  simpa [h.reqs] using (List.getElem?_eq_some_iff.1 e).1
theorem same (e : st'.batches = st.batches) (r : m'.reqs = m.reqs) (d : m'.digest = m.digest) (q : m'.passed = m.passed)
    (k : m'.known = none → m.known = none ∧ ∀ g, m.offers g = none → m'.offers g = none) (s : ∀ g, m.shown g → m'.shown g)
    (o : ∀ g, m'.offers g ≠ none → m.offers g ≠ none ∨ m'.shown g) : Books m' st' :=
  ⟨by rw [r, e, h.reqs], fun b => by rw [d, h.going, Going, Going, e], fun b => by rw [q, h.passed, Passed, Passed, e],
    fun n => ⟨fun g => (k n).2 g ((h.known (k n).1).1 g), fun b => by rw [Going, e]; exact (h.known (k n).1).2 b⟩,
    fun g n => n.elim (fun n => (o g n).elim (fun n => s g (h.shown g (.inl n))) id) fun n => s g (h.shown g (.inr (d ▸ n)))⟩
/-- The memory differs in fields on tasks, rounds and accounts only. -/
theorem aside (e : st'.batches = st.batches) (a b c d f) :
    Books { m with tasks := a, ended := b, trail := c, proved := d, signed := f } st' :=
  h.same e rfl rfl rfl (fun k => ⟨k, fun _ => id⟩) (fun _ => id) fun _ => .inl
theorem state (e : st'.batches = st.batches) : Books m st' := h.aside e _ _ _ _ _
theorem join (e : st'.batches = st.batches) (b : ℕ) : Books { m with offers := fun g => (m.offers g).filter (·.b ≠ b) } st' :=
  h.same e rfl rfl rfl (fun k => ⟨k, fun _ q => by simp [q]⟩) (fun _ => id) fun g k => .inl fun q => k (by simp [q])
theorem fix (known key) : Books { m.name none key with known := some known } st :=
  h.same rfl rfl rfl rfl (fun k => by cases k) (fun _ => id) fun _ => .inl
theorem offer (g y) : Books (m.offer g y) st := by
  refine h.same rfl rfl rfl rfl (fun k => by cases k) (fun g' k => ?_) fun g' k => ?_ <;> by_cases e : g' = g
  · simp [Mem.offer, e]
  · simpa [Mem.offer, e] using k
  · simp [Mem.offer, e]
  · exact .inl (by simpa [Mem.offer, e] using k)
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
    fun k => ⟨(h.known k).1, fun b q => (h.known k).2 b ((at' b (·.going) rfl).1 q)⟩, h.shown⟩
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
    fun n => ⟨(h.known n).1, fun c q => (h.known n).2 c ((flag_same k e (·.going) rfl c).1 q)⟩, h.shown⟩
theorem go {y} (o : m.offers g = some y) (k : st.batches[b]? = some B) (e : st'.batches = st.batches.set b { B with going := true }) :
    Books { m with digest := update m.digest b (some g) } st' := by
  refine ⟨h.reqs.trans (reqs_set k e rfl).symm, fun c => ?_, fun c => (h.passed c).trans (flag_same k e (·.passed) rfl c).symm,
    fun n => by simp [(h.known n).1 g] at o, fun g' n => h.shown g' (n.elim .inl fun ⟨c, n⟩ => ?_)⟩
  · refine Iff.trans ?_ (flag_set k e (·.going) c).symm
    split_ifs with q
    · simp [q]
    · simp only [update_of_ne q]; exact h.going c
  · by_cases q : c = b
    · simp only [q, update_self, Option.some.injEq] at n
      exact .inl (by simp [← n, o])
    · exact .inr ⟨c, by simpa only [update_of_ne q] using n⟩
theorem verdict (pass : Bool) (points) (k : st.batches[b]? = some B)
    (e : st'.batches = st.batches.set b { B with passed := B.passed || pass }) :
    Books (if pass ∧ ¬ m.passed b then { m.name (some b) points with passed := update m.passed b True } else m) st' := by
  have go := flag_same k e (·.going) rfl
  have ps := fun c => (flag_set k e (·.passed) c).symm
  have hb : m.passed b ↔ B.passed = true := (h.passed b).trans (by simp [Passed, k])
  split_ifs with q
  all_goals refine ⟨h.reqs.trans (reqs_set k e rfl).symm, fun c => (h.going c).trans (go c).symm, fun c => Iff.trans ?_ (ps c),
    fun n => ⟨(h.known n).1, fun c q => (h.known n).2 c ((go c).1 q)⟩, h.shown⟩
  all_goals split_ifs with q'
  · simp [q', q.1]
  · simp only [update_of_ne q']; exact h.passed c
  · subst q'; rw [hb] at q ⊢; cases pass <;> simp_all
  · exact h.passed c
end Books
end ExactSeeds.Robust.Proof.Setup
