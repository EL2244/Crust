import ExactSeeds.Robust.Proof.Join.AccountsBooksWires
import ExactSeeds.Robust.Proof.Join.AccountsBooksEngine
/-! The books of a party beside the state of the batches. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Acc
open Classical Finset Function Common Setup Eng
open RobustTools (Extra)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {st st' : J.State} {m m' : J.extra.Mem} {x x' : J.extra.Held} {i : G.H} {b : ℕ}
  {B B' : J.Book}

/-- A book and its run. -/
structure Entry (m : J.extra.Mem) (x : J.extra.Held) (l : J.E.H) (B : J.Book) : Prop where
  known : x.known ≠ none
  le : B.run ≤ x.count l
  used : B.run = x.count l → x.salt l = none
  live : ∃ L, x.runs l B.run = some L ∧ J.X.parse B.x = some L.req ∧ L.view.rid = B.rid ∧ B.said = L.view.steps.map (·.1.e) ∧
    ∀ o ∈ B.out, Ready m l B.run ∧ o = L.result (x.table L.req.prog) l
/-- All books and their runs. -/
structure Link (st : J.State) (m : J.extra.Mem) (x : J.extra.Held) : Prop where
  known : st.known = none ↔ x.known = none
  count : ∀ i, (st.party i).salts = x.count (J.holder i)
  salted : ∀ l, x.salt l ≠ none → x.known ≠ none
  book : ∀ i (b : ℕ) B, (st.party i).books[b]? = some B → Entry m x (J.holder i) B
  apart : ∀ i (b b' : ℕ) B B', (st.party i).books[b]? = some B → (st.party i).books[b']? = some B' → B.run = B'.run → b = b'

theorem table_eq (h : x'.hid = x.hid) (k : x'.known = x.known) : x'.table = x.table ∧ x'.marks = x.marks := by
  constructor
  · funext P; simp only [Extra.Held.table, h, k]
  · simp only [Extra.Held.marks, h, k]
theorem Entry.frame {l l' n} (e : Entry m x l' B) (f : Frame l n m x m' x') (s : x'.salt l' = x.salt l' ∨ x'.salt l' = none)
    (o : ¬ (l' = l ∧ B.run = n)) : Entry m' x' l' B := by
  obtain ⟨L, a, k⟩ := e.live
  refine ⟨f.known ▸ e.known, f.count ▸ e.le, fun q => s.elim (·.trans (e.used (f.count ▸ q))) id, L, (f.others _ _ o).1.trans a, k.1, k.2.1,
    k.2.2.1, fun y hy => ?_⟩
  obtain ⟨⟨u, p, p'⟩, q⟩ := k.2.2.2 y hy
  exact ⟨⟨u, (f.others _ _ o).2.trans p, p'⟩, by rw [(table_eq f.hid f.known).1, q]⟩
theorem Entry.calm {l l' n} (e : Entry m x l' B) (c : Calm l n m x m' x') : Entry m' x' l' B := by
  by_cases o : l' = l ∧ B.run = n
  swap
  · exact e.frame c.toFrame (.inl (by rw [c.salt])) o
  obtain ⟨rfl, rfl⟩ := o
  obtain ⟨L, a, k⟩ := e.live
  obtain ⟨L', a', r, v⟩ := c.run L a
  refine ⟨c.known ▸ e.known, c.count ▸ e.le, fun q => c.salt ▸ e.used (c.count ▸ q), L', a', r ▸ k.1, v ▸ k.2.1, v ▸ k.2.2.1, fun y hy => ?_⟩
  obtain ⟨p, q⟩ := k.2.2.2 y hy
  obtain rfl : L = L' := Option.some.inj (a.symm.trans ((c.ready p).2.symm.trans a'))
  exact ⟨(c.ready p).1, by rw [(table_eq c.hid c.known).1, q]⟩
theorem Entry.drop (e : Entry m x (J.holder i) B) : Entry m x (J.holder i) { B with out := none } :=
  let ⟨L, a, k⟩ := e.live; ⟨e.known, e.le, e.used, L, a, k.1, k.2.1, k.2.2.1, nofun⟩

theorem Link.calm {l n} (k : Link st m x) (c : Calm l n m x m' x') : Link st m' x' :=
  ⟨c.known ▸ k.known, c.count ▸ k.count, c.known ▸ c.salt ▸ k.salted, fun i b B e => (k.book i b B e).calm c, k.apart⟩
theorem Link.same (k : Link st m x) (e : st'.known = st.known)
    (p : ∀ i, (st'.party i).books = (st.party i).books ∧ (st'.party i).salts = (st.party i).salts) : Link st' m x :=
  ⟨e ▸ k.known, fun i => (p i).2.trans (k.count i), k.salted, fun i => (p i).1 ▸ k.book i, fun i => (p i).1 ▸ k.apart i⟩
theorem put_party {p : J.Party} (j) : (st.put i p).party j = if j = i then p else st.party j := by
  simp only [State.put, update_apply]
theorem Link.keep (k : Link st m x) {p : J.Party} (e : p.books = (st.party i).books) (e' : p.salts = (st.party i).salts) :
    Link (st.put i p) m x := k.same rfl fun j => by
  rw [put_party]
  split_ifs with q
  exacts [q ▸ ⟨e, e'⟩, ⟨rfl, rfl⟩]
/-- The run of one book has moved, and the book follows. -/
theorem Link.set (k : Link st m x) (hB : (st.party i).books[b]? = some B) (f : Frame (G := J.E) (J.holder i) B.run m x m' x') (s : x'.salt = x.salt)
    (e : Entry m' x' (J.holder i) B') (r : B'.run = B.run) {p : J.Party} (e₁ : p.books = (st.party i).books.set b B')
    (e₂ : p.salts = (st.party i).salts) : Link (st.put i p) m' x' := by
  have get {j} {c : ℕ} {D} (h : ((st.put i p).party j).books[c]? = some D) :
      (j = i ∧ c = b ∧ D = B') ∨ (¬ (j = i ∧ c = b) ∧ (st.party j).books[c]? = some D) := by
    rw [put_party] at h
    split_ifs at h with q
    · subst q
      rw [e₁, List.getElem?_set] at h
      split_ifs at h with q'
      · exact .inl ⟨rfl, q'.symm, (Option.some.inj h).symm⟩
      · exact .inr ⟨fun z => q' z.2.symm, h⟩
    · exact .inr ⟨fun z => q z.1, h⟩
  refine ⟨f.known ▸ k.known, fun j => ?_, f.known ▸ s ▸ k.salted, fun j c D h => ?_, fun j c c' D D' h h' q => ?_⟩
  · rw [put_party, f.count]
    split_ifs with q
    exacts [q ▸ e₂.trans (k.count i), k.count j]
  · rcases get h with ⟨rfl, -, rfl⟩ | ⟨o, g⟩
    · exact e
    · refine (k.book j c D g).frame f (.inl (by rw [s])) fun z => ?_
      obtain rfl := J.holder.injective z.1
      exact o ⟨rfl, k.apart _ _ _ _ _ g hB z.2⟩
  · rcases get h with ⟨z, z₁, z₂⟩ | ⟨-, g⟩ <;> rcases get h' with ⟨z', z₁', z₂'⟩ | ⟨-, g'⟩
    · exact z₁.trans z₁'.symm
    · exact z₁.trans (k.apart _ _ _ _ _ hB (z ▸ g') (r.symm.trans (z₂ ▸ q)))
    · exact (k.apart _ _ _ _ _ (z' ▸ g) hB ((z₂' ▸ q).trans r)).trans z₁'.symm
    · exact k.apart _ _ _ _ _ g g' q
theorem Frame.refl {l n} : Frame l n m x m x := ⟨rfl, rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
/-- A new book on a new run. -/
theorem Link.add (k : Link st m x) (f : Frame (G := J.E) (J.holder i) (x.count (J.holder i)) m x m' x') (s : x.salt (J.holder i) ≠ none)
    (s' : x'.salt = update x.salt (J.holder i) none) {L} (run : x'.runs (J.holder i) (x.count (J.holder i)) = some L) {y rid r}
    (req : J.X.parse y = some L.req) (v : L.view = ⟨rid, []⟩) {p : J.Party}
    (e₁ : p.books = (st.party i).books ++ [⟨y, (st.party i).salts, rid, r, [], none⟩]) (e₂ : p.salts = (st.party i).salts) :
    Link (st.put i p) m' x' := by
  have old {c : ℕ} {D} (h : (st.party i).books[c]? = some D) : D.run ≠ x.count (J.holder i) := fun z => s ((k.book _ _ _ h).used z)
  have get {j} {c : ℕ} {D} (h : ((st.put i p).party j).books[c]? = some D) : (j = i ∧ c = (st.party i).books.length ∧
      D = ⟨y, (st.party i).salts, rid, r, [], none⟩) ∨ (st.party j).books[c]? = some D := by
    rw [put_party] at h
    split_ifs at h with q
    · subst q
      rw [e₁, List.getElem?_append] at h
      split_ifs at h with q'
      · exact .inr h
      · obtain ⟨z, h⟩ := List.getElem?_eq_some_iff.1 h
        simp only [List.length_singleton, Nat.lt_one_iff] at z
        exact .inl ⟨rfl, by omega, by simpa using h.symm⟩
    · exact .inr h
  refine ⟨f.known ▸ k.known, fun j => ?_, fun l z => ?_, fun j c D h => ?_, fun j c c' D D' h h' q => ?_⟩
  · rw [put_party, f.count]
    split_ifs with q
    exacts [q ▸ e₂.trans (k.count i), k.count j]
  · exact f.known ▸ k.salted _ s
  · rcases get h with ⟨rfl, -, rfl⟩ | g
    · exact ⟨f.known ▸ k.salted _ s, f.count ▸ (k.count j).le, fun _ => by rw [s', update_self], L, (k.count j).symm ▸ run, req, by rw [v],
        by rw [v]; rfl, nofun⟩
    · refine (k.book j c D g).frame f ?_ fun z => ?_
      · rw [s', update_apply]
        split_ifs
        exacts [.inr rfl, .inl rfl]
      · obtain rfl := J.holder.injective z.1
        exact old g z.2
  · rcases get h with ⟨z, z₁, z₂⟩ | g <;> rcases get h' with ⟨z', z₁', z₂'⟩ | g'
    · exact z₁.trans z₁'.symm
    · exact (old (z ▸ g') (q.symm.trans ((congrArg Book.run z₂).trans (k.count _)))).elim
    · exact (old (z' ▸ g) (q.trans ((congrArg Book.run z₂').trans (k.count _)))).elim
    · exact k.apart _ _ _ _ _ g g' q
theorem Link.draw (k : Link st m x) (n : x.known ≠ none) (g) : Link (st.put i { st.party i with salts := (st.party i).salts + 1 }) m
    { x with count := update x.count (J.holder i) (x.count (J.holder i) + 1), salt := update x.salt (J.holder i) (some g) } := by
  have books (j) : ((st.put i { st.party i with salts := (st.party i).salts + 1 }).party j).books = (st.party j).books := by
    rw [put_party]
    split_ifs with q
    exacts [q ▸ rfl, rfl]
  refine ⟨k.known, fun j => ?_, fun _ _ => n, fun j c D h => ?_, fun j => books j ▸ k.apart j⟩
  · rw [put_party]
    split_ifs with q
    · subst q; simp only [update_self, k.count]
    · simp only [update_of_ne (J.holder.injective.ne q), k.count]
  · have e := k.book j c D (books j ▸ h)
    refine ⟨n, ?_, ?_, e.live⟩ <;> by_cases q : J.holder j = J.holder i
    · simpa only [q, update_self] using (q ▸ e.le).trans (Nat.le_succ _)
    · simpa only [update_of_ne q] using e.le
    · have := q ▸ e.le
      simp only [q, update_self]
      omega
    · simpa only [update_of_ne q] using e.used
theorem Link.fixed (k : Link st m x) : Fixed st := fun i h z => by
  obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨b, hb⟩ := List.getElem?_of_mem hB
  exact (k.book i b B hb).known (k.known.1 z)
theorem Link.fix (k : Link st m x) (n : st.known = none) (y z) : Link { st with known := some y } m { x with known := some z } :=
  ⟨by simp, k.count, fun _ _ => nofun, fun i b B h => ((k.book i b B h).known (k.known.1 n)).elim, k.apart⟩

/-- Memory equals description. -/
theorem Link.store {a : Rho × Mat} (fit : J.Fits a.2) (k : Link st m x) (s : Pair) (μ : G.Streams) (j : G.H) :
    st.store a s (reads μ) j = unfold (st.party j).books (hold (st.key a s j) (x.table, x.marks, mixed μ st) j) := by
  unfold State.store Engine.store unfold
  congr 1
  · funext c w
    unfold points
    rcases Shares.Wire.batch c w with _ | b
    · rfl
    rcases e : (st.party j).books[b]? with _ | B
    · simp only [e]; rfl
    obtain ⟨L, -, p, q, r, o⟩ := (k.book j b B e).live
    rcases d : B.out with _ | y
    · funext t; simp only [e, Option.bind_some, d, Option.elim, Book.described]; rfl
    · simp only [e, Option.bind_some, d, Option.elim]
      obtain rfl := (o y d).2
      exact described_eq (z := (x.table, x.marks, mixed μ st)) fit _ p q r d c w
  · funext y z t; cases z <;> rfl
  · funext r g c e P σ l; cases e <;> rfl
end ExactSeeds.Robust.Join.Proof.Acc
