import KeyMoves.Proof.FactsTime

/-! # Runs in time: how a run starts, grows and ends -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st st' s s' : State T} {tr : List (State T)} {p q n m : ℕ} {r r' r'' : Run T} {x : Act T}

/-- Run number `n` of `p` had this form at some time. -/
def Was (tr : List (State T)) (p n : ℕ) (r : Run T) : Prop := ∃ s ∈ tr, (s.place p).runs n = some r
theorem Was.mono {tr' : List (State T)} (a : Was tr p n r) (h : tr ⊆ tr') : Was tr' p n r := by obtain ⟨s, hs, e⟩ := a; exact ⟨s, h hs, e⟩
theorem Was.cons (a : Was tr p n r) : Was (st :: tr) p n r := a.mono (List.subset_cons_self _ _)
theorem Was.head (e : (st.place p).runs n = some r) : Was (st :: tr) p n r := ⟨st, .head _, e⟩
/-- The line of the role lies outside the set `C` of its committee. -/
def Run.Good (D : Design T) (r : Run T) (l : Role) : Prop := l.index ∉ (r.invite.side l.new).bad D
/-- A later form of the same run. -/
structure Run.Grows (r r' : Run T) : Prop where
  (invite : r'.invite = r.invite) (me : r'.me = r.me) (out : r'.out = r.out) (point : r'.point = r.point)
  one : 1 ≤ r.step → r'.list = r.list ∧ r'.got = r.got ∧ r'.disputed = r.disputed
  two : 2 ≤ r.step → r'.task = r.task ∧ r'.rid = r.rid
  four : 4 ≤ r.step → r'.node = r.node ∧ r'.mask = r.mask ∧ r'.share = r.share ∧ r'.row = r.row
  (five : 5 ≤ r.step → r'.seals = r.seals) (six : 6 ≤ r.step → r'.coin = r.coin) (seven : 7 ≤ r.step → r'.rows = r.rows ∧ r'.th = r.th)
  (nine : 9 ≤ r.step → r'.opening = r.opening) (ten : 10 ≤ r.step → r'.offset = r.offset)
  same : r'.step = r.step → r'.th = r.th ∧ r'.seals = r.seals
  opened : 2 ≤ r.step → r'.opened = r.opened
theorem Run.Grows.refl (r : Run T) : r.Grows r := by constructor <;> simp
theorem Run.Grows.symm (h : r.Grows r') (e : r'.step = r.step) : r'.Grows r := by
  obtain ⟨a, b, c, d, f1, f2, f4, f5, f6, f7, f9, f10, g, o⟩ := h
  rw [← e] at f1 f2 f4 f5 f6 f7 f9 f10 o
  constructor <;> (try intro h) <;> simp_all
theorem Run.Grows.trans (h : r.Grows r') (h' : r'.Grows r'') (a : r.step ≤ r'.step) (b : r'.step ≤ r''.step) : r.Grows r'' where
  invite := h'.invite.trans h.invite
  me := h'.me.trans h.me
  out := h'.out.trans h.out
  point := h'.point.trans h.point
  one e := by simp only [h'.one (e.trans a), h.one e, and_self]
  two e := by simp only [h'.two (e.trans a), h.two e, and_self]
  four e := by simp only [h'.four (e.trans a), h.four e, and_self]
  five e := (h'.five (e.trans a)).trans (h.five e)
  six e := (h'.six (e.trans a)).trans (h.six e)
  seven e := by simp only [h'.seven (e.trans a), h.seven e, and_self]
  nine e := (h'.nine (e.trans a)).trans (h.nine e)
  ten e := (h'.ten (e.trans a)).trans (h.ten e)
  same e := by simp only [h'.same (by omega), h.same (by omega), and_self]
  opened e := (h'.opened (e.trans a)).trans (h.opened e)
theorem Run.Next.grows (h : r.Next D st p n x r') : r.step ≤ r'.step ∧ r.Grows r' ∧ r.opened ⊆ r'.opened := by
  cases h <;> refine ⟨by simp [*], ?_, by simp⟩ <;> constructor <;> (try intro h) <;> first | omega | (simp at h; omega) | simp
theorem Run.Grows.sets (h : r.Grows r') (e : 2 ≤ r.step) : r'.sets = r.sets := by simp only [Run.sets, (h.two e).1]
theorem Run.Grows.cast (h : r.Grows r') (e : 2 ≤ r.step) : r'.cast = r.cast := by simp only [Run.cast, h.sets e]
theorem Run.Grows.others (h : r.Grows r') (e : 2 ≤ r.step) : r'.others = r.others := by simp only [Run.others, h.sets e, h.me]
theorem Run.Grows.key (h : r.Grows r') (e : 2 ≤ r.step) : r'.key D = r.key D := Run.key_congr h.me h.out (h.one (by omega)).2.1 (h.two e).2
theorem Run.Grows.rows (h : r.Grows r') {old new} : r'.Rows old new ↔ r.Rows old new := by simp only [Run.Rows, h.invite]
theorem Run.Grows.good (h : r.Grows r') {l} : r'.Good D l ↔ r.Good D l := by simp only [Run.Good, h.invite]

/-- Induction along the forms of one run. -/
theorem Trace.run_ind (h : Trace D C k tr) {P : Run T → Prop}
    (start : ∀ s₀ x s₁ pre r, StepIn D C k tr s₀ x s₁ pre → s₀.Starts D p r → n = (s₀.place p).count → (s₁.place p).runs n = some r → P r)
    (next : ∀ s₀ x s₁ pre r r', StepIn D C k tr s₀ x s₁ pre → s₀.Live D p n r → r.Next D s₀ p n x r' → (s₁.place p).runs n = some r' → P r → P r')
    (a : Was tr p n r) : P r := by
  obtain ⟨s, hs, e⟩ := a
  refine h.all (P := fun s => ∀ r, (s.place p).runs n = some r → P r) (by simp) (fun s₀ pre x s₁ f _ d ih r e => ?_) hs r e
  have i : StepIn D C k tr s₀ x s₁ pre := ⟨f, h.suffix f (by simp), d⟩
  rcases d.run_step e with a | ⟨-, a, -, b⟩ | ⟨r₀, a, b⟩
  · exact ih r a
  · exact start _ _ _ _ _ i b a e
  · exact next _ _ _ _ _ _ i a b e (ih _ a.run)
/-- The number of a run lies below the count. -/
theorem Trace.run_lt (h : Trace D C k (st :: tr)) (a : Was (st :: tr) p n r) : n < (st.place p).count := by
  obtain ⟨s, hs, e⟩ := a
  refine lt_of_lt_of_le (h.all (P := fun s => ∀ r, (s.place p).runs n = some r → n < (s.place p).count) (by simp)
    (fun s₀ pre x s₁ _ _ d ih r e => ?_) hs r e) ((h.before hs).count p)
  rcases d.run_step e with a | ⟨-, -, a, -⟩ | ⟨r₀, a, -⟩
  · exact (ih _ a).trans_le (d.count p)
  · omega
  · exact (ih _ a.run).trans_le (d.count p)
/-- A live run is a later form of each form that it had. -/
theorem Trace.rises (h : Trace D C k (st :: tr)) (a : Was (st :: tr) p n r) (e : (st.place p).runs n = some r') :
    r.step ≤ r'.step ∧ r.Grows r' ∧ r.opened ⊆ r'.opened := by
  refine Trace.ind (P := fun st tr => ∀ r', Was (st :: tr) p n r → (st.place p).runs n = some r' → r.step ≤ r'.step ∧ r.Grows r' ∧ r.opened ⊆ r'.opened)
    (by simp) (fun st tr _ ih r' ⟨s, hs, a⟩ => ih r' ⟨s, by simpa using hs, a⟩) (fun st tr x st' h d ih r' ⟨s, hs, a⟩ e => ?_) h r' a e
  rcases List.mem_cons.1 hs with rfl | hs
  · cases a.symm.trans e; exact ⟨le_rfl, .refl _, List.Subset.refl _⟩
  rcases d.run_step e with b | ⟨-, b, -⟩ | ⟨r₀, b, c⟩
  · exact ih r' ⟨s, hs, a⟩ b
  · have := h.run_lt ⟨s, hs, a⟩; omega
  · obtain ⟨i, g, o⟩ := ih r₀ ⟨s, hs, a⟩ b.run
    exact ⟨i.trans c.grows.1, g.trans c.grows.2.1 i c.grows.1, List.Subset.trans o c.grows.2.2⟩
theorem Trace.grows (h : Trace D C k tr) (a : Was tr p n r) (b : Was tr p n r') (hs : r.step ≤ r'.step) : r.Grows r' := by
  obtain ⟨s, hs, a⟩ := a; obtain ⟨s', hs', b⟩ := b
  rcases either_first hs hs' with ⟨u, e, m⟩ | ⟨u, e, m⟩
  · exact ((h.suffix e (by simp)).rises ⟨s, m, a⟩ b).2.1
  · obtain ⟨i, g, -⟩ := (h.suffix e (by simp)).rises ⟨s', m, b⟩ a
    exact g.symm (by omega)
/-- What two forms of one run share from the start. -/
theorem Trace.same_run (h : Trace D C k tr) (a : Was tr p n r) (b : Was tr p n r') : r'.invite = r.invite ∧ r'.me = r.me ∧ r'.out = r.out ∧ r'.point = r.point := by
  rcases le_total r.step r'.step with e | e
  · have g := h.grows a b e; exact ⟨g.invite, g.me, g.out, g.point⟩
  · have g := h.grows b a e; exact ⟨g.invite.symm, g.me.symm, g.out.symm, g.point.symm⟩
/-- A run that has ended stays ended. -/
theorem Trace.dropped (h : Trace D C k (st :: tr)) (hs : s ∈ st :: tr) (e : (s.place p).runs n = none) (lt : n < (s.place p).count) :
    (st.place p).runs n = none :=
  Trace.ind (P := fun st tr => s ∈ st :: tr → (st.place p).runs n = none) (fun _ => rfl) (fun _ _ _ ih m => ih (by simpa using m))
    (fun _ _ _ _ h d ih m => (List.mem_cons.1 m).elim (fun m => m ▸ e) fun m => d.run_none (ih m) (lt.trans_le ((h.before m).count p))) h hs
/-- The same, for a run that ends at a step of the course. -/
theorem StepIn.ended {s₀ s₁ pre} (h : Trace D C k (st :: tr)) (i : StepIn D C k (st :: tr) s₀ x s₁ pre) (a : (s₀.place p).runs n = some r)
    (e : (s₁.place p).runs n = none) : (st.place p).runs n = none :=
  h.dropped i.new e (i.trace.run_lt (Was.head a).cons)
/-- A run that had a step above `i` had a step from at most `i` to above `i`. -/
theorem Trace.crossed (h : Trace D C k tr) (a : Was tr p n r) {i} (hi : i < r.step) : ∃ s₀ x s₁ pre r₀ r₁, StepIn D C k tr s₀ x s₁ pre ∧
    s₀.Live D p n r₀ ∧ r₀.Next D s₀ p n x r₁ ∧ (s₁.place p).runs n = some r₁ ∧ r₀.step ≤ i ∧ i < r₁.step := by
  refine h.run_ind (P := fun r => i < r.step → _) (fun _ _ _ _ r _ b _ _ e => ?_) (fun s₀ x s₁ pre r r' j a b c ih e => ?_) a hi
  · rw [b.run] at e; cases e
  · by_cases f : i < r.step
    · exact ih f
    · exact ⟨s₀, x, s₁, pre, r, r', j, a, b, c, by omega, e⟩
/-- The place of a run sits at the line of its role. -/
theorem Trace.seat_of_run (h : Trace D C k (st :: tr)) (a : Was (st :: tr) p n r) : (st.place p).seat = some (r.invite.side r.me.new, r.me.index) :=
  h.run_ind (P := fun r => (st.place p).seat = some (r.invite.side r.me.new, r.me.index))
    (fun _ _ _ _ _ i b _ _ => (h.before i.old).seat _ _ b.sits.seat) (fun _ _ _ _ _ _ _ _ b _ ih => by rw [b.grows.2.1.invite, b.grows.2.1.me]; exact ih) a

end KeyMoves
