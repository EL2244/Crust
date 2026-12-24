import Pingo.Game.Wire.Steps
import Pingo.Game.Inner.Ledger.Lookup

/-! # Pingo: what the calls of a toss leave unchanged

The calls list, point and toss, with guesses and reads, change three lookups of the ledger and no other. -/
noncomputable section
namespace Pingo.Game.Toss
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- The calls of a toss, guesses and reads. -/
def mild : Inner Γ → Prop | .list .. | .point .. | .toss .. => True | x => tries x
/-- The ledger `l'` is `l` with such calls in front. -/
structure Same (l l' : Ledger Γ) : Prop where
  suffix : l <:+ l'
  layout : l'.layout = l.layout
  place : l'.place = l.place
  scene : l'.scene = l.scene
  twist : l'.twist = l.twist
  scored : l'.scored = l.scored
  proved : l'.proved = l.proved
  weighed : l'.weighed = l.weighed
  folded : l'.folded = l.folded
  got : ∀ x, ¬ mild x → l'.got x = l.got x
  mem : ∀ e ∈ l', e ∈ l ∨ mild e.1
namespace Same
variable {l l' l'' : Ledger Γ}
theorem refl (l : Ledger Γ) : Same l l := ⟨List.suffix_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => .inl⟩
theorem trans (a : Same l l') (b : Same l' l'') : Same l l'' :=
  ⟨a.1.trans b.1, b.2.trans a.2, b.3.trans a.3, b.4.trans a.4, b.5.trans a.5, b.6.trans a.6, b.7.trans a.7, b.8.trans a.8,
    b.9.trans a.9, fun x h => (b.got x h).trans (a.got x h), fun e h => (b.mem e h).elim (a.mem e) .inr⟩
theorem cons {x : Inner Γ} (a : x.Ans) (h : mild x) (l : Ledger Γ) : Same l (⟨x, a⟩ :: l) := by
  refine ⟨List.suffix_cons _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun y hy => Ledger.got_skip fun e => hy (e ▸ h),
    fun e he => (List.mem_cons.1 he).elim (fun e => .inr (e ▸ h)) .inl⟩ <;> cases x <;> first | rfl | exact h.elim
theorem append (m : Ledger Γ) (h : ∀ e ∈ m, mild e.1) (l : Ledger Γ) : Same l (m ++ l) := by
  induction m with
  | nil => exact refl l
  | cons e m ih => exact (ih fun e he => h e (List.mem_cons_of_mem _ he)).trans (cons e.2 (h e List.mem_cons_self) _)
theorem has (a : Same l l') {x : Inner Γ} (h : ¬ mild x) : l'.Has x ↔ l.Has x := by
  rw [← Ledger.got_isSome, a.got x h, Ledger.got_isSome]
theorem leaf (a : Same l l') {pid b k j} : l'.Has (.leaf pid b k j) ↔ l.Has (.leaf pid b k j) := a.has id
theorem commit (a : Same l l') {pid b j} : l'.Has (.commit pid b j) ↔ l.Has (.commit pid b j) := a.has id
theorem bind (a : Same l l') {ct j} : l'.Has (.bind ct j) ↔ l.Has (.bind ct j) := a.has id
theorem gate (a : Same l l') {ct j i} : l'.Has (.gate ct j i) ↔ l.Has (.gate ct j i) := a.has id
theorem reply (a : Same l l') {ct j x} : l'.Has (.reply ct j x) ↔ l.Has (.reply ct j x) := a.has id
theorem opens (a : Same l l') {ct j x} : l'.Has (.opens ct j x) ↔ l.Has (.opens ct j x) := a.has id
theorem prove (a : Same l l') {ct k j} : l'.Has (.prove ct k j) ↔ l.Has (.prove ct k j) := a.has id
theorem part (a : Same l l') {vw j p} : l'.Has (.part vw j p) ↔ l.Has (.part vw j p) := a.has id
theorem respond (a : Same l l') {vw j} : l'.Has (.respond vw j) ↔ l.Has (.respond vw j) := a.has id
theorem coins (a : Same l l') {pid} : l'.got (.coins pid) = l.got (.coins pid) := a.got _ id
theorem kappa (a : Same l l') {pid n j} : l'.got (.kappa pid n j) = l.got (.kappa pid n j) := a.got _ id
theorem opened (a : Same l l') {pid b j} : l'.Opened pid b j ↔ l.Opened pid b j := by
  simp only [Ledger.Opened, a.place, a.opens]
theorem own (a : Same l l') {pid b ct k j x} : l'.Own pid b ct k j x ↔ l.Own pid b ct k j x := by
  simp only [Ledger.Own, a.twist, a.scored, a.kappa, a.proved, a.weighed, a.folded]
end Same

/-- The state has changed by such calls, by calls of oracles, and in the marks of the toss and the desks. -/
structure Mild (s s' : Mir Γ) : Prop where
  table : ∀ z a, s.book.table z = some a → s'.book.table z = some a
  book : s'.book = { s.book with
    table := s'.book.table, calls := s'.book.calls, listed := s'.book.listed, live := s'.book.live, late := s'.book.late,
    desk := s'.book.desk }
  ledger : Same s.ledger s'.ledger
  foul : s'.foul = s.foul
  truth : s'.truth = { s.truth with bad := s'.truth.bad }
/-- The input is under turn. -/
def turns : Other Γ → Prop | .digest (.turn ..) => True | _ => False
namespace Mild
variable {C : Finset (Party Γ)} {s s' s'' : Mir Γ} {L L' : Rec Γ} {g : Table Γ} {key : KeyOnly.Public}
theorem refl (s : Mir Γ) : Mild s s := ⟨fun _ _ => id, rfl, .refl _, rfl, rfl⟩
theorem trans (a : Mild s s') (b : Mild s' s'') : Mild s s'' :=
  ⟨fun z v h => b.table z v (a.table z v h), by rw [b.book, a.book], a.ledger.trans b.ledger, b.foul.trans a.foul,
    by rw [b.truth, a.truth]⟩
theorem of_quiet (q : Quiet C s L s' L') : Mild s s' := by
  obtain ⟨l, e, h⟩ := q.ledger
  refine ⟨q.table, by rw [q.book], e ▸ .append l (fun e he => ?_) _, q.foul, q.truth⟩
  have := h e he
  obtain ⟨x, a⟩ := e
  cases x <;> first | exact this | trivial
theorem tapes (a : Mild s s') : s'.truth.tapes = s.truth.tapes := by rw [a.truth]
theorem att (a : Mild s s') : s'.truth.att = s.truth.att := by rw [a.truth]
theorem sd (a : Mild s s') : s'.truth.sd = s.truth.sd := by rw [a.truth]
theorem lock (a : Mild s s') : s'.truth.lock = s.truth.lock := by rw [a.truth]
theorem released (a : Mild s s') {vw p} : s'.Released C vw p ↔ s.Released C vw p := by
  simp only [Mir.Released, a.ledger.scene, a.ledger.place, a.ledger.part, a.tapes]
theorem hit (a : Mild s s') {y : Other Γ} (h : ¬ turns y) : s'.Hit C y ↔ s.Hit C y := by
  have l := a.ledger
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> first | exact (h trivial).elim | rfl | skip
  all_goals simp only [Mir.Hit, l.layout, l.place, l.proved, l.commit, l.opened, l.gate, l.scene, a.att, a.sd, a.tapes, a.released]
theorem waits (a : Mild s s') {y : Other Γ} : s'.Waits C y ↔ s.Waits C y := by
  have l := a.ledger
  rcases y with _ | _ | _ | _ | _ | _ <;> first | rfl | skip
  simp only [Mir.Waits, l.place, l.scene, a.tapes, a.released, a.lock]

/-- The tables, when each new entry of the record is visible. -/
theorem tabs (a : Mild s s') (t : Tabs g C key s L) (hL : L <:+ L') (mints : ∀ z v, L'.Has z v → v = g z)
    (hashes : ∀ y v, ⟨.fips y, v⟩ ∈ L' → v = hashOn g y) (once : L'.Once) (table : ∀ z v, s'.book.table z = some v → L'.Has z v)
    (seen : ∀ z v, L'.Has z v → L.Has z v ∨ s'.book.table z = some v) (missed : ∀ y, s'.Hit C y → s'.book.table (.other y) = none)
    (calls : ∀ y, s'.book.table (.other y) ≠ none → y ∈ s'.book.calls ∨ s'.Made y) : Tabs g C key s' L' := by
  have l := a.ledger
  have old : ∀ y v, L'.Has (.other y) v → s'.Hit C y → L.Has (.other y) v := fun y v h k =>
    (seen _ _ h).resolve_right fun e => by simp [missed y k] at e
  have up : ∀ {z v}, L.Has z v → L'.Has z v := fun h => hL.subset h
  have turn : ∀ y v, turns y → L.Has (.other y) v → ¬ s.Hit C y := by
    rintro ((_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _) v h <;> first | exact h.elim | exact t.turnOnly _ _ _ _ _
  have eb := a.book; have et := a.truth
  refine {
    mints, hashes, once, table, covered := fun z v h => ?_, missed, calls, att := ?_, leaf := ?_, leafOnly := ?_, cm := ?_, pad := ?_,
    padOnly := ?_, cover := ?_, coverOnly := ?_, gate := ?_, lock := ?_, lockOnly := ?_, turnOnly := fun lst x d c tr h k => ?_ }
  · rcases seen z v h with h | h
    · rcases t.covered z v h with h | ⟨y, rfl, k | k⟩
      · exact .inl (a.table _ _ h)
      · exact .inr ⟨y, rfl, .inl ((a.hit fun e => turn y v e h k).2 k)⟩
      · exact .inr ⟨y, rfl, .inr (a.waits.2 k)⟩
    · exact .inl h
  · rw [et]; simpa only [l.leaf] using t.att
  · rw [et, eb]; simp only [l.layout]; exact fun pid b k j Y hY v hv => up (t.leaf pid b k j Y hY v hv)
  · intro pid b k i salt v d h k'
    rw [et]; simp only [l.layout]; exact t.leafOnly pid b k i salt v d (old _ _ h k') ((a.hit id).1 k')
  · rw [et, eb]; simp only [l.layout, l.commit]; exact fun pid b j Y hY hc => up (t.cm pid b j Y hY hc)
  · rw [et, eb]; simp only [l.layout, l.twist]
    exact fun pid b k j Y hY hc => ⟨up (t.pad pid b k j Y hY hc).1, (t.pad pid b k j Y hY hc).2⟩
  · intro pid b k i sd u h k'
    simp only [l.layout, l.twist]; exact t.padOnly pid b k i sd u (old _ _ h k') ((a.hit id).1 k')
  · rw [et]; simp only [l.place]
    exact fun ct j i u h => (t.cover ct j i u h).imp fun y hy => ⟨hy.1, up hy.2⟩
  · intro ct j i x u h k'
    rw [et]; simp only [l.place]; exact t.coverOnly ct j i x u (old _ _ h k') ((a.hit id).1 k')
  · rw [et]; simpa only [l.gate] using t.gate
  · rw [et]; simp only [l.place, l.scene, l.respond]
    intro vw j u h
    obtain ⟨h₁, x, hx, y, hy, h₂⟩ := t.lock vw j u h
    exact ⟨h₁, x, hx, y, hy, fun k => up (h₂ k)⟩
  · intro vw i x u h k'
    rw [et]; simp only [l.place, l.scene]; exact t.lockOnly vw i x u (old _ _ h k') ((a.hit id).1 k')
  · have h' := old _ _ h k
    rcases t.covered _ _ h' with e | ⟨y, e, k' | k'⟩
    · simpa [missed _ k] using a.table _ _ e
    · cases e; exact t.turnOnly _ _ _ _ _ h' k'
    · cases e; exact k'
end Mild
end Pingo.Game.Toss
