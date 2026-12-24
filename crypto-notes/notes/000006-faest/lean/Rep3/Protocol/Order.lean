import Rep3.Protocol.Paths
import Rep3.Protocol.Strings
import Rep3.Protocol.Lengths
/-! The order of events (Step 2 of the paper). -/
namespace Faest.Rep3.Three
namespace Order
open Paths
variable {F : Full} {C : Choice} {P : Program} {B r s : Nat} {a : Sent} {i j : Party}

theorem reach_le (h : F.reach a r i) (hs : s ≤ r) : F.reach a s i := by
  induction hs with
  | refl => exact h
  | step _ ih => exact ih h.1

theorem reached_le (h : F.Reached a r) (hs : s ≤ r) : F.Reached a s := h.imp fun _ h => reach_le h hs

theorem honest (h : F.reach a r i) : i = F.c + 1 ∨ i = F.c + 2 := (party_cases F.c i).resolve_left (reach_le h (Nat.zero_le r))

/-- Steps in which everyone waits for everyone. -/
def Barrier : Op → Prop | .toss .. | .verify _ | .sync => True | _ => False

theorem both (h : F.Reached a r) (hs : s < r) (b : Barrier (F.op s)) (hj : j ≠ F.c) : F.reach a s j := by
  obtain ⟨i, h⟩ := reached_le h hs
  rcases party_cases j i with rfl | rfl | rfl
  · exact h.1
  all_goals
    refine h.2.2.1 j hj ?_
    simp only [Len.size_next, Len.size_prev]
    generalize F.op s = op at b
    cases op <;> first | exact b.elim | rfl

theorem agreed_iff : F.agreed r = true ↔
    ∀ s ps sh, s < r → F.op s = .layer ps sh → F.got (F.c + 1) s = maskedPart ps (F.got (F.c + 2) s) := by
  simp only [Full.agreed, List.all_eq_true, List.mem_range]
  refine ⟨fun h s ps sh l e => by simpa [e] using h s l, fun h s l => ?_⟩
  split
  · exact decide_eq_true (h s _ _ l ‹_›)
  · rfl

theorem line_left (h : F.dead r = false) : F.line (F.c + 2) r = F.leftLine r := by simp [Full.line, h]
theorem line_right (h : F.dead r = false) : F.line (F.c + 1) r = F.rightLine r := by simp [Full.line, h]

theorem tosses_succ (F : Full) (r) : F.tosses (r + 1) = ((F.left r).own.update ((F.left r).toPrev (F.op r))
    ((F.left r).value (F.op r) ((F.right r).toNext (F.op r)) (F.got (F.c + 2) r)) (F.op r)).tosses := rfl

theorem at_verify (g : F.Good C P B) {p} (h : F.Reached a r) (e : F.op r = .verify p) :
    F.agreed r = true ∧ p.stops (F.tosses r 0) = false := by
  obtain ⟨b, ck, rfl⟩ := g.shape.verify e
  have first : F.op (b + 1) = _ := ck.firstToss
  have live : F.dead (b + 1) = false := by simp [Full.dead, first]
  have past {j} (hj : j ≠ F.c) : F.reach a (b + 2) j :=
    reach_le (both h (Nat.lt_succ_self _) (by rw [Full.op, ck.lastToss]; trivial) hj) (by omega)
  constructor
  · obtain ⟨-, -, -, m, -, ok⟩ := past (ne10 _)
    simp [line_right live, Full.rightLine, first, Op.shows] at ok
    refine agreed_iff.2 fun s ps sh l (e : opAt _ _ = _) => agreed_iff.1 ok.1.1 s ps sh (Nat.lt_of_not_le fun le => ?_) e
    simpa [e] using ck.cases (r := s) (by omega) (by omega)
  · suffices ∀ r, b + 2 ≤ r → r ≤ b + 2 * p.folds.length + 5 → p.stops (F.tosses r 0) = false from this _ (by omega) (Nat.le_refl _)
    intro r l
    induction l with
    | refl =>
      obtain ⟨-, -, -, m, -, ok⟩ := past (ne20 _)
      simp only [line_left live, Full.leftLine, first, Me.accepts, Me.passes, Bool.and_eq_true, Bool.not_eq_true'] at ok
      rw [tosses_succ, first]; exact fun _ => ok.2
    | @step r l ih =>
      intro u
      have l : b + 2 ≤ r := l
      have ih := ih (by omega)
      rw [tosses_succ, Full.op]
      rcases ck.cases (r := r) (by omega) (by omega) with ⟨x, e⟩ | ⟨s, y, x, e⟩ | ⟨s, y, x, e⟩ | ⟨x, e⟩ | ⟨x, e⟩ <;> rw [e]
      · omega
      · cases s with
        | zero => simp [tossAt] at x; omega
        | succ s => exact ih
      all_goals exact ih

theorem alive (g : F.Good C P B) (h : F.Reached a r) : F.dead r = false := by
  unfold Full.dead
  split
  · have := at_verify g h ‹_›; rw [this.1]; exact this.2
  · rfl

/-- A step V5 lies between a product and an opening. -/
theorem checked (g : F.Good C P B) {all x ps sh q} (e : F.op r = .opening all x) (l : s < r) (hs : F.op s = .layer ps sh) (m : q ∈ ps) :
    ∃ t p, s < t ∧ t < r ∧ F.op t = .verify p := Classical.byContradiction fun no => by
  have : q ∈ pending (F.path.take r) := mem_pending.2 ⟨s, l, by rw [← Full.op, hs]; exact m, fun t p x y z => no ⟨t, p, x, y, z⟩⟩
  rw [(g.shape.opening e).1] at this; cases this

/-- Both parties have all inputs before either reaches an opening. -/
theorem inputs_done (g : F.Good C P B) {all x} (h : F.Reached a r) (e : F.op r = .opening all x) (hj : j ≠ F.c) : F.reach a 1 j := by
  obtain ⟨s, l, k⟩ := (g.shape.opening e).2
  have b : Barrier (opAt F.path s) := by rcases k with k | ⟨p, k⟩ <;> rw [k] <;> trivial
  exact reach_le (both h l b hj) (Nat.pos_of_ne_zero fun z => by rw [z, g.shape.first] at b; exact b)

theorem supplied (g : F.Good C P B) (h : F.reach a 1 (F.c + 2)) : Supplied P F.c a := by
  obtain ⟨-, -, -, m, ⟨e, -⟩, -⟩ := h
  refine Classical.or_iff_not_imp_left.2 fun n z => ?_
  simp [incoming, g.shape.first, Len.size_prev, Op.sizeToPrev, n, z] at e

end Order
open Order

theorem orderStep : OrderStep := by
  intro F C P B a g
  refine ⟨fun _ => alive g, fun r all x h e => ⟨agreed_iff.2 fun s ps sh l hs => ?_, fun no s ps sh l hs q m => ?_,
    supplied g (inputs_done g h e (ne20 _))⟩, fun h => ?_⟩
  · cases ps with
    | nil => exact List.eq_nil_of_length_eq_zero (by rw [g.length_gotRight, hs]; rfl)
    | cons q ps =>
      obtain ⟨t, p, x, y, v⟩ := checked g e l hs List.mem_cons_self
      exact agreed_iff.1 (at_verify g (reached_le h (Nat.le_of_lt y)) v).1 s _ sh x hs
  · obtain ⟨t, p, x, y, v⟩ := checked g e l hs m
    exact Classical.not_not.1 (fun n => no ⟨t, p, v, reached_le h y, n⟩) s ps sh x hs q m
  · obtain ⟨all, x, e⟩ := g.shape.last
    exact supplied g (inputs_done g (reached_le h (Nat.sub_le ..)) e (ne20 _))

end Faest.Rep3.Three
