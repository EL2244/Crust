import ExactSeeds.SlotRuns.Proof.SchedCover
import ExactSeeds.SlotRuns.Proof.SchedForced
import ExactSeeds.SlotRuns.Proof.SchedTruth
/-! Facts on the views that a path from a first view reaches. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has)
open SeedEngine (Meets)
open scoped ENNReal
set_option linter.unusedVariables false
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}

/-- The sets of a request fit the profile. -/
def Fit (r : RunReq X.Γ.N) : Prop := #r.O = X.Γ.T ∧ r.S ⊆ r.O ∧ #r.S = X.Γ.approvers
theorem after_req (h : X.After u v) : v.req = u.req :=
  Sched.after_req h
theorem after_plan (h : X.After u v) : v.plan = u.plan := by
  induction h with
  | refl => rfl
  | tail _ s ih => obtain ⟨e, y, -, rfl⟩ := s; exact ih
theorem after_lay (h : X.After u v) (a : ℕ) : (v.seen a).lay = (u.seen a).lay := by
  induction h with
  | refl => rfl
  | tail _ s ih => obtain ⟨e, y, -, rfl⟩ := s; exact ih
theorem after_names (h : X.After u v) (a : ℕ) : (v.seen a).name = (u.seen a).name ∧ (v.seen a).kept = (u.seen a).kept ∧
    (v.seen a).fresh = (u.seen a).fresh ∧ (v.seen a).tag = (u.seen a).tag :=
  Sched.after_names h a
theorem after_view (h : X.After u v) : u.view <+: v.view :=
  Sched.after_view h
theorem next_view : (X.next u e y).view = u.view ++ u.replies X.t e (X.ch u e) :=
  Sched.next_view
theorem follows_round (h : X.Follows u v) : v.round = u.round + 1 := by obtain ⟨e, y, -, rfl⟩ := h; rfl
theorem Grown.first (h : X.Grown u) (r : u.round = 0) : X.First u := by
  obtain ⟨u₀, f, p⟩ := h
  cases p with
  | refl => exact f
  | tail _ s => rw [follows_round s] at r; omega
theorem First.step (h : X.First u) : u.view = [] ∧ u.step X.t = .top :=
  ⟨Sched.first_view h, Sched.step_nil (Sched.first_view h)⟩
theorem Grown.chal (h : X.Grown u) (a : ℕ) : ((u.seen a).ct, (u.seen a).c) = chalOf X.Γ X.H X.pk u.req u.view.head? a :=
  Sched.chal h a
theorem Grown.step (h : X.Grown u) : u.step X.t = stepAt X.Γ (hintOf X.Γ X.H X.pk) u.req u.view := by
  unfold Sight.step stepAt hintOf
  simp only [← h.chal]
theorem Grown.name (h : X.Grown u) (l : a < u.req.attempts.length) : u.req.attempts[a]? = some (u.seen a).name := by
  obtain ⟨u₀, ⟨-, -, m, e⟩, p⟩ := h
  rw [(after_names p a).1, e]
  rw [after_req p] at l ⊢
  simp [Mem.first, l]
theorem Grown.skips (h : X.Grown u) : u.skips X.t = [] :=
  Sched.skips h
theorem Grown.holds_lt (h : X.Grown u) (p : u.Holds X.t a z) : u.Active a :=
  Sched.holds_lt p
theorem Grown.check_lt (h : X.Grown u) (p : u.check X.t = some (k, a)) : u.Active a ∧ ∃ c, u.Tests X.t c :=
  Sched.check_lt p
/-- A place stands in one round of a path, and so does each position of blinds. -/
theorem once (h : X.Grown u) (p : TransGen X.Follows u v) (q : u.Holds X.t a z) : ¬ v.Holds X.t a z :=
  Sched.once h p q
theorem check_once (h : X.Grown u) (p : X.After u v) (q : u.check X.t = some (k, a)) (q' : v.check X.t = some (k', a))
    (e : position k = position k') : u = v :=
  Sched.check_once h p q q' e
theorem got_held (h : X.Grown u) (t : X.Takes u e y) (p : X.After (X.next u e y) v) (q : u.Holds X.t a z) :
    (v.seen a).got z = e.on a z :=
  Sched.got_held h t p q
theorem got_zero (h : X.First u₀) (p : X.After u₀ v) (n : ∀ u, X.After u₀ u → TransGen X.Follows u v → ¬ u.Holds X.t a z) :
    (v.seen a).got z = 0 :=
  Sched.got_zero h p n
/-- The rows under a check have been sent, but for places of Band that are not in doubt. -/
theorem covered (h : X.First u₀) (p : X.After u₀ v) (q : v.check X.t = some (k, a)) {x} (w : Covers (X.Γ.short v.req) k c x) :
    (∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a (.plain c x)) ∨
      ∃ i, (.plain c x : X.G.Spot) = .plain .long (.band i) ∧ i ∉ (v.seen a).doubt ∧
        ∀ u, X.After u₀ u → X.After u v → ¬ u.Holds X.t a (.plain c x) :=
  Sched.covered h p q w
theorem folded_held (h : X.First u₀) (p : X.After u₀ v) (q : v.check X.t = some (k, a)) (f : Folds X.Γ k c) :
    (∀ (n : Fin X.G.deep) (m : Fin 14), (n.val < (X.G.blocks v.one c).length ∧ m.val + 2 < 2 * (X.G.blocks v.one c).getD n 0) ↔
      ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a (.level c n m)) ∧
    ∀ n, (v.seen a).lay.1.Busy X.Γ.σ c n ↔ ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a (.opened c n) :=
  Sched.folded_held h p q f
/-- A place that stands before a view stands on each path to it. -/
theorem on_path {R : X.G.Sight → X.G.Sight → Prop} (r : ∀ u v, R u v → X.Follows u v) (h : X.First u₀) (p : ReflTransGen R u₀ v)
    (l : X.After u₀ u) (l' : TransGen X.Follows u v) (q : u.Holds X.t a z) :
    ∃ u', ReflTransGen R u₀ u' ∧ TransGen R u' v ∧ u'.Holds X.t a z :=
  Sched.on_path r h p l l' q
/-- No later round holds a level or Open of an attempt whose check 1 has come. -/
theorem levels_end (h : X.Grown u) (p : X.After u v) (q : u.check X.t = some (k, a)) (n m) : ¬ v.Holds X.t a (.level c n m) :=
  Sched.levels_end h p q n m
theorem opened_end (h : X.Grown u) (p : X.After u v) (q : u.check X.t = some (k, a)) (n) : ¬ v.Holds X.t a (.opened c n) :=
  Sched.opened_end h p q n
theorem truth_stays (V : X.Vals) (h : X.Grown u) (p : X.After u v) (q : u.Holds X.t a z) :
    V.truth (v.seen a) v.one z = V.truth (u.seen a) u.one z :=
  Sched.truth_stays V h p q
/-- The public reply beside a Verdict is zero if the run goes on. -/
theorem forced (h : X.Grown u) (q : u.check X.t ≠ none) (t : X.Takes u e y) (n : (X.next u e y).step X.t ≠ .stop) : e = 0 :=
  Sched.forced q t n
/-- Low, Band and Release follow a Verdict. -/
theorem after_check (h : X.Grown u) (p : X.Follows u v) (q : (∃ a g, v.step X.t = .low a g) ∨ (∃ a g D, v.step X.t = .band a g D) ∨
    ∃ a, v.step X.t = .release a) : u.check X.t ≠ none :=
  Sched.after_check h p q
theorem clear {s} (h : X.Grown u) (q : u.Holds X.t a (.opened c s)) : ∀ n < (X.G.blocks u.one c).length, ¬ Meets (X.G.node c) ((u.seen a).z c n) :=
  Sched.clear h q
theorem senders_panel (h : X.Grown u) (f : Fit u.req) (q : u.Holds X.t a z) : X.G.Panel u.req.O (u.senders X.t a z) := by
  have V := X.fits.engine
  have := X.fits.profile.online
  unfold Sight.senders
  rw [if_pos q]
  split_ifs
  · exact ⟨Subset.rfl, by rw [f.1]; omega⟩
  split
  exacts [(V.tops _ _ _ f.2.1 f.1 f.2.2).1, (V.lows _ _ f.1).1, V.bands _ _ _ f.1, V.releases _ _ f.1,
    ⟨Subset.rfl, by rw [f.1]; omega⟩]
theorem senders_all (q : u.Holds X.t a z) (w : X.Masked z ∨ ∃ s, z = .plain .short (.shift s) ∨ z = .plain .two (.mark s)) :
    u.senders X.t a z = u.req.O := by
  unfold Sight.senders
  rw [if_pos q]
  split_ifs
  · rfl
  rcases w with w | ⟨s, rfl | rfl⟩
  · split <;> first | exact w.elim | rfl
  · rfl
  · rfl
theorem senders_packed (q : u.Holds X.t a z) (w : z.Packed) : u.senders X.t a z = u.req.O := by
  unfold Sight.senders
  rw [if_pos q, if_pos w]
/-- What a packed place asks of the profile. -/
theorem spare_of (w : z.Packed) : X.G.Spare := by
  rcases z with ⟨c, x⟩ | _ | _
  exacts [(X.fits.engine.packs c x w).1, w.elim, w.elim]
theorem spare_of_bundle {n} (b : (u.bundle X.t c n).Nonempty) : X.G.Spare :=
  let ⟨y, h⟩ := b; (X.fits.engine.packs c y.2 (mem_filter.1 (mem_filter.1 h).1).2.2).1
/-- The replies that the schedule reads are those that the party holds. -/
theorem Grown.tops (h : X.Grown u) {w} (p : u.view[0]? = some (.tops w)) (a : ℕ) : w a = (u.seen a).tops :=
  Sched.tops h p a
theorem Grown.shifts (h : X.Grown u) (side : Bool) {s} (p : u.view[if side then 3 else 1]? = some (.shifts s)) (a : ℕ) :
    s a = bySlot side fun x => (u.seen a).got (.plain .short (.shift x)) :=
  Sched.shifts h side p a
theorem Grown.marks (h : X.Grown u) (side : Bool) {φ} (p : u.view[if side then 4 else 2]? = some (.marks φ)) (a : ℕ) :
    φ a = bySlot side fun x => (u.seen a).got (.plain .two (.mark x)) :=
  Sched.marks h side p a
theorem Grown.second (h : X.Grown u) (p : u.step X.t = .verdict .second a g) :
    u.view.getLast? = some (.low fun i => (u.seen a).got (.plain .long (.low i))) :=
  Sched.second h p
theorem Grown.third (h : X.Grown u) (p : u.step X.t = .verdict .third a g) :
    u.view.getLast? = some (.band fun i => (u.seen a).got (.plain .long (.band i))) :=
  Sched.third h p
theorem Grown.gate (h : X.Grown u) (p : u.step X.t = .low a g ∨ (∃ D, u.step X.t = .band a g D) ∨ u.step X.t = .verdict .second a g ∨
    u.step X.t = .verdict .third a g) : u.req.gates[g]? = some (u.seen a).gate :=
  Sched.gate h p
theorem Grown.doubt (h : X.Grown u) {D} (p : u.step X.t = .band a g D) : (u.seen a).doubt = D :=
  Sched.doubt_of h List.prefix_rfl p
end ExactSeeds.SlotRuns.Proof.Setup
