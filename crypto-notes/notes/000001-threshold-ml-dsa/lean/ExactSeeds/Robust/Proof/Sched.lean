import ExactSeeds.Robust.Proof.SchedLevels
import ExactSeeds.Robust.Proof.SchedForced
import ExactSeeds.Robust.Proof.SchedElems
/-! Facts on the views that a path from a first view reaches. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
open SeedEngine (Meets)
open scoped ENNReal
set_option linter.unusedVariables false
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {x x' : X.G.Test} {r : Request X.Γ}

theorem after_task (h : X.After u v) : v.task = u.task :=
  Sched.after_task h
theorem after_key (h : X.After u v) : v.key = u.key ∧ v.O = u.O ∧ v.full = u.full ∧ v.mode = u.mode ∧ v.au = u.au ∧ v.count = u.count :=
  let ⟨a, b, c, d, e, f, _⟩ := Sched.task_eq (Sched.after_task h); ⟨a, b, c, d, e, f⟩
theorem au_iff : u.au = true ↔ ∃ l, u.key = .inr l :=
  Sched.au_iff
theorem after_names (h : X.After u v) (a : ℕ) : (v.seen a).name = (u.seen a).name ∧ (v.seen a).kept = (u.seen a).kept ∧
    (v.seen a).fresh = (u.seen a).fresh ∧ (v.seen a).tag = (u.seen a).tag ∧ (v.seen a).lay = (u.seen a).lay ∧
    (v.seen a).slot = (u.seen a).slot :=
  Sched.after_names h a
theorem after_view (h : X.After u v) : u.view <+: v.view :=
  Sched.after_view h
theorem next_view : (X.next u e y).view = u.view ++ u.replies X.t e (X.ch u e) :=
  Sched.next_view
theorem next_g : (X.next u e y).g = y.1 ∧ (X.next u e y).prev = u.g :=
  ⟨rfl, rfl⟩
theorem follows_round (h : X.Follows u v) : v.round = u.round + 1 :=
  by obtain ⟨e, y, -, rfl⟩ := h; rfl
theorem Grown.first (h : X.Grown u) (r : u.round = 0) : X.First u := by
  obtain ⟨u₀, f, p⟩ := h
  cases p with
  | refl => exact f
  | tail _ s => rw [follows_round s] at r; omega
theorem Opening.step (h : X.Opening u) : u.view = [] ∧ u.step X.t = .top :=
  let ⟨_, q, _⟩ := Sched.open_run h; ⟨Sched.open_view h, Sched.step_nil q (Sched.open_view h)⟩
theorem Grown.chal (h : X.Grown u) (q : u.key = .inl r) (a : ℕ) : ((u.seen a).ct, (u.seen a).c) = chalOf X.H X.pk r u.view.head? a :=
  Sched.chal h q a
theorem Grown.step (h : X.Grown u) (q : u.key = .inl r) : u.step X.t = stepAt (hintOf X.H X.pk) r u.view := by
  rw [Sched.step_run q]
  unfold Sight.hints stepAt hintOf
  simp only [← h.chal q]
theorem Grown.name (h : X.Grown u) (q : u.key = .inl r) (l : a < r.attempts.length) : r.attempts[a]? = some (u.seen a).name :=
  Sched.name_run h q l
theorem Grown.slot (h : X.Grown u) (q : u.key = .inl r) (a : ℕ) : (u.seen a).slot = r.slot a :=
  Sched.slot_run h q a
theorem Grown.listed (h : X.Grown u) {l} (q : u.key = .inr l) (w : Refusal X.Γ) (p : l[a]? = some w) : (u.seen a).name = w.name :=
  Sched.listed h q p
/-- The attempts of a view have distinct names. -/
theorem Grown.name_inj (h : X.Grown u) (l : a < u.count) (l' : a' < u.count) (e : (u.seen a).name = (u.seen a').name) : a = a' :=
  Sched.name_inj h l l' e
theorem Grown.skips (h : X.Grown u) : u.skips X.t = [] :=
  Sched.skips_eq.trans (Sched.skips h)
theorem Grown.holds_lt (h : X.Grown u) (p : u.Holds X.t a z) : a < u.count ∧ a < X.G.most ∧ (u.au = false → u.Active a) ∧
    (u.au = true → a = 0 ∧ X.Masked z ∧ ∀ c x, z ≠ .plain c x) :=
  Sched.holds_lt h p
theorem folding_eq (p : u.Holds X.t a z) (w : ∀ c x, z ≠ .plain c x) : u.folding X.t = u.test .first a :=
  Sched.folding_eq p w
/-- The test of a commit has rows, and is a check on one position of a run or the audit. -/
theorem Grown.check (h : X.Grown u) (p : u.check X.t = some x) : (∃ c, x.Uses c) ∧ ∃ k a, a < u.count ∧ x = u.test k a ∧
    (u.au = true → a = 0 ∧ k = .first) ∧ (u.au = false → u.Active a) :=
  Sched.check_lt h p
/-- The attempts under a test of a view are positions of the view. -/
theorem test_seen (h : X.Grown u) (l : a < u.count) {i w} (p : (u.test k a).covers i c w) :
    ∃ b < u.count, (u.test k a).seen i = u.seen b ∧ (u.au = false → b = a ∧ i = 0) ∧ (u.au = true → b = i.val) :=
  Sched.test_seen l p
/-- A place stands in one round of a path, and so does each position of blinds. -/
theorem once (h : X.Grown u) (p : TransGen X.Follows u v) (q : u.Holds X.t a z) : ¬ v.Holds X.t a z :=
  Sched.once h p q
theorem check_once (h : X.Grown u) (p : X.After u v) (q : u.check X.t = some x) (q' : v.check X.t = some x')
    (e : (x.seen 0).name = (x'.seen 0).name ∧ x.use = x'.use) : u = v :=
  Sched.check_once h p q q' e
theorem use_audit (q : u.check X.t = some x) : x.use = 3 ↔ u.au = true :=
  Sched.use_three q
theorem got_held (h : X.Grown u) (t : X.Takes u e y) (p : X.After (X.next u e y) v) (q : u.Holds X.t a z) :
    (v.seen a).got z = e.on a z :=
  Sched.got_held h t p q
theorem got_same (p : X.After u₀ v) (n : ∀ u, X.After u₀ u → TransGen X.Follows u v → ¬ u.Holds X.t a z) :
    (v.seen a).got z = (u₀.seen a).got z :=
  Sched.got_stays p n
theorem Opening.got (h : X.Opening u) (a : ℕ) : (u.seen a).got = 0 :=
  Sched.open_got h
/-- The first view of an audit has no reply yet at its own levels and places of Open. -/
theorem First.got (h : X.First u) (q : u.au = true) (a : ℕ) : (∀ c n m, (u.seen a).got (.level true c n m) = 0) ∧
    ∀ c s, (u.seen a).got (.opened true c s) = 0 :=
  Sched.first_got h q a
/-- The rows under a check of a run have been sent, but for places of Band that are not in doubt. -/
theorem covered (h : X.Opening u₀) (p : X.After u₀ v) (q : v.check X.t = some (v.test k a)) {w} (o : (v.test k a).covers 0 c w) :
    (∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a (.plain c w)) ∨
      ∃ i, (.plain c w : X.G.Spot) = .plain .long (.band i) ∧ i ∉ (v.seen a).doubt ∧
        ∀ u, X.After u₀ u → X.After u v → ¬ u.Holds X.t a (.plain c w) :=
  Sched.covered h p q o
/-- So have the rows that a refusal leaves to its audit. -/
theorem covered_left (h : X.Opening u₀) (p : X.After u₀ u) (t : X.Takes u e y) {s : X.Shut} (q : X.Shuts u e y s) {w} (o : s.1.Left c w) :
    (∃ u', X.After u₀ u' ∧ X.After u' u ∧ u'.Holds X.t s.1.a (.plain c w)) ∨
      ∃ i, (.plain c w : X.G.Spot) = .plain .long (.band i) ∧ i ∉ s.2.2.doubt ∧
        ∀ u', X.After u₀ u' → X.After u' u → ¬ u'.Holds X.t s.1.a (.plain c w) :=
  Sched.covered_left h p t q o
theorem folded_held (h : X.First u₀) (p : X.After u₀ v) (q : v.check X.t = some (v.test k a)) (f : (v.test k a).Folds c)
    (o : v.au = true → a = 0) :
    (∀ (n : Fin X.G.deep) (m : Fin 14), (n.val < ((v.test k a).blocks c).length ∧ m.val + 2 < 2 * ((v.test k a).blocks c).getD n 0) ↔
      ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a (.level v.au c n m)) ∧
    ∀ n, (v.test k a).Busy c n ↔ ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a (.opened v.au c n) :=
  Sched.folded_held h p q f o
/-- A place that stands before a view stands on each path to it. -/
theorem on_path {R : X.G.Sight → X.G.Sight → Prop} (r : ∀ u v, R u v → X.Follows u v) (h : X.First u₀) (p : ReflTransGen R u₀ v)
    (l : X.After u₀ u) (l' : TransGen X.Follows u v) (q : u.Holds X.t a z) :
    ∃ u', ReflTransGen R u₀ u' ∧ TransGen R u' v ∧ u'.Holds X.t a z :=
  Sched.on_path r h p l l' q
/-- No later round holds a level or Open on the masks of an attempt whose check 1 or audit has come to its commit. -/
theorem levels_end (h : X.Grown u) (p : X.After u v) (q : u.check X.t = some (u.test k a)) (au n m) :
    ¬ v.Holds X.t a (.level au c n m) :=
  Sched.fold_end h p q nofun
theorem opened_end (h : X.Grown u) (p : X.After u v) (q : u.check X.t = some (u.test k a)) (au n) : ¬ v.Holds X.t a (.opened au c n) :=
  Sched.fold_end h p q nofun
/-- The public reply beside a commit, and the reply to a reveal, are zero if the task goes on. -/
theorem forced (h : X.Grown u) (q : u.check X.t ≠ none ∨ u.Reveals X.t) (t : X.Takes u e y) (n : (X.next u e y).step X.t ≠ .stop) :
    e = 0 :=
  Sched.forced q t n
/-- A commit is followed by its reveal or a stop, a reveal follows its commit, and Low, Band and Release follow a reveal. -/
theorem commit_next (h : X.Grown u) (q : u.check X.t ≠ none) (p : X.Follows u v) (n : v.step X.t ≠ .stop) : v.Reveals X.t :=
  Sched.commit_next h q p n
theorem before_reveal (h : X.Grown u) (p : X.Follows u v) (q : v.step X.t = .reveal k a g) : u.check X.t = some (u.test k a) :=
  Sched.before_reveal h p q
theorem First.not_reveals (h : X.First u) : ¬ u.Reveals X.t :=
  Sched.first_not_reveals h
theorem after_check (h : X.Grown u) (p : X.Follows u v) (q : (∃ a g, v.step X.t = .low a g) ∨ (∃ a g D, v.step X.t = .band a g D) ∨
    ∃ a, v.step X.t = .release a) : u.Reveals X.t :=
  Sched.after_check h p q
theorem reveals_silent (q : u.Reveals X.t) : u.check X.t = none ∧ ∀ a z, ¬ u.Holds X.t a z :=
  Sched.reveals_silent q
theorem clear {au s} (h : X.Grown u) (q : u.Holds X.t a (.opened au c s)) :
    ∀ n < ((u.test .first a).blocks c).length, ¬ Meets (X.G.node c) ((u.seen a).z c n) :=
  Sched.clear h q
/-- Each place of Table 2 that a round holds stands in exactly one element, and a bundle has between one and `T - 2f` slots. -/
theorem place_elem {a : Fin X.G.most} {w} (q : u.Holds X.t a (.plain c w)) : ∃! e : X.G.Elem c, (a, w) ∈ u.places X.t e :=
  Sched.place_elem q
theorem zone_card (f : Fit u) {e : X.G.Elem c} (q : u.Sends X.t e) : 0 < #(u.zone X.t e) ∧ 2 * X.Γ.f + #(u.zone X.t e) ≤ #u.O :=
  Sched.zone_card f q
/-- A place that is not bare completes with `2f + 1 - |C ∩ O|` or more honest senders, and all honest senders complete each place. -/
theorem need_bounds (f : Fit u) (h : X.Grown u) (q : u.Holds X.t a z) : 0 < need u a z ∧ need u a z ≤ #(u.O \ X.C) ∧
    ((∀ w, z ≠ .plain .long w) → 2 * X.Γ.f + 1 ≤ need u a z + #(X.C ∩ u.O)) :=
  Sched.need_bounds f q
/-- The replies that the schedule reads are those that the party holds. -/
theorem Grown.tops (h : X.Grown u) (q : u.au = false) {w} (p : u.view[0]? = some (.tops w)) (a : ℕ) : w a = (u.seen a).tops :=
  Sched.tops h q p a
theorem Grown.shifts (h : X.Grown u) (q : u.au = false) (side : Bool) {s} (p : u.view[if side then 3 else 1]? = some (.shifts s)) (a : ℕ) :
    s a = bySlot side fun x => (u.seen a).got (.plain .short (.shift x)) :=
  Sched.shifts h q side p a
theorem Grown.marks (h : X.Grown u) (q : u.au = false) (side : Bool) {φ} (p : u.view[if side then 4 else 2]? = some (.marks φ)) (a : ℕ) :
    φ a = bySlot side fun x => (u.seen a).got (.plain .two (.mark x)) :=
  Sched.marks h q side p a
theorem Grown.second (h : X.Grown u) (p : u.step X.t = .commit .second a g) :
    u.view.getLast? = some (.low fun i => (u.seen a).got (.plain .long (.low i))) :=
  Sched.second h p
theorem Grown.third (h : X.Grown u) (p : u.step X.t = .commit .third a g) :
    u.view.getLast? = some (.band fun i => (u.seen a).got (.plain .long (.band i))) :=
  Sched.third h p
theorem Grown.gate (h : X.Grown u) (q : u.key = .inl r) (p : u.step X.t = .low a g ∨ (∃ D, u.step X.t = .band a g D) ∨
    u.step X.t = .commit .second a g ∨ u.step X.t = .commit .third a g) : r.gates[g]? = some (u.seen a).gate :=
  Sched.gate h q p
theorem Grown.doubt (h : X.Grown u) {D} (p : u.step X.t = .band a g D) : (u.seen a).doubt = D :=
  Sched.doubt_of h List.prefix_rfl p
end ExactSeeds.Robust.Proof.Setup
