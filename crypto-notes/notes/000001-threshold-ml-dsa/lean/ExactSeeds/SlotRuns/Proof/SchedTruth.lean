import ExactSeeds.SlotRuns.Proof.SchedGot
import ExactSeeds.SlotRuns.Proof.Parts
/-! The true reply of a place stays after its round. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Sched
open Classical Finset Function Common Engine Relation Setup
open ExactSeeds.Proof hiding Holds Facts Shape.length
open SeedEngine (Meets)
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g g' : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {w : List Reply}

namespace Truth
/-! ## What the forms read -/

section Forms
variable {s s' : X.G.Seen} {U : X.G.Hand}
/-- The names, the layout and the challenge agree. -/
structure Near (s s' : X.G.Seen) : Prop where
  (name : s'.name = s.name) (kept : s'.kept = s.kept) (fresh : s'.fresh = s.fresh) (lay : s'.lay = s.lay) (c : s'.c = s.c)
theorem Near.owner (n : Near s s') : s'.owner = s.owner := by
  funext P; cases P
  exacts [n.name, n.kept, n.fresh]
theorem Near.shifts (n : Near s s') : s'.shifts U = s.shifts U := by
  funext P; cases P <;> simp only [Seen.shifts, n.c]
theorem Near.inner (n : Near s s') : s'.inner U = s.inner U := by
  funext x h; simp only [Seen.inner, n.owner, n.shifts]
theorem Near.nonce (n : Near s s') : s'.nonce U = s.nonce U := by
  funext i; simp only [Seen.nonce, Seen.nonceWire, n.kept, n.fresh]
theorem Near.markPair (n : Near s s') {x} (g : s'.got (.plain .short (.shift x)) = s.got (.plain .short (.shift x))) :
    s'.markPair U x = s.markPair U x := by
  funext i; simp only [Seen.markPair, n.owner, g]
theorem fetched_eq {x h} (g : s'.got (.plain .short (.fetch x h)) = s.got (.plain .short (.fetch x h))) :
    s'.fetched U x h = s.fetched U x h := by simp only [Seen.fetched, g]
theorem Near.home (n : Near s s') (l : c ≠ .long) (x) : s'.home c x = s.home c x := by
  match c, x, l with
  | .two, .top .., _ | .two, .mark _, _ | .short, .fetch .., _ | .short, .shift _, _ => simp only [Seen.home, n.lay]
  | .long, _, l => exact (l rfl).elim
theorem Near.slot (n : Near s s') (l : c ≠ .long) (x w) : s'.slot c x c w = s.slot c x c w := by
  have : s'.apart c w = s.apart c w := by
    match c, w, l with
    | .two, w, _ | .short, w, _ => cases w <;> simp only [Seen.apart, n.lay]
    | .long, _, l => exact (l rfl).elim
  rw [Seen.slot, this, n.home l, Seen.slot]
variable {U : X.G.Hands}
theorem Near.batch (n : Near s s') (l : c ≠ .long) (g : ∀ x, s'.got (.plain c x) = s.got (.plain c x))
    (g' : ∀ x, s'.got (.plain .short x) = s.got (.plain .short x)) (t : s'.wt c = s.wt c) (one : Bool) :
    s'.batch X.A U one c = s.batch X.A U one c := by
  have f (i) : s'.factors U i c = s.factors U i c := by
    funext x
    match c, x, t with
    | .two, (x, i), t => simp only [Seen.factors, t, n.markPair (g' _)]
    | .short, .inl ⟨_, _⟩, t => simp only [Seen.factors, t, n.owner, n.shifts, n.lay]
    | .short, .inr ⟨x, h⟩, t => simp only [Seen.factors, t, n.owner, fetched_eq (g' _)]
  have r (x i) : s'.rest X.A U c x i = s.rest X.A U c x i := by
    have : s'.line X.A (s'.only U c x i) c x = s.line X.A (s.only U c x i) c x ∧ s'.known c x = s.known c x := by
      match c, x, l with
      | .two, .top .., l => exact ⟨by simp only [Seen.line, Seen.only, n.name, n.slot l], rfl⟩
      | .two, .mark x, l => exact ⟨by simp only [Seen.line, Seen.only, n.owner, g', n.slot l], rfl⟩
      | .short, .fetch .., _ => exact ⟨rfl, rfl⟩
      | .short, .shift x, l => exact ⟨by simp only [Seen.line, Seen.only, n.owner, n.slot l], rfl⟩
      | .long, _, l => exact (l rfl).elim
    simp only [Seen.rest, Seen.less, this.1, this.2, g, n.home l]
  simp only [Seen.batch, f, r, t, n.lay]
theorem folded_eq {one : Bool} (b : s'.batch X.A U one c = s.batch X.A U one c) {n : ℕ}
    (g : ∀ (i : Fin X.G.deep) m, i.val < n → s'.got (.level c i m) = s.got (.level c i m)) (t : ∀ i < n, s'.z c i = s.z c i) :
    s'.folded X.A U one c n = s.folded X.A U one c n := by
  induction n with
  | zero => exact b
  | succ n ih =>
    have : s'.levelWire U c n = s.levelWire U c n := by
      funext m
      unfold Seen.levelWire
      split
      · rw [g _ _ (Nat.lt_succ_self n)]
      · rfl
    simp only [Seen.folded, ih (fun i m h => g i m (by omega)) (fun i h => t i (by omega)), this, t n (Nat.lt_succ_self n)]
end Forms

/-! ## What stays along a path -/

theorem shift_len {side : Bool} (h : u.step X.t = .shift side) : u.view.length = if side then 3 else 1 := by
  cases side
  · obtain ⟨_, e⟩ := step_shift_false.1 h; rw [e]; rfl
  · obtain ⟨_, _, _, e, -⟩ := step_shift_true.1 h; rw [e]; rfl
theorem mark_len {side : Bool} (h : u.step X.t = .mark side) : u.view.length = if side then 4 else 2 := by
  cases side
  · obtain ⟨_, _, e⟩ := step_mark_false.1 h; rw [e]; rfl
  · obtain ⟨_, _, _, _, e, -⟩ := step_mark_true.1 h; rw [e]; rfl
theorem side_eq {b b' : Bool} {P : Part} (h : OnSide b P) (h' : OnSide b' P) : b = b' := by
  unfold OnSide at h h'
  cases b <;> cases b' <;> simp_all
/-- If check 1 folds, the places modulo `p` end with the third reply. -/
theorem short_len (f : X.Γ.fast = false) {x} (q : u.Holds X.t a (.plain .short x)) : u.view.length ≤ 3 := by
  have : ∃ side, u.step X.t = .shift side := by
    cases x with
    | fetch x h =>
      have q := q.2
      split at q
      · exact ⟨_, ‹_›⟩
      all_goals simp [f] at q
    | shift x => exact let ⟨side, h, _⟩ := q.2.2; ⟨side, h⟩
  obtain ⟨side, h⟩ := this
  rw [shift_len h]; split <;> omega
/-- The places on bits end with the fourth reply. -/
theorem two_len {x} (q : u.Holds X.t a (.plain .two x)) : u.view.length ≤ 4 := by
  cases x with
  | top k i => rw [step_top.1 q.1]; simp
  | mark x => obtain ⟨-, side, h, -⟩ := q; rw [mark_len h]; split <;> omega
theorem near (h : X.Grown u) (p : X.After u v) (n : u.view ≠ []) (a : ℕ) : Near (u.seen a) (v.seen a) :=
  ⟨(after_names p a).1, (after_names p a).2.1, (after_names p a).2.2.1, after_lay p a, after_c h p n a⟩
theorem z_stays (p : X.After u v) (n : ∀ w, X.After u w → w.level X.t c ≠ some (a, g)) : (v.seen a).z c g = (u.seen a).z c g := by
  induction p with
  | refl => rfl
  | tail p s ih => obtain ⟨e, y, -, rfl⟩ := s; rw [next_z, if_neg (n _ p), ih]
theorem wt_stays (p : X.After u v) (n : ∀ w, TransGen X.Follows u w → w.level X.t c ≠ some (a, 0)) :
    (v.seen a).wt c = (u.seen a).wt c := by
  induction p with
  | refl => rfl
  | tail p s ih =>
    have := n _ (.tail' p s)
    obtain ⟨e, y, -, rfl⟩ := s
    rw [next_wt, if_neg this, ih]
/-- The claim after `n` levels stays from the round of level `n` on, or from Open on. -/
theorem folded_stays (h : X.Grown u) (p : X.After u v) (l : c ≠ .long) {i n : ℕ} (q : u.clock X.t = some (a, i))
    (e : n + (X.G.levels u.one + 1) = i + (X.G.blocks u.one c).length) (U : X.G.Hands) :
    (v.seen a).folded X.A U u.one c n = (u.seen a).folded X.A U u.one c n := by
  have f := clock_slow h q
  have len : 4 ≤ u.view.length ∧ (c = .two → 5 ≤ u.view.length) := by
    rcases clock_iff.1 q with ⟨s, -, -, -, rfl⟩ | ⟨g, s, -⟩
    · refine ⟨by rw [mark_len s]; rfl, ?_⟩
      rintro rfl
      have := (X.fits.engine.folds f u.one .two l).2.2.2.1
      simp at this
      omega
    · have := (spot_shape (g := g) (a := a) (by rw [s]; rfl)).length
      omega
  have later {w t} (r : TransGen X.Follows u w) (k : w.level X.t c = some (a, t)) : n < t := by
    obtain ⟨-, j, k, -, e'⟩ := level_iff.1 k
    have := clock_rises h r q k
    rw [after_one r.to_reflTransGen] at e'
    omega
  have later' {w t} (r : X.After u w) (k : w.level X.t c = some (a, t)) : n ≤ t := by
    rcases reflTransGen_iff_eq_or_transGen.1 r with rfl | r
    · obtain ⟨-, j, k, -, e'⟩ := level_iff.1 k
      obtain rfl : i = j := by simpa [q] using k
      omega
    · exact (later r k).le
  have g' (x) : (v.seen a).got (.plain .short x) = (u.seen a).got (.plain .short x) := got_stays p fun w r _ k => by
    have := short_len f k
    have := (after_view r).length_le
    omega
  refine folded_eq ((near h p (by rintro e; simp [e] at len) a).batch l (fun x => ?_) g'
    (wt_stays p fun w r k => by simpa using later r k) _) (fun j m o => got_stays p fun w r _ k => ?_)
    fun j o => z_stays p fun w r k => ?_
  · match c, x, l, len with
    | .two, x, _, len =>
      refine got_stays p fun w r _ k => ?_
      have := two_len k
      have := (after_view r).length_le
      have := len.2 rfl
      omega
    | .short, x, _, _ => exact g' x
    | .long, _, l, _ => exact (l rfl).elim
  · have := later' r k.1
    omega
  · have := later' r k
    omega
theorem gate_stays (h : X.Grown u) (p : X.After u v) (q : w <+: u.view) (s : stepOn u w = .low a g) :
    (v.seen a).gate = (u.seen a).gate := by
  have := gate_of (grown_after h p) (q.trans (after_view p)) ((stepOn_after h p q).trans s)
  rw [after_req p, gate_of h q s] at this
  exact (Option.some.inj this).symm
/-- The form of a place on one hand stays. It does not read the slots. -/
theorem form_stays (h : X.Grown u) (p : X.After u v) {x} (q : u.Holds X.t a (.plain c x)) (U : X.G.Hand) :
    formOn X.A (v.seen a) U X.Γ.fast c x = formOn X.A (u.seen a) U X.Γ.fast c x := by
  have N (n : u.step X.t ≠ .top) : Near (u.seen a) (v.seen a) := near h p (fun e => n (step_nil e)) a
  match c, x, q with
  | .two, .top k i, q => simp only [formOn, Seen.cross, Seen.line, Seen.known, (after_names p a).1]
  | .short, .fetch x i, q =>
    have n := N fun e => by have := q.2; rw [e] at this; exact this
    simp only [formOn, Seen.cross, Seen.line, Seen.known, n.inner]
  | .short, .shift x, ⟨_, r, side, s, o⟩ =>
    have n := N (by simp [s])
    cases f : X.Γ.fast
    · have g (i) : (v.seen a).fetched U x i = (u.seen a).fetched U x i := fetched_eq (got_stays p fun w r' _ k => by
        have k := k.2
        split at k
        · rename_i side' s'
          simp only [f, Bool.false_eq_true, if_false] at k
          obtain rfl := side_eq o k.2
          obtain rfl := same r' (by rw [shift_len s, shift_len s']) (by omega)
          simp [f, k.1] at r
        all_goals simp [f] at k)
      simp only [formOn, Seen.cross, Seen.line, Seen.known, n.inner, n.owner, g]
    · simp only [formOn, Seen.cross, Seen.line, Seen.known, n.inner, n.owner, f, if_true]
  | .two, .mark x, ⟨_, side, s, o⟩ =>
    have n := N (by simp [s])
    have g : (v.seen a).got (.plain .short (.shift x)) = (u.seen a).got (.plain .short (.shift x)) :=
      got_stays p fun w r _ ⟨_, _, side', s', o'⟩ => by
        obtain rfl := side_eq o o'
        have := (after_view r).length_le
        rw [mark_len s, shift_len s'] at this
        split at this <;> omega
    simp only [formOn, Seen.cross, Seen.line, Seen.known, n.markPair g, n.owner, g]
  | .long, .low k, ⟨g, s⟩ =>
    have n := N (by simp [s])
    have t : (v.seen a).tops = (u.seen a).tops := by
      have tp (k i) : (v.seen a).got (.plain .two (.top k i)) = (u.seen a).got (.plain .two (.top k i)) :=
        got_stays p fun w r _ k => by
          have := after_view r
          rw [step_top.1 k.1, List.prefix_nil] at this
          simp [step_nil this] at s
      funext k
      simp only [Seen.tops, tp]
    simp only [formOn, Seen.cross, Seen.line, Seen.known, n.nonce, n.name, n.c, t, gate_stays h p List.prefix_rfl s]
  | .long, .band k, ⟨g, D, s, _⟩ =>
    obtain ⟨w, _, _, e, s', -⟩ := step_band s
    have d : (v.seen a).doubt = (u.seen a).doubt := by
      rw [doubt_of (grown_after h p) (after_view p) ((step_on h p).symm.trans s), doubt_of h List.prefix_rfl s]
    simp only [formOn, Seen.cross, Seen.line, Seen.known, d, gate_stays h p (w := w) (by rw [e]; simp) s']
  | .long, .release i, s =>
    rcases p.cases_head with rfl | ⟨_, ⟨_, _, t, -⟩, -⟩
    · rfl
    · exact (t.1.2 a s).elim
end Truth
theorem truth_stays (V : X.Vals) (h : X.Grown u) (p : X.After u v) (q : u.Holds X.t a z) :
    V.truth (v.seen a) v.one z = V.truth (u.seen a) u.one z := by
  have e : V.hand (v.seen a) = V.hand (u.seen a) := by simp only [Vals.hand, (after_names p a).2.2.2]
  match z, q with
  | .plain c x, q => rw [V.truth_plain, V.truth_plain, Vals.flat, e, Truth.form_stays h p q, Vals.flat]
  | .level c n m, q =>
    obtain ⟨l, i, k, -, e'⟩ := level_iff.1 q.1
    simp only [Vals.truth, Seen.term, e, after_one p, Truth.folded_stays h p l k e']
  | .opened c s, q => simp only [Vals.truth, Seen.term, e, after_one p, Truth.folded_stays h p q.1 q.2.1 (Nat.add_comm _ _)]
end ExactSeeds.SlotRuns.Proof.Sched
