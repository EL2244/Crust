import HelpedWhiteout.Proof.PlanBook
/-! # The moves of the machine with all rules: the state after each move, and one case for each outcome -/
noncomputable section
namespace HelpedWhiteout.Book
open Classical Finset Function
variable {n : ℕ} {D ι X Y : Type} {B : Board n} {s : State n D ι X Y} {p : ℕ} {a : Proc n D ι X} {h : Held n D ι X}

/-- The ledger that a Deal of the batch writes. -/
abbrev Batch.opened (b : Batch n D ι) : Ledger n D ι := ⟨b.led.U, insert b.triple b.led.O⟩
/-- What party `i` holds right after its Deal. -/
abbrev Batch.first (b : Batch n D ι) (i : Fin n) (cm : ℕ → D) : Held n D ι X :=
  ⟨b, false, fun k => if i ∈ b.S ∧ k < b.K then some ⟨cm k, none⟩ else none, 0⟩
/-- The ledger that Settle writes. -/
abbrev Ledger.settle (B : Board n) (l : Ledger n D ι) (t : Triple n D) (R : Option (Finset (Fin n) × (Fin n → ι → ℕ))) : Ledger n D ι :=
  ⟨l.U + settled B all t R, l.O.erase t⟩

/-! ## The state after each move -/
theorem next_start (p : ℕ) (i : Fin n) : next B all s (.start p i) =
    ⟨update s.procs p (some ⟨i, s.disk i, none, fun _ => none, false⟩), s.disk, s.log⟩ := rfl
theorem next_restore (i : Fin n) (sv : Saved n D ι) : next B all s (.restore i sv) =
    ⟨fun p => (s.procs p).map fun a => { a with old := a.old || a.i = i }, update s.disk i sv, .restore i :: s.log⟩ := rfl
theorem next_hello (ha : s.procs p = some a) (x : D) : next B all s (.hello p x) =
    ⟨update s.procs p (some { a with nonce := some x }), s.disk, .hello a.i x :: s.log⟩ := by
  simp [next, ha, State.put]
theorem next_deal (ha : s.procs p = some a) {b : Batch n D ι} (room : B.Room b.toOrder) (same : s.disk a.i = a.last)
    (keep : Bool) (cm : ℕ → D) : next B all s (.deal p b keep cm) =
    ⟨update s.procs p (some ⟨a.i, b.opened :: a.last, none, update a.held b.rid (some (b.first a.i cm)), a.old⟩),
      update s.disk a.i (b.opened :: a.last), .dealt a.i b (b.opened :: a.last) a.old :: s.log⟩ := by
  simp [next, ha, State.put, State.write, Proc.hold, room, same]
theorem next_deal_keep (ha : s.procs p = some a) {b : Batch n D ι} (full : ¬ B.Room b.toOrder) (same : s.disk a.i = a.last)
    (cm : ℕ → D) : next B all s (.deal p b true cm) =
    ⟨update s.procs p (some { a with last := b.led :: a.last, nonce := none }),
      update s.disk a.i (b.led :: a.last), .wrote a.i (b.led :: a.last) :: s.log⟩ := by
  simp [next, ha, State.put, State.write, full, same]
theorem next_deal_pass (ha : s.procs p = some a) {b : Batch n D ι} (full : ¬ B.Room b.toOrder) (cm : ℕ → D) :
    next B all s (.deal p b false cm) = ⟨update s.procs p (some { a with nonce := none }), s.disk, s.log⟩ := by
  simp [next, ha, State.put, full]
theorem next_deal_ends (ha : s.procs p = some a) {b : Batch n D ι} {keep : Bool} (writes : B.Room b.toOrder ∨ keep = true)
    (other : s.disk a.i ≠ a.last) (cm : ℕ → D) : next B all s (.deal p b keep cm) = ⟨update s.procs p none, s.disk, s.log⟩ := by
  by_cases room : B.Room b.toOrder
  · simp [next, ha, State.write, Proc.hold, room, other]
  · simp [next, ha, State.write, room, other, writes.resolve_left room]
theorem next_admit (ha : s.procs p = some a) {rid : D} (hh : a.held rid = some h) (every : Bool) :
    next B all s (.admit p rid every) =
    ⟨update s.procs p (some { a with held := update a.held rid (some { h with ready := true }) }), s.disk,
      (if every then [.sure a.i h.b] else []) ++ s.log⟩ := by
  simp [next, ha, hh, State.put, State.onHeld, Proc.hold]
theorem next_reveal (ha : s.procs p = some a) {rq : Request n D X} (hh : a.held rq.rid = some h) (msg : Y) :
    next B all s (.reveal p msg rq) =
    ⟨update s.procs p (some { a with
        held := update a.held rq.rid (some { h with token := update h.token rq.k (some ⟨rq.L a.i, some rq⟩) }) }),
      s.disk, .bound a.i h.b msg rq :: s.log⟩ := by
  simp [next, ha, hh, State.put, State.onHeld, Proc.hold]
theorem next_answer (ha : s.procs p = some a) {rid : D} (hh : a.held rid = some h) {k : ℕ} {t : Token n D X} (ht : h.token k = some t)
    {rq : Request n D X} (hb : t.bound = some rq) (e : Option (ι → ℕ)) : next B all s (.answer p rid k e) =
    ⟨update s.procs p (some { a with
        held := update a.held rid (some { h with token := update h.token k none, report := h.report + e.getD fun _ => B.E }) }),
      s.disk, e.toList.map (.answered a.i rq) ++ s.log⟩ := by
  simp [next, ha, hh, ht, hb, State.put, State.onHeld, Proc.hold]
theorem next_close (ha : s.procs p = some a) {rid : D} (hh : a.held rid = some h) : next B all s (.close p rid) =
    ⟨update s.procs p (some { a with held := update a.held rid none }), s.disk, .closed a.i rid (h.closing B all) :: s.log⟩ := by
  simp [next, ha, hh, State.put, State.onHeld, Proc.hold]
theorem next_settle (ha : s.procs p = some a) (same : s.disk a.i = a.last) (t : Triple n D)
    (R : Option (Finset (Fin n) × (Fin n → ι → ℕ))) : next B all s (.settle p t R) =
    ⟨update s.procs p (some { a with last := a.led.settle B t R :: a.last }),
      update s.disk a.i (a.led.settle B t R :: a.last), .wrote a.i (a.led.settle B t R :: a.last) :: s.log⟩ := by
  simp [next, ha, State.put, State.write, same]
theorem next_settle_ends (ha : s.procs p = some a) (other : s.disk a.i ≠ a.last) (t : Triple n D)
    (R : Option (Finset (Fin n) × (Fin n → ι → ℕ))) : next B all s (.settle p t R) = ⟨update s.procs p none, s.disk, s.log⟩ := by
  simp [next, ha, State.write, other]
theorem closing_all (j : ι) : h.closing B all j =
    (h.report j + B.E * #{k ∈ range h.b.K | ∃ t ∈ h.token k, t.bound ≠ none}) ⌈/⌉ B.u := by
  simp [Held.closing]
theorem settled_none (t : Triple n D) (j : ι) : settled B all t none j = B.E * t.K := rfl
theorem settled_some (t : Triple n D) (x : Finset (Fin n) × (Fin n → ι → ℕ)) (j : ι) :
    settled B all t (some x) j = min (B.u * x.1.sup (x.2 · j)) (B.E * t.K) := by
  simp [settled]

/-! ## One case for each outcome, with the tests that passed -/
variable (B s) in
/-- A step of the machine with all rules. -/
inductive Step : State n D ι X Y → Prop
  | start (p : ℕ) (i : Fin n) (honest : i ∉ B.C) :
      Step ⟨update s.procs p (some ⟨i, s.disk i, none, fun _ => none, false⟩), s.disk, s.log⟩
  | restore (i : Fin n) (sv : Saved n D ι) (was : sv = [.empty] ∨ .wrote i sv ∈ s.log ∨ ∃ b o, .dealt i b sv o ∈ s.log) :
      Step ⟨fun p => (s.procs p).map fun a => { a with old := a.old || a.i = i }, update s.disk i sv, .restore i :: s.log⟩
  | hello (p : ℕ) (a : Proc n D ι X) (ha : s.procs p = some a) (x : D) (fresh : .hello a.i x ∉ s.log)
      (unlisted : ∀ j b, s.Did j b → b.nonce a.i ≠ x) :
      Step ⟨update s.procs p (some { a with nonce := some x }), s.disk, .hello a.i x :: s.log⟩
  | deal (p : ℕ) (a : Proc n D ι X) (ha : s.procs p = some a) (b : Batch n D ι) (cm : ℕ → D) (shape : B.Shape b.toOrder)
      (maker : a.i ∈ b.M) (nonce : a.nonce = some (b.nonce a.i)) (above : b.led.Above a.led) (room : B.Room b.toOrder)
      (same : s.disk a.i = a.last) (apart : ∀ j b', s.Did j b' → b'.rid = b.rid → b' = b) :
      Step ⟨update s.procs p (some ⟨a.i, b.opened :: a.last, none, update a.held b.rid (some (b.first a.i cm)), a.old⟩),
        update s.disk a.i (b.opened :: a.last), .dealt a.i b (b.opened :: a.last) a.old :: s.log⟩
  | keep (p : ℕ) (a : Proc n D ι X) (ha : s.procs p = some a) (b : Batch n D ι) (shape : B.Shape b.toOrder)
      (above : b.led.Above a.led) (same : s.disk a.i = a.last) :
      Step ⟨update s.procs p (some { a with last := b.led :: a.last, nonce := none }),
        update s.disk a.i (b.led :: a.last), .wrote a.i (b.led :: a.last) :: s.log⟩
  | pass (p : ℕ) (a : Proc n D ι X) (ha : s.procs p = some a) :
      Step ⟨update s.procs p (some { a with nonce := none }), s.disk, s.log⟩
  | ends (p : ℕ) : Step ⟨update s.procs p none, s.disk, s.log⟩
  | admit (p : ℕ) (a : Proc n D ι X) (ha : s.procs p = some a) (rid : D) (h : Held n D ι X) (hh : a.held rid = some h) (every : Bool)
      (tags : ∀ j ∈ h.b.senders a.i every \ B.C, ∃ b, s.Did j b ∧ b.rid = rid) :
      Step ⟨update s.procs p (some { a with held := update a.held rid (some { h with ready := true }) }), s.disk,
        (if every then [.sure a.i h.b] else []) ++ s.log⟩
  | reveal (p : ℕ) (a : Proc n D ι X) (ha : s.procs p = some a) (msg : Y) (rq : Request n D X) (h : Held n D ι X)
      (hh : a.held rq.rid = some h) (ready : h.ready) (ht : h.token rq.k = some ⟨rq.L a.i, none⟩) :
      Step ⟨update s.procs p (some { a with
          held := update a.held rq.rid (some { h with token := update h.token rq.k (some ⟨rq.L a.i, some rq⟩) }) }),
        s.disk, .bound a.i h.b msg rq :: s.log⟩
  | answer (p : ℕ) (a : Proc n D ι X) (ha : s.procs p = some a) (rid : D) (h : Held n D ι X) (hh : a.held rid = some h) (k : ℕ)
      (cm : D) (rq : Request n D X) (ht : h.token k = some ⟨cm, some rq⟩) (e : Option (ι → ℕ)) :
      Step ⟨update s.procs p (some { a with
          held := update a.held rid (some { h with token := update h.token k none, report := h.report + e.getD fun _ => B.E }) }),
        s.disk, e.toList.map (.answered a.i rq) ++ s.log⟩
  | close (p : ℕ) (a : Proc n D ι X) (ha : s.procs p = some a) (rid : D) (h : Held n D ι X) (hh : a.held rid = some h)
      (signer : a.i ∈ h.b.S) :
      Step ⟨update s.procs p (some { a with held := update a.held rid none }), s.disk, .closed a.i rid (h.closing B all) :: s.log⟩
  | settle (p : ℕ) (a : Proc n D ι X) (ha : s.procs p = some a) (t : Triple n D) (R : Option (Finset (Fin n) × (Fin n → ι → ℕ)))
      (stored : t ∈ a.led.O) (same : s.disk a.i = a.last)
      (reports : ∀ x, R = some x → B.f < #x.1 ∧ x.1 ⊆ t.S ∧ ∀ i ∈ x.1 \ B.C, .closed i t.rid (x.2 i) ∈ s.log) :
      Step ⟨update s.procs p (some { a with last := a.led.settle B t R :: a.last }),
        update s.disk a.i (a.led.settle B t R :: a.last), .wrote a.i (a.led.settle B t R :: a.last) :: s.log⟩

/-- Each move that passes its tests is one of these steps. -/
theorem Step.of_move {x : Move n D ι X Y} (ok : Ok B all s x) (ideal : Ideal B all s x) : Step B s (next B all s x) := by
  cases x with
  | start p i => exact .start p i ok
  | restore i sv => exact .restore i sv ok
  | hello p x =>
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ok
    rw [next_hello ha]
    exact .hello p a ha x ((ideal a ha).1 rfl) fun j b ⟨sv, o, hd⟩ => (ideal a ha).2 rfl j b sv o hd
  | deal p b keep cm =>
    obtain ⟨a, ha, shape, maker, nonce, merge, union⟩ := ok
    have ha : s.procs p = some a := ha
    by_cases same : s.disk a.i = a.last
    · by_cases room : B.Room b.toOrder
      · rw [next_deal ha room same]
        refine .deal p a ha b cm shape maker nonce ⟨merge rfl, union rfl⟩ room same fun j b' ⟨sv, o, hd⟩ => ?_
        refine ideal rfl ⟨fun _ => room, fun a' ha' _ => ?_⟩ j b' sv o hd
        obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
        exact same
      · cases keep
        · rw [next_deal_pass ha room]; exact .pass p a ha
        · rw [next_deal_keep ha room same]; exact .keep p a ha b shape ⟨merge rfl, union rfl⟩ same
    · by_cases writes : B.Room b.toOrder ∨ keep = true
      · rw [next_deal_ends ha writes same]; exact .ends p
      · obtain ⟨full, hk⟩ := not_or.1 writes
        obtain rfl : keep = false := by simpa using hk
        rw [next_deal_pass ha full]; exact .pass p a ha
  | admit p rid every =>
    obtain ⟨a, ha, hh⟩ := ok
    obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 hh
    rw [next_admit ha hh]
    refine .admit p a ha rid h hh every fun j hj => ?_
    obtain ⟨b, sv, o, hd, hb⟩ := ideal rfl a ha h hh j hj
    exact ⟨b, ⟨sv, o, hd⟩, hb⟩
  | reveal p msg rq =>
    obtain ⟨a, ha, h, hh, ready, ⟨cm, bd⟩, ht, once, hcm⟩ := ok
    obtain rfl : bd = none := once rfl
    obtain rfl : cm = rq.L a.i := hcm
    rw [next_reveal ha hh]
    exact .reveal p a ha msg rq h hh ready ht
  | answer p rid k e =>
    obtain ⟨a, ha, h, hh, ⟨cm, bd⟩, ht, hb⟩ := ok
    obtain ⟨rq, rfl⟩ : ∃ rq, bd = some rq := Option.ne_none_iff_exists'.1 hb
    rw [next_answer ha hh ht rfl]
    exact .answer p a ha rid h hh k cm rq ht e
  | close p rid =>
    obtain ⟨a, ha, h, hh, signer⟩ := ok
    rw [next_close ha hh]
    exact .close p a ha rid h hh signer
  | settle p t R =>
    obtain ⟨a, ha, stored, hR⟩ := ok
    by_cases same : s.disk a.i = a.last
    · rw [next_settle ha same]
      exact .settle p a ha t R stored same fun x hx => ⟨(hR x hx).1 rfl, (hR x hx).2 rfl, ideal rfl x hx⟩
    · rw [next_settle_ends ha same]; exact .ends p

/-- Induction over the states that the machine reaches, by the outcomes of a step. -/
theorem Reach.steps {P : State n D ι X Y → Prop} (start : P .start)
    (step : ∀ s s', Reach B all s → P s → Step B s s' → P s') (hs : Reach B all s) : P s := by
  induction hs with
  | start => exact start
  | step x hs ok ideal ih => exact step _ _ hs ih (.of_move ok ideal)

/-- A step only adds to the log. -/
theorem Step.suffix {s' : State n D ι X Y} (st : Step B s s') : s.log <:+ s'.log := by
  cases st <;> first | exact List.suffix_refl _ | exact List.suffix_cons _ _ | exact List.suffix_append _ _
theorem Step.mem {s' : State n D ι X Y} (st : Step B s s') {e : Event n D ι X Y} (he : e ∈ s.log) : e ∈ s'.log := st.suffix.subset he
theorem Step.did {s' : State n D ι X Y} (st : Step B s s') {i : Fin n} {b : Batch n D ι} (hd : s.Did i b) : s'.Did i b :=
  let ⟨sv, o, hd⟩ := hd; ⟨sv, o, st.mem hd⟩
end HelpedWhiteout.Book
