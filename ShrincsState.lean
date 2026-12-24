-- CLAWD SHRINCS Research: abstract signer-state model for a stateful
-- hash-based signature path. Synthetic and non-signing.
-- It contains no hash, key, signature or wire format, and proves nothing about
-- SHRINCS security, about any program, or about hardware rollback resistance.
-- Extension (follow-up): the model also covers two clones of one signer and
-- a silent (undetected) rollback, and shows one-time-index reuse in both.
-- The single-signer results therefore rest on two assumptions — restores are
-- detected, and there is one live instance — which are named in the
-- statements below (`RestoreDetected`, `SingleLive`) rather than left
-- implicit in the definitions.
namespace Crust.ShrincsState

/-- One signer. `next`, `cap` and `enabled` are durable; `pending` is volatile.
`emitted` is ghost history (newest first): every one-time index ever released. -/
structure Signer where
  next : Nat
  cap : Nat
  enabled : Bool
  pending : Option Nat
  emitted : List Nat

inductive Event where
  /-- Durably advance the counter, and only then hold the old value for signing. -/
  | reserve
  /-- Release the signature for the held index. -/
  | emit
  /-- Lose volatile state. A held index is burned. -/
  | crash
  /-- Restore a seed or backup. The restored counter is arbitrary. -/
  | restore (counter : Nat)
deriving DecidableEq

def init (cap : Nat) : Signer := ⟨0, cap, true, none, []⟩

def step (s : Signer) : Event → Signer
  | .reserve =>
    if s.enabled = true ∧ s.pending = none ∧ s.next < s.cap then
      { s with next := s.next + 1, pending := some s.next }
    else s
  | .emit =>
    match s.pending with
    | some i => { s with pending := none, emitted := i :: s.emitted }
    | none => s
  | .crash => { s with pending := none }
  | .restore k => { s with next := k, enabled := false, pending := none }

def run (s : Signer) (es : List Event) : Signer := es.foldl step s

structure Inv (s : Signer) : Prop where
  decreasing : s.emitted.Pairwise (· > ·)
  below : s.enabled = true → ∀ e ∈ s.emitted, e < s.next
  held : ∀ i, s.pending = some i →
    s.enabled = true ∧ i < s.next ∧ i < s.cap ∧ ∀ e ∈ s.emitted, e < i
  budget : ∀ e ∈ s.emitted, e < s.cap

theorem inv_init (cap : Nat) : Inv (init cap) := by
  constructor <;> simp [init]

theorem inv_step (s : Signer) (ev : Event) (h : Inv s) : Inv (step s ev) := by
  obtain ⟨hd, hb, hh, hc⟩ := h
  cases ev with
  | reserve =>
    simp only [step]
    split
    · rename_i g
      refine ⟨hd, ?_, ?_, hc⟩
      · intro _ e he
        exact Nat.lt_succ_of_lt (hb g.1 e he)
      · intro i hi
        cases hi
        exact ⟨g.1, Nat.lt_succ_self _, g.2.2, hb g.1⟩
    · exact ⟨hd, hb, hh, hc⟩
  | emit =>
    simp only [step]
    split
    · rename_i i hi
      obtain ⟨_, h1, h2, h3⟩ := hh i hi
      refine ⟨List.pairwise_cons.mpr ⟨fun e he => h3 e he, hd⟩, ?_, ?_, ?_⟩
      · intro hen e he
        rcases List.mem_cons.mp he with rfl | he
        · exact h1
        · exact hb hen e he
      · intro j hj
        cases hj
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact h2
        · exact hc e he
    · exact ⟨hd, hb, hh, hc⟩
  | crash =>
    exact ⟨hd, hb, (fun _ hi => by cases hi), hc⟩
  | restore k =>
    exact ⟨hd, (fun h => by cases h), (fun _ hi => by cases hi), hc⟩

theorem inv_run (s : Signer) (es : List Event) (h : Inv s) : Inv (run s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (step s e) (inv_step s e h)

/-- Released indices strictly increase over time (the list is newest first),
under any interleaving of reserves, releases, crashes and restores. -/
theorem index_strictly_increases (cap : Nat) (es : List Event) :
    (run (init cap) es).emitted.Pairwise (· > ·) :=
  (inv_run _ es (inv_init cap)).decreasing

/-- No one-time index is ever released twice. -/
theorem never_reuse (cap : Nat) (es : List Event) :
    (run (init cap) es).emitted.Nodup :=
  (index_strictly_increases cap es).imp (fun h => Nat.ne_of_gt h)

/-- Every released index is inside the tree's budget. -/
theorem within_budget (cap : Nat) (es : List Event) :
    ∀ e ∈ (run (init cap) es).emitted, e < cap := by
  have hcap : ∀ (es : List Event) (s : Signer), (run s es).cap = s.cap := by
    intro es
    induction es with
    | nil => intro s; rfl
    | cons e es ih =>
      intro s
      have : (step s e).cap = s.cap := by
        cases e <;> simp only [step] <;> split <;> rfl
      exact (ih (step s e)).trans this
  intro e he
  have := (inv_run _ es (inv_init cap)).budget e he
  rwa [hcap es (init cap)] at this

/-- A held index is always below the durable counter: persist, then sign. -/
theorem persisted_before_release (cap : Nat) (es : List Event) (i : Nat)
    (h : (run (init cap) es).pending = some i) : i < (run (init cap) es).next :=
  ((inv_run _ es (inv_init cap)).held i h).2.1

/-- At exhaustion the stateful path refuses: nothing changes. -/
theorem exhausted_refuses (s : Signer) (h : s.cap ≤ s.next) :
    step s .reserve = s := by
  simp [step, Nat.not_lt.mpr h]

/-- Once disabled with nothing held, nothing is ever released again. -/
theorem disabled_is_final (s : Signer) (es : List Event)
    (hd : s.enabled = false) (hp : s.pending = none) :
    (run s es).emitted = s.emitted ∧ (run s es).enabled = false := by
  induction es generalizing s with
  | nil => exact ⟨rfl, hd⟩
  | cons e es ih =>
    have key : (step s e).enabled = false ∧ (step s e).pending = none ∧
        (step s e).emitted = s.emitted := by
      cases e <;> simp [step, hd, hp]
    have := ih (step s e) key.1 key.2.1
    exact ⟨this.1.trans key.2.2, this.2⟩

/-- After any restore, whatever counter it brings back, the stateful path
releases nothing. -/
theorem restore_disables_stateful (s : Signer) (k : Nat) (es : List Event) :
    (run (step s (.restore k)) es).emitted = s.emitted :=
  (disabled_is_final (step s (.restore k)) es rfl rfl).1

/-! Negative controls: the two unsafe designs do reuse an index. -/

/-- Unsafe: a restore that trusts the backed-up counter. -/
def trustingRestore (s : Signer) (k : Nat) : Signer :=
  { s with next := k, pending := none }

theorem trusting_restore_reuses :
    ¬ (run (trustingRestore (run (init 4) [.reserve, .emit]) 0)
        [.reserve, .emit]).emitted.Nodup := by
  decide

/-- Unsafe: release first, persist after. A crash in between loses the
increment, so the durable counter does not move. -/
def emitThenCrash (s : Signer) : Signer :=
  { s with emitted := s.next :: s.emitted }

theorem emit_before_persist_reuses :
    ¬ (emitThenCrash (emitThenCrash (init 4))).emitted.Nodup := by
  decide

/-! The assumptions, named. The results above quantify over one signer and
one trace, so two deployment assumptions are easy to miss:

* restore detection — `Inv` survives a restore only because `step` disables
  the signer on restore. A real restore is under no obligation to announce
  itself; the model *defines* it as announced.
* single live instance — the model contains exactly one `Signer`, so there
  is no second evolving copy of the same durable past.

Both are stated below as named, checkable predicates; the no-reuse result
is restated with them as hypotheses; and the constructions after this
section show each one is load-bearing: drop either and reuse is reachable. -/

/-- Restore detection, as a property of a step function: every restore
leaves the signer disabled, whatever counter it brings back. -/
def RestoreDetected (f : Signer → Event → Signer) : Prop :=
  ∀ (s : Signer) (k : Nat), (f s (.restore k)).enabled = false

/-- The model's `step` detects restores — by definition, since its restore
case sets `enabled := false`. A modelling choice, not a fact about backups,
storage or hardware. -/
theorem restore_detected : RestoreDetected step := by
  intro s k
  rfl

/-- No one-time index is ever released twice, with the restore-detection
assumption named as a hypothesis. The hypothesis is a property of `step`
itself (proved as `restore_detected`); naming it keeps the dependence
visible in the statement and stops the statement from being carried over
to a step function that does not detect restores — for `stepSilent` below
the hypothesis is false (`silent_restore_undetected`) and the conclusion
fails (`silent_rollback_reuses`). The other half of the story, a single
live instance, is the `SingleLive` hypothesis of
`clones_single_live_no_reuse` below. -/
theorem never_reuse_checked (cap : Nat) (es : List Event)
    (_h_detect : RestoreDetected step) :
    (run (init cap) es).emitted.Nodup :=
  never_reuse cap es

/-! Silent rollback: a restore the signer cannot see. `trustingRestore`
above is this flaw as a one-off function; here it is a step function, so a
silent restore is a trace event that interleaves with ordinary events. -/

/-- Like `step`, except a restore does NOT disable the signer: the counter
rolls back to the backed-up value and signing continues. -/
def stepSilent (s : Signer) : Event → Signer
  | .restore k => { s with next := k, pending := none }
  | ev => step s ev

def runSilent (s : Signer) (es : List Event) : Signer :=
  es.foldl stepSilent s

/-- `stepSilent` does not detect restores: after one, the signer is still
enabled. -/
theorem silent_restore_undetected : ¬ RestoreDetected stepSilent := by
  intro h
  have h2 := h (init 4) 0
  simp [stepSilent, init] at h2

/-- Unsafe: after index 0 is released, a silent restore rolls the counter
back to 0, and index 0 is released a second time. -/
theorem silent_rollback_reuses :
    ¬ (runSilent (init 4)
        [.reserve, .emit, .restore 0, .reserve, .emit]).emitted.Nodup := by
  decide

/-! Characterising what an event releases, for the clone model below. -/

/-- The index an event releases from a signer, if any: `emit` releases the
held index; every other event releases nothing. -/
def emitOf (s : Signer) (ev : Event) : Option Nat :=
  match ev with
  | .emit => s.pending
  | _ => none

/-- If an event releases nothing, the signer's history is unchanged. -/
theorem emitOf_eq_none {s : Signer} {ev : Event} (h : emitOf s ev = none) :
    (step s ev).emitted = s.emitted := by
  cases ev with
  | reserve =>
    simp only [step]
    split <;> rfl
  | emit =>
    have hp : s.pending = none := h
    simp [step, hp]
  | crash => rfl
  | restore k => rfl

/-- If an event releases an index, the event is `emit`, the index is the
held one, and it lands on the signer's history. -/
theorem emitOf_eq_some {s : Signer} {ev : Event} {i : Nat}
    (h : emitOf s ev = some i) :
    ev = .emit ∧ s.pending = some i ∧
      (step s ev).emitted = i :: s.emitted := by
  cases ev with
  | reserve =>
    have h0 : emitOf s .reserve = none := rfl
    rw [h0] at h
    cases h
  | emit =>
    have hp : s.pending = some i := h
    refine ⟨rfl, hp, ?_⟩
    simp [step, hp]
  | crash =>
    have h0 : emitOf s .crash = none := rfl
    rw [h0] at h
    cases h
  | restore k =>
    have h0 : emitOf s (.restore k) = none := rfl
    rw [h0] at h
    cases h

/-! Two clones of one signer: the single-live-instance assumption dropped. -/

/-- Two signer instances cloned from the same durable state, plus a ghost
history of every index released by either clone since the cloning (newest
first). Each component keeps its own `emitted` list — both contain the
shared pre-clone history — so `released` is the pair-level history: it
counts each post-clone release once. -/
structure ClonePair where
  a : Signer
  b : Signer
  released : List Nat

/-- Clone a signer: both instances start from exactly the same state —
same counter, same cap, same held index, same history. -/
def clone (s : Signer) : ClonePair := ⟨s, s, []⟩

inductive CloneEvent where
  /-- Deliver an event to the left clone. -/
  | left (ev : Event)
  /-- Deliver an event to the right clone. -/
  | right (ev : Event)
deriving DecidableEq

def stepClone (p : ClonePair) : CloneEvent → ClonePair
  | .left ev =>
    ⟨step p.a ev, p.b,
      match emitOf p.a ev with
      | some i => i :: p.released
      | none => p.released⟩
  | .right ev =>
    ⟨p.a, step p.b ev,
      match emitOf p.b ev with
      | some i => i :: p.released
      | none => p.released⟩

def runClone (p : ClonePair) (es : List CloneEvent) : ClonePair :=
  es.foldl stepClone p

/-- Single live instance, as a property of a clone trace: every event is
delivered to the left clone. The right clone may exist — a backup image,
a restored copy — but it is never run. -/
def SingleLive (es : List CloneEvent) : Prop :=
  ∀ e ∈ es, ∃ ev, e = .left ev

/-- The trace used below: a signer that has already released index 0 is
cloned, then each clone in turn reserves and releases. -/
def cloneTrace : List CloneEvent :=
  [.left .reserve, .left .emit, .right .reserve, .right .emit]

/-- The cloned system after `cloneTrace`. -/
def clonedRun : ClonePair :=
  runClone (clone (run (init 4) [.reserve, .emit])) cloneTrace

/-- Unsafe: the two clones release the same one-time index. A concrete
trace, machine-checked by `decide`: both clones inherit counter 1, both
hold and release index 1, and the pair's ghost history is `[1, 1]`. -/
theorem clones_reuse_index : ¬ clonedRun.released.Nodup := by
  decide

/-- The same fact from the components' own histories: index 1 appears in
both clones' `emitted` lists. -/
theorem clones_both_release_one :
    1 ∈ clonedRun.a.emitted ∧ 1 ∈ clonedRun.b.emitted := by
  decide

/-- The reuse trace is not single-live: it runs the right clone. -/
theorem clone_trace_not_single_live : ¬ SingleLive cloneTrace := by
  intro h
  obtain ⟨ev, hev⟩ := h (.right .reserve) (by decide)
  cases hev

/-- Helper for `clones_single_live_no_reuse`: while a clone trace stays
single-live, the right clone never moves, the left clone keeps its
invariant, and the pair's ghost history stays inside the left clone's own
history, inheriting its strict decrease. -/
theorem run_clone_left_only (b : Signer) :
    ∀ (a : Signer) (released : List Nat) (es : List CloneEvent),
      SingleLive es → Inv a → (∀ e ∈ released, e ∈ a.emitted) →
        released.Pairwise (· > ·) →
        (runClone ⟨a, b, released⟩ es).released.Pairwise (· > ·) ∧
          (runClone ⟨a, b, released⟩ es).b = b ∧
          Inv (runClone ⟨a, b, released⟩ es).a ∧
          ∀ e ∈ (runClone ⟨a, b, released⟩ es).released,
            e ∈ (runClone ⟨a, b, released⟩ es).a.emitted := by
  intro a released es
  induction es generalizing a released with
  | nil => intro _ ha hsub hdec; exact ⟨hdec, rfl, ha, hsub⟩
  | cons e es ih =>
    intro hsl ha hsub hdec
    obtain ⟨ev, rfl⟩ := hsl e List.mem_cons_self
    have hsl' : SingleLive es := fun x hx => hsl x (List.mem_cons_of_mem _ hx)
    have hsub' : ∀ e ∈ (match emitOf a ev with
        | some i => i :: released
        | none => released), e ∈ (step a ev).emitted := by
      cases hem : emitOf a ev with
      | none =>
        rw [emitOf_eq_none hem]
        exact hsub
      | some i =>
        obtain ⟨_hev, hpend, hem'⟩ := emitOf_eq_some hem
        intro e he
        have he' : e ∈ i :: released := he
        rcases List.mem_cons.mp he' with rfl | he
        · rw [hem']; exact List.mem_cons_self
        · rw [hem']; exact List.mem_cons_of_mem i (hsub e he)
    have hdec' : (match emitOf a ev with
        | some i => i :: released
        | none => released).Pairwise (· > ·) := by
      cases hem : emitOf a ev with
      | none => exact hdec
      | some i =>
        obtain ⟨_hev, hpend, _hem'⟩ := emitOf_eq_some hem
        exact List.pairwise_cons.mpr
          ⟨fun e he => (ha.held i hpend).2.2.2 e (hsub e he), hdec⟩
    have hstep : runClone ⟨a, b, released⟩ (.left ev :: es)
        = runClone ⟨step a ev, b,
            match emitOf a ev with
            | some i => i :: released
            | none => released⟩ es := rfl
    rw [hstep]
    exact ih _ _ hsl' (inv_step a ev ha) hsub' hdec'

/-- With the single-live-instance assumption restored, the cloned system
is safe: if every event is delivered to one clone, no index is released
twice. The assumption is exactly what the reuse trace violates
(`clone_trace_not_single_live`), so the two results together isolate what
the single-signer theorems were assuming: one live instance, not the
impossibility of a second copy existing. -/
theorem clones_single_live_no_reuse (s : Signer) (hs : Inv s)
    (es : List CloneEvent) (h_single : SingleLive es) :
    (runClone (clone s) es).released.Nodup := by
  have h := (run_clone_left_only s s [] es h_single hs
    (fun e he => by simp at he) (by simp)).1
  exact h.imp (fun hxy => Nat.ne_of_gt hxy)

#print axioms index_strictly_increases
#print axioms never_reuse
#print axioms within_budget
#print axioms persisted_before_release
#print axioms exhausted_refuses
#print axioms disabled_is_final
#print axioms restore_disables_stateful
#print axioms trusting_restore_reuses
#print axioms emit_before_persist_reuses
#print axioms restore_detected
#print axioms never_reuse_checked
#print axioms silent_restore_undetected
#print axioms silent_rollback_reuses
#print axioms emitOf_eq_none
#print axioms emitOf_eq_some
#print axioms clones_reuse_index
#print axioms clones_both_release_one
#print axioms clone_trace_not_single_live
#print axioms run_clone_left_only
#print axioms clones_single_live_no_reuse

end Crust.ShrincsState
