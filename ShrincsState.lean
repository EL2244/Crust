-- CLAWD SHRINCS Research: abstract signer-state model for a stateful
-- hash-based signature path. Synthetic and non-signing.
-- It contains no hash, key, signature or wire format, and proves nothing about
-- SHRINCS security, about any program, or about hardware rollback resistance.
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

#print axioms index_strictly_increases
#print axioms never_reuse
#print axioms within_budget
#print axioms persisted_before_release
#print axioms exhausted_refuses
#print axioms disabled_is_final
#print axioms restore_disables_stateful
#print axioms trusting_restore_reuses
#print axioms emit_before_persist_reuses

end Crust.ShrincsState
