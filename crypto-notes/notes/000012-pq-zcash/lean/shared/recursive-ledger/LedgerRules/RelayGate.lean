/-! Node rules that the quantum bounds need: the caps. -/
namespace LedgerRules.Relay
inductive Go | drop | ban | stored | check deriving DecidableEq
/-- Outside blocks, after the pool's rules: anchor by value, then for a stamp v, stored verdict, pair, tree; the first failure stops. -/
def intake (stamp anchor : Bool) (v stored pair tree : Unit → Bool) : Go :=
  if !anchor then .drop else if !stamp then .check else if !v () then .drop else if stored () then .stored else if pair () && tree () then .check else .ban
theorem no_ticket_no_check {a v s p t} (h : intake true a v s p t = .check) : a ∧ v () ∧ p () ∧ t () := by
  unfold intake at h; cases a <;> cases h1 : v () <;> cases h2 : s () <;> cases h3 : p () <;> cases h4 : t () <;> simp_all
theorem anchor_first {k v s p t} : intake k false v s p t = .drop := rfl
/-- A block's strings are read only under a worked header, and not ahead of 9/8 of the schedule (slots of 75 s) plus d. -/
def reads (worked : Bool) (height slots d : Nat) : Bool := worked && height ≤ 9 * slots / 8 + d
theorem reads_inv {w h s d} (r : reads w h s d) : w ∧ 8 * h ≤ 9 * s + 8 * d := by simp [reads] at r; exact ⟨r.1, by omega⟩
/-- header time; ts: the last 11 -/
def median (ts : List Nat) : Nat := ts.mergeSort.getD (ts.length / 2) 0
def timely (ts : List Nat) (t : Nat) : Bool := median ts < t
def stampAt (ts : List Nat) (now : Nat) : Nat := max now (median ts + 1)
theorem stamp_ok (ts now) : timely ts (stampAt ts now) := decide_eq_true (Nat.le_max_right ..)
/-- row fields, tested before any proof: strings a block, cells a string -/
def caps (strs cap : Nat) (cells : List Nat) : Bool := cells.length ≤ strs && cells.all (· ≤ cap)
theorem caps_inv {k c l} (h : caps k c l) : l.sum ≤ k * c := by
  simp only [caps, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have : ∀ l : List Nat, (∀ x ∈ l, x ≤ c) → l.sum ≤ l.length * c := fun l g => by
    induction l with
    | nil => simp
    | cons x t ih => have := g x (by simp); have := ih fun y hy => g y (by simp [hy]); simp [Nat.succ_mul]; omega
  exact Nat.le_trans (this l h.2) (Nat.mul_le_mul_right _ h.1)
/-- a maker's closes: k a slot of its clock; state (slot, used) -/
def left (k : Nat) (b : Nat × Nat) (t : Nat) : Nat := if b.1 < t then k else k - b.2
def take (k : Nat) (b : Nat × Nat) (t : Nat) : Bool × Nat × Nat := if left k b t = 0 then (false, b) else (true, if b.1 < t then (t, 1) else (b.1, b.2 + 1))
def grants (k : Nat) : Nat × Nat → List Nat → Nat | _, [] => 0 | b, t :: r => (take k b t).1.toNat + grants k (take k b t).2 r
/-- whatever asks, and though the clock falls back: k closes a slot up to the latest -/
theorem bucket (k : Nat) (ts : List Nat) (b : Nat × Nat) (T : Nat) (h : ∀ t ∈ ts, t ≤ T) (z : b.1 ≤ T) (u : b.2 ≤ k) : grants k b ts + b.2 ≤ k * (T - b.1) + k := by
  induction ts generalizing b with
  | nil => simp [grants]; omega
  | cons t r ih =>
    have q := h t (by simp); have h' := fun y hy => h y (List.mem_cons_of_mem t hy)
    by_cases e : left k b t = 0
    · have := ih b h' z u; simpa [grants, take, e] using this
    by_cases c : b.1 < t
    · have := ih (t, 1) h' q (by simp [left, c] at e; omega)
      have m : k * (T - t + 1) ≤ k * (T - b.1) := Nat.mul_le_mul_left _ (by omega)
      simp [grants, take, e, c, Nat.mul_add] at *; omega
    · have := ih (b.1, b.2 + 1) h' z (by simp [left, c] at e; simp; omega)
      simp [grants, take, e, c] at *; omega
#print axioms bucket
end LedgerRules.Relay
