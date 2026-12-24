import LedgerRules.ClockPolicy
/-! Default life and anchor of an approval; for default plans, used in place of ancAt, anchorFor and release. No memory. -/
namespace LedgerRules.ChainCircuits.ApprovalLife
/-- the grid height b for the held tip l of most work; no clock -/
def gridAt (l : Nat) : Nat := (l - 10) / 8 * 8
/-- ts: header times, newest first (s). Else the host asks its user; times alone refuse nothing. -/
def fresh (ts : List Nat) (now : Nat) : Bool := (ts.take 11).any (now ≤ · + 900)
def tillOf (b : Nat) : Nat := b + 56
/-- the anchor of every form of a default plan, read off the signed expiry -/
def ancFor (till : Nat) : Nat := till - 56
/-- the anchor that closers name, and the highest that strangers lift to; h: length of the parent -/
def phi (h : Nat) : Nat := h / 16 * 16
theorem anc_till (b) : ancFor (tillOf b) = b := by simp [ancFor, tillOf]
/-- on the grid, 10 to 17 deep, with a public end 39 to 46 blocks on -/
theorem grid_inv {l} (h : 10 ≤ l) : let b := gridAt l; b % 8 = 0 ∧ b + 10 ≤ l ∧ l ≤ b + 17 ∧ tillOf b % 8 = 0 ∧ l + 39 ≤ tillOf b ∧ tillOf b ≤ l + 46 := by
  simp only [gridAt, tillOf]; omega
/-- a default form never waits for the closers' anchor -/
theorem grid_phi {b h} (g : b % 8 = 0) (d : b + 8 ≤ h) : b ≤ phi h ∧ phi h ≤ h := by simp only [phi]; omega
/-- depth below which hosts take a block as final -/
def fin : Nat := 100
/-- locks and 'dead' follow the earlier end, f = fin blocks deep: only then may a new plan share no input (in place of replan) -/
def dead (Hs : Hist) (n till x1 : Nat) (f := fin) : Bool := till != 0 && till + f < n || Hs.exp x1 + f < n
def replan [BEq α] (Hs : Hist) (n till x1 : Nat) (old new : List α) (f := fin) : Bool := dead Hs n till x1 f || old.any new.contains
/-- after a reorg of f blocks at most, a dead approval fails [expiry], or [age] at every index that V allows -/
theorem dead_ok {Hs n till x1 m x f} (h : dead Hs n till x1 f) (r : n ≤ m + f) (e : Hs.exp x ≤ Hs.exp x1) : ¬ ((till = 0 ∨ m ≤ till) ∧ m ≤ Hs.exp x) := by
  simp only [dead, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h; omega
end LedgerRules.ChainCircuits.ApprovalLife
