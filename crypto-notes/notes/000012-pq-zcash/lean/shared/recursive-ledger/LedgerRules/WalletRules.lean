import LedgerRules.RelayLaws
/-! The wallet's time, fee and release rules: pure, no memory, the same for every host kind. Heights are chain lengths, times are ms of the host's clock. -/
namespace LedgerRules.WalletRules
open LedgerRules.Relay
/-! Fees. A form: cells, body bytes, lane bytes without signatures, signatures owed, lane outputs. -/
structure Form where (cells body lane sigs outs : Nat)
def Form.u (f : Form) : Nat := units f.cells f.body (f.lane + 17088 * f.sigs) f.outs
def fee (m : Nat) (f : Form) : Nat := feeAt m f.u 1
/-- the cap that is shown and signed; ub bounds the form from above at planning -/
def cap (m : Nat) (ub : Form) : Nat := feeAt m ub.u 3
/-- device, lane payments -/
def feeOk (m : Nat) (f : Form) (x : Nat) : Bool := m * f.u ≤ x && x ≤ 4 * (m * f.u)
/-- a block's units, once bodies and lane bytes match the header: each bundle with its section, each lane payment (cells = body = 0) -/
def countAll (l : List Form) : Nat := (l.map (·.u)).sum
/-- cs: counts kept in the View, tip first (0 for a block whose bodies are not yet in); l: the tip. A full block (over 500 - 64) since the last try, among the last 8. -/
def fullSince (cs : List Nat) (l sent : Nat) : Bool := (cs.take (min 8 (l - sent))).any (436 < ·)
def bump (m u cap x : Nat) : Option Nat := if 0 < x ∧ 2 * x ≤ min cap (4 * (m * u)) then some (2 * x) else none
/-! Retry. last: the earlier of the signed expiry, exp(e) and the section's expiry. -/
def lives (l last : Nat) : Bool := l + 6 ≤ last
inductive Try | wait | resend | bump (fee : Nat) | stop deriving DecidableEq
def retry (m u cap x : Nat) (cs : List Nat) (l sent last : Nat) : Try :=
  if !lives l last then .stop else if l < sent + 4 then .wait else
  match (if fullSince cs l sent then bump m u cap x else none) with | some y => .bump y | none => .resend
/-- another of k nodes than the last one -/
def via (k prev coin : Nat) : Nat := (prev + 1 + coin % (k - 1)) % k
/-! Release. t0: the user's act, the press or the retry's tip; for a queued send, the release before it. ready: all loads, proofs and tests done.
    The bytes then go to a thread that only sends; at the time it compares heights and reads nothing else. -/
def slot (t0 ready : Nat) : Nat := t0 + 90000 * up (ready - t0 - 30000) 90000
def due (t0 ready coin : Nat) : Nat := slot t0 ready + 30000 + coin % 60000
theorem u_pos (f : Form) : 1 ≤ f.u := by unfold Form.u units; omega
theorem u_mono {f g : Form} (h : f.cells ≤ g.cells ∧ f.body ≤ g.body ∧ f.lane ≤ g.lane ∧ f.sigs ≤ g.sigs ∧ f.outs ≤ g.outs) : f.u ≤ g.u := by unfold Form.u units up; omega
/-- the first form is of class 1, passes the device, and two bumps fit the cap -/
theorem fee_ok {m f ub} (z : 0 < m) (h : f.u ≤ ub.u) : payCls m 8 (fee m f) f.u = 1 ∧ feeOk m f (fee m f) ∧ 4 * fee m f ≤ cap m ub := by
  have := Nat.mul_le_mul_left m h
  refine ⟨(cls_feeAt (by decide) (by decide) (Nat.mul_pos z (u_pos f))).1, ?_, ?_⟩ <;> simp [feeOk, fee, cap, feeAt] <;> omega
/-- a bump follows a full block, 4 blocks, doubles, is a lawful replacement, and stays under cap and class 3 -/
theorem retry_bump {m u cap x cs l sent last y} (h : retry m u cap x cs l sent last = .bump y) (p : m * u ≤ x) :
    (∃ c ∈ cs.take (min 8 (l - sent)), 436 < c) ∧ sent + 4 ≤ l ∧ l + 6 ≤ last ∧ y = 2 * x ∧ x + m * u ≤ y ∧ y ≤ cap ∧ y ≤ 4 * (m * u) := by
  unfold retry at h; split at h; · cases h
  split at h; · cases h
  split at h; rotate_left; · cases h
  rename_i a b _ w e; cases h; split at e; rotate_left; · cases e
  rename_i f; unfold bump at e; split at e; rotate_left; · cases e
  cases e; simp only [lives, Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at a
  exact ⟨by simpa [fullSince] using f, by omega, a, rfl, by omega, by omega, by omega⟩
theorem bump_cls {m u c} (z : 0 < m * u) (a : 1 ≤ c) (b : c < 8) : payCls m 8 (2 * feeAt m u c) u = c + 1 := by
  obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  have e : 2 * feeAt m u (c + 1) = feeAt m u (c + 1 + 1) := by simp only [feeAt, Nat.add_sub_cancel, Nat.pow_succ]; rw [← Nat.mul_assoc (m * u), Nat.mul_comm]
  rw [e]; exact (cls_feeAt (by omega) (by omega) z).1
/-- a live form goes out again every 4 blocks -/
theorem retry_live {m u cap x cs l sent last} (a : l + 6 ≤ last) (b : sent + 4 ≤ l) : let t := retry m u cap x cs l sent last; t ≠ .wait ∧ t ≠ .stop := by
  simp only [retry, lives, a, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, Nat.not_lt.2 b]; split <;> simp
theorem via_other {k p c} (h : 2 ≤ k) (q : p < k) : via k p c < k ∧ via k p c ≠ p := by
  have := Nat.mod_lt c (show 0 < k - 1 by omega); unfold via; generalize c % (k - 1) = r at *
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  by_cases g : p + 1 + r < k
  · rw [Nat.mod_eq_of_lt g]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
/-- work done in 30 s leaves no trace in the time; nothing leaves before it is ready; an overrun shows its slot only -/
theorem due_hides {t0 r c} (h : r ≤ t0 + 30000) : due t0 r c = t0 + 30000 + c % 60000 := by unfold due slot up; omega
theorem due_ready (t0 r c) : r ≤ due t0 r c ∧ t0 + 30000 ≤ due t0 r c ∧ (slot t0 r - t0) % 90000 = 0 := by unfold due slot up; omega
#print axioms retry_bump
#print axioms due_ready
end LedgerRules.WalletRules
