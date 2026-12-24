import LedgerRules.ClockPolicy
import LedgerRules.Relay
/-! Host timing and fee rules (not consensus). void k: block k has no leaf. Full and light hosts run the same functions. -/
namespace LedgerRules.HostTiming
open LedgerRules.ChainCircuits
variable (P : Par) (Hs : Hist)
def _root_.LedgerRules.ChainCircuits.Par.g : Nat := if 32 ≤ P.E then 8 else 1
def grid (a : Nat) : Nat := if a < P.g then a else a / P.g * P.g
def same (void : Nat → Bool) (n : Nat) : Bool := void n && P.lag < n && n / P.E == (n - 1) / P.E && P.x n == P.x (n + 1)
def head (void : Nat → Bool) : Nat → Nat | 0 => 0 | n + 1 => if same P void n then head void n else n + 1
/-- grid, then down over empty blocks -/
def round (void : Nat → Bool) (a : Nat) : Nat := head P void (grid P a)
def ripeG (born n : Nat) : Bool := born < grid P (P.ancAt n)
/-- the anchor of a form that leaves at length n; last: anchor of the last form out, and whether it is on the chain -/
def target (void : Nat → Bool) (n : Nat) : Option (Nat × Bool) → Nat
  | some (a, on) => if on && n ≤ Hs.exp (P.x a) then a else round P void (anchorFor P Hs n (P.x a))
  | none => round P void (P.ancAt n)
/-- a form leaves only on its target, and not when pools would call it lapsing -/
def mayLeave (void : Nat → Bool) (n : Nat) (last : Option (Nat × Bool)) (a : Nat) : Bool := a == target P Hs void n last && n + 3 ≤ Hs.exp (P.x a)
/-- units of 7.5 s: fixed 4, uniform 0..7 -/
def dueAt (t r : Nat) : Nat := t + 4 + r % 8
/-- the timer counts from t0, when proving began; a proof that overruns the fixed part (ready at t) takes a later slot of 12 -/
def slot (t0 t : Nat) : Nat := t0 + 12 * Relay.up (t - t0 - 4) 12
theorem slot_hides {t0 t} (h : t ≤ t0 + 4) : slot t0 t = t0 := by unfold slot Relay.up; omega
theorem slot_ready (t0 t r) : t ≤ dueAt (slot t0 t) r := by unfold dueAt slot Relay.up; omega
def walletOkG : Bool := P.D + P.g + P.lag + Hs.early + (if P.g = 8 then 5 else 2) < P.E
/-- a bump doubles, to class 3 and the signed cap at most -/
def bump (u cap fee : Nat) : Option Nat := if 0 < fee ∧ 2 * fee ≤ min cap (4 * u) then some (2 * fee) else none
theorem grid_near (a) : grid P a ≤ a ∧ a < grid P a + P.g := by
  unfold grid Par.g; split <;> split <;> omega
theorem head_le (v) : ∀ n, head P v n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by unfold head; split; exact Nat.le_succ_of_le (head_le v n); exact Nat.le_refl _
/-- rounding keeps the index (so life, pairs) and passes empty blocks only (so every ripe input stays under the anchor) -/
theorem head_same (v) : ∀ n, P.x (head P v n) = P.x n ∧ ∀ k, head P v n ≤ k → k < n → v k = true
  | 0 => ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    unfold head; split
    · next h =>
      simp only [same, Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨(head_same v n).1.trans h.2, fun k a b => ?_⟩
      by_cases e : k = n
      · exact e ▸ h.1.1.1
      · exact (head_same v n).2 k a (by omega)
    · exact ⟨rfl, fun k a b => by omega⟩
theorem ripe_under {v born n} (h : ripeG P born n) (f : v born = false) : born < target P Hs v n none := by
  simp only [ripeG, decide_eq_true_eq] at h
  refine Nat.lt_of_not_le fun a => ?_
  have := (head_same P v _).2 born a h; simp [f] at this
/-- an empty block inside an index opens no new anchor -/
theorem head_empty {v n} (h : same P v n) : head P v (n + 1) = head P v n := by simp [head, h]
/-- a first form's anchor is a function of the chain at release, D deep at least -/
theorem first_form {v n a} (h : mayLeave P Hs v n none a) : a = round P v (n - P.D) ∧ a ≤ n - P.D ∧ n + 3 ≤ Hs.exp (P.x a) := by
  simp only [mayLeave, target, Par.ancAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1, h.1 ▸ Nat.le_trans (head_le P v _) (grid_near P _).1, h.2⟩
theorem due_range (t r) : t + 4 ≤ dueAt t r ∧ dueAt t r < t + 12 := by unfold dueAt; omega
/-- the fee of class c + 1 pays the old fee and its own conventional fee -/
theorem bump_pays {u cap fee f} (h : bump u cap fee = some f) (p : u ≤ fee) : fee + u ≤ f ∧ f ≤ cap ∧ f ≤ 4 * u := by
  unfold bump at h; split at h <;> simp at h; omega
theorem feeAt_cls {u c} (p : 0 < u) (h : 1 ≤ c) (t : c ≤ 8) : Relay.payCls 1 8 (Relay.feeAt 1 u c) u = c := by
  have : u ≤ u * 2 ^ (c - 1) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  simp only [Relay.payCls, Relay.feeAt, Nat.one_mul, Nat.mul_div_cancel_left _ p, Nat.log2_two_pow]
  rw [ite_eq_right (by omega)]; omega
/-- signed expiry: the first multiple of 8 at or above tip + life (40 by default) -/
def tillOf (l life : Nat) : Nat := (l + life + 7) / 8 * 8
/-- grid, least depth, expiry above the anchor; g = 0: off. Other values are for toy epochs. -/
structure Life where (g := 8) (deep := 10) (span := 56)
/-- device: no approval without any end -/
def dLife (till x1 : U) : Bool := till != 0 || x1 + 1 != 0
variable (L : Life)
def margin : Nat := if P.g = 8 then 6 else 3
/-- the anchor named by the expiry, once it is D = 8 deep and while its index lives -/
def pinned (n till : Nat) : Bool := L.g != 0 && till % L.g == 0 && L.span < till && till + P.D ≤ n + L.span && n + margin P ≤ Hs.exp (P.x (till - L.span))
def targetT (void : Nat → Bool) (n till : Nat) (last : Option (Nat × Bool)) : Nat := if last.isNone && pinned P Hs L n till then till - L.span else target P Hs void n last
def leaveT (void : Nat → Bool) (n till : Nat) (last : Option (Nat × Bool)) (a : Nat) : Bool :=
  a == targetT P Hs L void n till last && n + margin P ≤ Hs.exp (P.x a) && (till == 0 || n + margin P ≤ till)
/-- the grid height 10 to 17 below the held tip; no clock -/
def baseF (l : Nat) : Nat := (l - L.deep) / L.g * L.g
/-- at planning: expiry b + 56 (life 40; longer by the user's choice), and the length at which inputs must be ripe -/
def plan (l life : Nat) : Option (Nat × Nat) := if L.g ≠ 0 then let b := baseF L l; some (b + L.span + Relay.up (life - 40) 8 * 8, if b = 0 then l else b + P.D) else some (tillOf l life, l)
/-- only a full block since the last try (sent) opens a bump -/
def bumpT (full sent u cap fee : Nat) : Option Nat := if sent < full then bump u cap fee else none
theorem till_range (l k) : l + k ≤ tillOf l k ∧ tillOf l k < l + k + 8 ∧ tillOf l k % 8 = 0 := by unfold tillOf; omega
theorem plan_live (l life) : (plan P L l life).isSome := by unfold plan; split <;> rfl
/-- default plan: the anchor till - 56 is on the grid, 10 to 17 deep, at or below the grid anchor and the closers' 16-grid from then on, and above every ripe input -/
theorem pin_ok {l n born till r} (g : P.g = 8) (d : P.D = 8) (h : plan P {} l 40 = some (till, r)) (z : 56 < till) (t : l ≤ n) : let a := till - 56
    baseF {} l = a ∧ till % 8 = 0 ∧ a + 10 ≤ l ∧ l ≤ a + 17 ∧ a ≤ grid P (P.ancAt n) ∧ a ≤ n / 16 * 16 ∧ (ripeG P born r → born < a) := by
  simp only [plan, baseF, d, ne_eq, Nat.reduceEqDiff, not_false_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq, Relay.up] at h
  obtain ⟨e, rfl⟩ := h
  have b0 : (l - 10) / 8 * 8 ≠ 0 := by omega
  simp only [baseF, ripeG, grid, Par.ancAt, g, d, b0, ite_false, decide_eq_true_eq]
  refine ⟨by omega, by omega, by omega, by omega, by split <;> omega, by omega, fun r => ?_⟩
  split at r <;> omega
/-- the first form shows nothing beyond the expiry; later forms keep its anchor while it stands -/
theorem pin_forms {v n till a} (p : pinned P Hs L n till) (h : leaveT P Hs L v n till none a) : a = till - L.span ∧
    ∀ m b, m ≤ Hs.exp (P.x a) → leaveT P Hs L v m till (some (a, true)) b → b = a := by
  simp only [leaveT, targetT, p, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨by simpa using h.1.1, fun m b e k => ?_⟩
  simp only [leaveT, targetT, target, Bool.and_eq_true, beq_iff_eq] at k; simpa [e] using k.1.1
/-- what leaves is not lapsing for the pool, with 3 blocks in transit where E >= 32 -/
theorem leave_lives {v n till l a} (h : leaveT P Hs L v n till l a) : n + margin P ≤ Hs.exp (P.x a) ∧ (till = 0 ∨ n + margin P ≤ till) ∧ 3 ≤ margin P := by
  simp only [leaveT, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.2, h.2, by unfold margin; split <;> omega⟩
theorem bump_full {full sent u cap fee f} (h : bumpT full sent u cap fee = some f) : sent < full ∧ f = 2 * fee := by
  unfold bumpT bump at h; split at h; (split at h <;> simp at h; omega); cases h
end LedgerRules.HostTiming
