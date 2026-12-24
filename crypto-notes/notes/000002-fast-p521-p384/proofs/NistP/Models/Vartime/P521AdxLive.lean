import NistP.Models.Vartime.P521AdxTables
import NistP.Protocol.Exceptional
import NistP.Spec.Twist
import Batteries.Tactic.OpenPrivate

/-!
# P-521, ADX design, variable time: `Z = 0` only at an exceptional addition

Each piece of the loop keeps `Z ≠ 0`, but for an addition of two points with one x-coordinate.  `E` stands for "such an addition was met".
-/
namespace NistP.Models.Vartime.P521Adx
open NistP.Formulas NistP.Vartime
open TurnOps (signed signed_dbls)
open private link_ok gaps_stand operand_eq NistP.Models.Vartime.P521Adx.Stands from NistP.Models.Vartime.P521Adx

variable {C : Curve} {E : Prop} {P T : C.Point}

def JacX (E : Prop) (P : C.Point) (s : Jac C.F) : Prop := JacOk P s ∧ (s.2.2 = 0 → E)

def SlopeX (E : Prop) (P : C.Point) (s : Slope C.F) : Prop := SlopeOk P s ∧ (s.z = 0 → E)

theorem stays {a b : C.F} (h : a = 0 → E) (k : ¬ E → a ≠ 0 → b ≠ 0) : b = 0 → E :=
  fun z => Classical.byContradiction fun n => k n (fun e => n (h e)) z

theorem single_x {s : Jac C.F} (h : JacX E P s) : JacX E ((2 : ℤ) • P) (single s) := ⟨single_ok h.1, stays h.2 fun _ z => by
  obtain ⟨X, Y, Z⟩ := s
  obtain ⟨X', Y', Z', e⟩ := dbl_jac_3m5s.shape X Y Z
  have j : Rep.jac P X Y Z := h.1 z
  obtain ⟨_, _, _, nz, _⟩ := dbl_jac_3m5s.correct C.two_ne' C.three_ne' j e
    (C.small_smul_ne j.over.1.ne_zero (m := 2) (by norm_num) (by norm_num))
  simpa only [single, e, List.getD_cons_zero, List.getD_cons_succ] using nz⟩

theorem tangent_x {s : Jac C.F} (h : JacX E P s) : SlopeX E P (tangent s) := ⟨tangent_ok h.1, h.2⟩

private theorem yz_ne {s : Slope C.F} (h : SlopeOk P s) (z : s.z ≠ 0) : s.y * s.z ≠ 0 := by
  obtain ⟨k, Y, Z, ⟨x, y, a, hz, rfl, -⟩, -, hy⟩ := h z
  rw [hy]
  exact mul_ne_zero (mul_ne_zero (right_ne_zero_of_mul (C.two_mul_y_ne_zero a)) (pow_ne_zero 3 hz)) hz

theorem chain_x {s : Slope C.F} (h : SlopeX E P s) : SlopeX E ((-2 : ℤ) • P) (chain s) := ⟨chain_ok h.1, stays h.2 fun _ z => by
  have := yz_ne h.1 z
  obtain ⟨nu', m', U', k', Y', Z', X3, e⟩ := dbl_slope_3m4s.shape s.nu s.m (2 * s.u) (s.H / 2) s.y s.z
  have k : Z' = 2 * (s.y * s.z) := dbl_slope_3m4s.lines e (by intros; assumption)
  simp only [chain, e, List.getD_cons_zero, List.getD_cons_succ, k]
  exact mul_ne_zero C.two_ne' (mul_ne_zero C.two_ne' this)⟩

theorem leave_x {s : Slope C.F} (h : SlopeX E P s) : JacX E ((2 : ℤ) • P) (leave s) := ⟨leave_ok h.1, stays h.2 fun _ z => by
  have := yz_ne h.1 z
  obtain ⟨X', Y', Z', e⟩ := dbl_slope_last_2m1s.shape s.nu s.m (2 * s.u) (s.H / 2) s.y s.z
  have k : Z' = 2 * 3 * (s.y * s.z) := dbl_slope_last_2m1s.lines e fun _ _ k => k.trans (by ring)
  simp only [leave, e, List.getD_cons_zero, List.getD_cons_succ, k]
  exact mul_ne_zero C.two_ne' (mul_ne_zero (mul_ne_zero C.two_ne' C.three_ne') this)⟩

private theorem gap_ne {X Y Z x y : C.F} (j : Rep.jac P X Y Z) (hT : IsAff T x y) (h : ¬ (P = T ∨ P = -T)) : x * Z ^ 2 - X ≠ 0 := by
  obtain ⟨x', y', a, hz, rfl, -⟩ := j
  rw [← sub_mul]
  exact mul_ne_zero (sub_ne_zero.2 fun e => h ((a.x_eq_iff hT).1 e.symm)) (pow_ne_zero 2 hz)

theorem add_x {s : Jac C.F} {q : C.F × C.F} (h : JacX E P s) (hT : IsAff T q.1 q.2) (hE : P = T ∨ P = -T → E) :
    JacX E (P + T) (add s q) := ⟨add_ok h.1 hT, stays h.2 fun n z => by
  obtain ⟨X', Y', Z', e⟩ := madd_jac_8m3s.shape s.1 s.2.1 s.2.2 q.1 q.2
  have k : Z' = s.2.2 * (q.1 * s.2.2 ^ 2 - s.1) := madd_jac_8m3s.lines e (by intros; subst_vars; rfl)
  simp only [add, e, List.getD_cons_zero, List.getD_cons_succ, k]
  exact mul_ne_zero (neg_ne_zero.2 C.two_ne') (mul_ne_zero z (gap_ne (h.1 z) hT fun c => n (hE c)))⟩

theorem addChain_x {s : Jac C.F} {q : C.F × C.F} (h : JacX E P s) (hT : IsAff T q.1 q.2) (hE : P = T ∨ P = -T → E) :
    SlopeX E (P + T) (addChain s q) := ⟨addChain_ok h.1 hT, stays h.2 fun n z => by
  obtain ⟨X', Y', Z', L, e⟩ := madd_tangent_y_10m3s.shape s.1 s.2.1 s.2.2 q.1 q.2
  obtain ⟨nu, m, U, k, Y₂, Z₂, e₂⟩ := slope_entry_1m2s.shape X' Y' Z' L
  have z₁ : Z' = (q.1 * s.2.2 ^ 2 - s.1) * s.2.2 := madd_tangent_y_10m3s.lines e (by intros; subst_vars; rfl)
  have z₂ : Z₂ = 2 * Z' := slope_entry_1m2s.lines e₂ (by intros; assumption)
  have : (8 : C.F) ≠ 0 := by rw [show (8 : C.F) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 C.two_ne'
  simp only [addChain, e, e₂, List.getD_cons_zero, List.getD_cons_succ]
  rw [z₂, z₁]
  exact mul_ne_zero (neg_ne_zero.2 this) (mul_ne_zero C.two_ne' (mul_ne_zero (gap_ne (h.1 z) hT fun c => n (hE c)) z))⟩

theorem run_x {s : Slope C.F} {flip : Bool} (h : SlopeX E (signed flip P) s) {n : ℕ} (hn : 1 ≤ n) :
    JacX E (signed (flip ^^ n % 2 == 0) ((2 : ℤ) ^ n • P)) (run n s) := by
  have all : ∀ d, SlopeX E ((-2 : ℤ) ^ d • signed flip P) (chain^[d] s) := fun d => by
    induction d with
    | zero => simpa using h
    | succ d ih => rw [Function.iterate_succ_apply', pow_succ', mul_smul]; exact chain_x ih
  exact ⟨run_ok h.1 hn, (leave_x (all (n - 1))).2⟩

def StateX (E : Prop) (P : C.Point) (s : State C.F) : Prop := JacX E (signed s.2 P) s.1

theorem doublings_x {s : State C.F} (h : StateX E P s) (n : ℕ) : StateX E ((2 : ℤ) ^ n • P) (doublings n s) := by
  refine ⟨doublings_ok h.1 n, ?_⟩
  unfold doublings
  split
  · exact h.2
  split
  · exact (single_x h).2
  · exact (run_x (tangent_x h) (by omega)).2

theorem step_x {s : State C.F} {q : C.F × C.F} (h : StateX E P s) (hT : IsAff T q.1 q.2) (neg : Bool) (n : ℕ)
    (hE : P = signed neg T ∨ P = -signed neg T → E) : StateX E ((2 : ℤ) ^ n • (P + signed neg T)) (step s q neg n) := by
  refine ⟨step_ok h.1 hT neg n, ?_⟩
  have e : signed s.2 P + signed (neg ^^ s.2) T = signed s.2 (P + signed neg T) := by
    cases s.2 <;> cases neg <;> simp [signed, add_comm]
  have hq : IsAff (signed (neg ^^ s.2) T) q.1 (if neg ^^ s.2 then -q.2 else q.2) := by
    cases (neg ^^ s.2)
    exacts [hT, hT.neg]
  have hE' : signed s.2 P = signed (neg ^^ s.2) T ∨ signed s.2 P = -signed (neg ^^ s.2) T → E := fun c => hE (by
    revert c
    cases s.2 <;> cases neg <;> simp [signed, neg_eq_iff_eq_neg, or_comm])
  unfold step
  simp only
  split
  · exact (doublings_x (s := (_, s.2)) (show JacX E _ _ from e ▸ add_x (q := (_, _)) h hq hE') n).2
  · exact (run_x (e ▸ addChain_x (q := (_, _)) h hq hE') (by omega)).2

section Meets
variable {A : Type} [AddCommGroup A]

/-- Horner's rule from `B` on adds a point to itself or to its negative. -/
def hornerMeets : A → List (A × ℕ) → Prop
  | _, [] => False
  | B, g :: l => (B = g.1 ∨ B = -g.1) ∨ hornerMeets ((2 : ℤ) ^ g.2 • (B + g.1)) l

variable (paired : Bool) (T : ℕ → A)

/-- Position and point of each addition, the highest first. -/
def merged : ℕ → List PosStep → List (ℕ × A)
  | _, [] => []
  | _, [a] => [(a.pos, a.operand T)]
  | c, a :: b :: r =>
    if joins paired c a b then (a.pos, a.operand T + b.operand T) :: merged (c + 1) r
    else (a.pos, a.operand T) :: merged c (b :: r)

/-- The points of some pair are equal or opposite. -/
def pairMeets : ℕ → List PosStep → Prop
  | c, a :: b :: r =>
    if joins paired c a b then (b.operand T = a.operand T ∨ b.operand T = -a.operand T) ∨ pairMeets (c + 1) r
    else pairMeets c (b :: r)
  | _, _ => False

/-- An addition of the sum is exceptional. -/
def PairedExceptional (steps : List PosStep) : Prop :=
  pairMeets paired T 0 steps.reverse ∨
    ∃ a r, merged paired T 0 steps.reverse = a :: r ∧ hornerMeets ((2 : ℤ) ^ (a.1 - lowest r) • a.2) (gaps r)

variable {paired T} {steps : List PosStep}

private theorem down {m : ℕ} (h : m < steps.length) :
    (steps.take (m + 1)).reverse = steps.getD m default :: (steps.take m).reverse := by
  rw [List.take_add_one, List.reverse_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

private theorem head_pos (c : ℕ) (a : PosStep) (l : List PosStep) : ∃ U r, merged paired T c (a :: l) = (a.pos, U) :: r := by
  cases l with
  | nil => exact ⟨_, _, rfl⟩
  | cons b l => rw [merged]; split <;> exact ⟨_, _, rfl⟩

private theorem of_joins {c : ℕ} {a b : PosStep} (j : joins paired c a b = true) : paired = true ∧ b.pos = a.pos := by
  simp only [joins, Bool.and_eq_true, beq_iff_eq] at j
  exact ⟨j.1.1, j.1.2.symm⟩

private theorem pair_found : ∀ m ≤ steps.length, ∀ c, pairMeets paired T c (steps.take m).reverse →
    paired = true ∧ ExceptionalPair T steps
  | 0, _, _, h => nomatch h
  | 1, hm, _, h => by rw [down (by omega)] at h; exact nomatch h
  | k + 2, hm, c, h => by
    rw [down (by omega), down (by omega), pairMeets] at h
    split at h
    · rename_i j
      exact h.elim (fun e => ⟨(of_joins j).1, k, by omega, (of_joins j).2, e.elim .inl fun e => .inr (.inl e)⟩)
        (pair_found k (by omega) _)
    · rw [← down (by omega)] at h
      exact pair_found (k + 1) (by omega) _ h

private theorem walk (h : rising steps) : ∀ j < steps.length, ∀ c a r, merged paired T c (steps.take (j + 1)).reverse = a :: r →
    (j + 1 < steps.length ∧ (accBefore T steps j = a.2 ∨ accBefore T steps j = -a.2)) ∨
      hornerMeets ((2 : ℤ) ^ (a.1 - lowest r) • (accBefore T steps j + a.2)) (gaps r) →
    Exceptional T steps ∨ paired = true ∧ ExceptionalPair T steps := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj c a r e k
    have on : ∀ i < j, ∀ c' (B : A), B = accBefore T steps i → r = merged paired T c' (steps.take (i + 1)).reverse →
        hornerMeets B (gaps r) → Exceptional T steps ∨ paired = true ∧ ExceptionalPair T steps := fun i hi c' B eB er k => by
      obtain ⟨U, r', e'⟩ := head_pos (paired := paired) (T := T) c' (steps.getD i default) (steps.take i).reverse
      rw [← down (by omega)] at e'
      rw [er, e', gaps, hornerMeets, eB] at k
      exact ih i hi (by omega) c' _ r' e' (k.imp_left fun k => ⟨by omega, k⟩)
    have low : ∀ i < steps.length, ∀ c', lowest (merged paired T c' (steps.take (i + 1)).reverse) = (steps.getD i default).pos :=
      fun i hi c' => by
        obtain ⟨U, r', e'⟩ := head_pos (paired := paired) (T := T) c' (steps.getD i default) (steps.take i).reverse
        rw [down hi, e']; rfl
    rw [down hj] at e
    cases j with
    | zero =>
      cases e
      exact k.elim (fun k => .inl ⟨0, k.1, k.2⟩) nofun
    | succ j =>
      rw [down (by omega), merged] at e
      split at e
      · rename_i J
        obtain ⟨p, q⟩ := of_joins J
        cases e
        refine k.elim (fun k => .inr ⟨p, j, by omega, q, .inr (.inr (by simpa only [add_comm] using k.2))⟩) fun k => ?_
        cases j with
        | zero => exact nomatch k
        | succ i =>
          refine on i (by omega) _ _ ?_ rfl k
          dsimp only
          rw [low i (by omega), accBefore_succ T h (i := i) (by omega), accBefore_succ T h (i := i + 1) (by omega), stepGap, stepGap, q,
            Nat.sub_self, pow_zero, one_smul, add_assoc (accBefore T steps _)]
      · rw [← down (by omega)] at e
        cases e
        refine k.elim (fun k => .inl ⟨j + 1, k.1, k.2⟩) fun k => on j (by omega) _ _ ?_ rfl k
        dsimp only
        rw [low j (by omega), accBefore_succ T h (i := j) (by omega), stepGap]

/-- In terms of the list alone. -/
theorem PairedExceptional.plain (h : rising steps) (e : PairedExceptional paired T steps) :
    Exceptional T steps ∨ paired = true ∧ ExceptionalPair T steps := by
  rcases e with e | ⟨a, r, e, k⟩
  · exact .inr (pair_found _ le_rfl 0 (by rwa [List.take_length]))
  · cases hl : steps.length with
    | zero => rw [List.length_eq_zero_iff.1 hl] at e; cases e
    | succ n =>
      refine walk h n (by omega) 0 a r (by rwa [← hl, List.take_length]) (.inr ?_)
      rwa [show n = steps.length - 1 by omega, accBefore_last, zero_add]

theorem merged_congr {T' : ℕ → A} : ∀ c (l : List PosStep), (∀ s ∈ l, T s.table = T' s.table) →
    merged paired T c l = merged paired T' c l
  | _, [], _ => rfl
  | _, [a], h => by simp only [merged, PosStep.operand, h a (by simp)]
  | c, a :: b :: r, h => by
    rw [merged, merged]
    have ea : a.operand T = a.operand T' := by simp only [PosStep.operand, h a (by simp)]
    have eb : b.operand T = b.operand T' := by simp only [PosStep.operand, h b (by simp)]
    split
    · rw [merged_congr (c + 1) r fun s hs => h s (by simp [hs]), ea, eb]
    · rw [merged_congr c (b :: r) fun s hs => h s (List.mem_cons_of_mem _ hs), ea]

theorem pairMeets_congr {T' : ℕ → A} : ∀ c (l : List PosStep), (∀ s ∈ l, T s.table = T' s.table) →
    (pairMeets paired T c l ↔ pairMeets paired T' c l)
  | _, [], _ => Iff.rfl
  | _, [_], _ => Iff.rfl
  | c, a :: b :: r, h => by
    rw [pairMeets, pairMeets]
    have ea : a.operand T = a.operand T' := by simp only [PosStep.operand, h a (by simp)]
    have eb : b.operand T = b.operand T' := by simp only [PosStep.operand, h b (by simp)]
    split
    · rw [ea, eb, pairMeets_congr (c + 1) r fun s hs => h s (by simp [hs])]
    · exact pairMeets_congr c (b :: r) fun s hs => h s (List.mem_cons_of_mem _ hs)

theorem PairedExceptional.congr {T' : ℕ → A} (h : ∀ s ∈ steps.reverse, T s.table = T' s.table)
    (e : PairedExceptional paired T steps) : PairedExceptional paired T' steps := by
  rcases e with e | ⟨a, r, e, k⟩
  · exact .inl ((pairMeets_congr 0 _ h).1 e)
  · exact .inr ⟨a, r, (merged_congr 0 _ h).symm.trans e, k⟩

/-- No more points are copied than steps name a constant table. -/
theorem copies_le : ∀ (c : ℕ) (l : List PosStep), copies paired c l ≤ (l.map (·.table / 2)).sum
  | _, [] => le_rfl
  | _, [_] => le_rfl
  | c, a :: b :: r => by
    have i1 := copies_le (c + 1) r
    have i2 := copies_le c (b :: r)
    rw [copies]
    simp only [List.map_cons, List.sum_cons] at i2 ⊢
    split <;> omega

end Meets

theorem horner_x {s : Jac C.F} (h : JacX E P s) (n : ℕ) {l : List ((C.F × C.F) × Bool × ℕ)} {l' : List (C.Point × ℕ)}
    (hl : List.Forall₂ (fun e g => e.2.2 = g.2 ∧ ∃ T, IsAff T e.1.1 e.1.2 ∧ g.1 = signed e.2.1 T) l l')
    (hE : hornerMeets ((2 : ℤ) ^ n • P) l' → E) : (horner s n l).2.2 = 0 → E := by
  have h0 : StateX E ((2 : ℤ) ^ n • P) (doublings n (s, false)) := doublings_x (s := (s, false)) h n
  unfold horner
  generalize doublings n (s, false) = t at h0
  generalize (2 : ℤ) ^ n • P = A at h0 hE
  induction hl generalizing t A with
  | nil => exact h0.2
  | @cons a b _ _ hab _ ih =>
    obtain ⟨e, T, hT, g⟩ := hab
    exact ih _ _ (by simp only [← e, g]; exact step_x h0 hT _ _ fun c => hE (.inl (g ▸ c))) fun c => hE (.inr c)

variable {paired : Bool} {entry : ℕ → ℕ → C.F × C.F} {T : ℕ → C.Point}

theorem items_merged (c : ℕ) (l : List PosStep)
    (h : ∀ s ∈ l, IsAff ((2 * (s.index : ℤ) + 1) • T s.table) (point entry s).1 (point entry s).2)
    (hp : pairsOk paired entry c l) : List.Forall₂ NistP.Models.Vartime.P521Adx.Stands (items paired entry c l) (merged paired T c l) := by
  fun_induction items paired entry c l with
  | case1 => exact .nil
  | case2 c a => exact .cons ⟨rfl, _, h a (by simp), operand_eq a⟩ .nil
  | case3 c a b r j ih =>
    simp only [pairsOk, j, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hb : IsAff (signed (b.neg ^^ a.neg) ((2 * (b.index : ℤ) + 1) • T b.table)) (mate entry a b).1 (mate entry a b).2 := by
      unfold mate
      cases (b.neg ^^ a.neg)
      exacts [h b (by simp), (h b (by simp)).neg]
    rw [merged, ite_eq_left j]
    refine .cons ⟨rfl, _, chord_ok (h a (by simp)) hb (inv_mul_cancel₀ (sub_ne_zero.2 hp.1)), ?_⟩
      (ih (fun s hs => h s (by simp [hs])) hp.2)
    simp only [operand_eq]
    cases a.neg <;> cases b.neg <;> simp [signed, add_comm]
  | case4 c a b r j ih =>
    simp only [pairsOk, j] at hp
    rw [merged, ite_eq_right j]
    exact .cons ⟨rfl, _, h a (by simp), operand_eq a⟩ (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)) hp)

theorem pairs_fine (c : ℕ) (l : List PosStep)
    (h : ∀ s ∈ l, IsAff ((2 * (s.index : ℤ) + 1) • T s.table) (point entry s).1 (point entry s).2)
    (hp : ¬ pairMeets paired T c l) : pairsOk paired entry c l := by
  fun_induction items paired entry c l with
  | case1 => rfl
  | case2 => rfl
  | case3 c a b r j ih =>
    rw [pairMeets, ite_eq_left j, not_or] at hp
    simp only [pairsOk, j, ite_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun e => hp.1 ?_, ih (fun s hs => h s (by simp [hs])) hp.2⟩
    have := ((h b (by simp)).x_eq_iff (h a (by simp))).1 e
    simp only [operand_eq]
    revert this
    cases a.neg <;> cases b.neg <;> simp [signed, neg_eq_iff_eq_neg, or_comm]
  | case4 c a b r j ih =>
    rw [pairMeets, ite_eq_right j] at hp
    simp only [pairsOk, j]
    exact ih (fun s hs => h s (List.mem_cons_of_mem _ hs)) hp

theorem merged_weight (c : ℕ) (l : List PosStep) :
    ((merged paired T c l).map fun g => (2 : ℤ) ^ g.1 • g.2).sum = (l.map fun s => (2 : ℤ) ^ s.pos • s.operand T).sum := by
  fun_induction merged paired T c l with
  | case1 => rfl
  | case2 => rfl
  | case3 c a b r j ih => simp only [List.map_cons, List.sum_cons, zsmul_add, (of_joins j).2, add_assoc, ih]
  | case4 c a b r j ih => rw [List.map_cons, List.sum_cons, ih]; rfl

theorem merged_chain (c : ℕ) (l : List PosStep) (p : ℕ) (hs : List.IsChain (· ≥ ·) (p :: l.map (·.pos))) :
    List.IsChain (· ≥ ·) (p :: (merged paired T c l).map (·.1)) := by
  fun_induction merged paired T c l generalizing p with
  | case1 => exact .singleton _
  | case2 => exact hs
  | case3 c a b r j ih =>
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hs
    obtain ⟨h3, h4⟩ := List.isChain_cons_cons.1 h2
    exact .cons_cons h1 (ih a.pos ((of_joins j).2 ▸ h4))
  | case4 c a b r j ih =>
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hs
    exact .cons_cons h1 (ih a.pos h2)

/-- The points that the items name, and what it means that Horner's rule over them meets an exceptional addition. -/
theorem items_points {w : ℕ} {P₀ P₁ : C.Point} {sizes : List ℕ} (he : EntriesOk w P₀ P₁ sizes entry) {steps : List PosStep}
    (hs : ∀ s ∈ steps, s.index < sizes.getD s.table 0) {a l} (e : items paired entry 0 steps.reverse = a :: l)
    (hok : pairsOk paired entry 0 steps.reverse) :
    ∃ b l', merged paired (tables w P₀ P₁) 0 steps.reverse = b :: l' ∧ a.1 - lowest l = b.1 - lowest l' ∧
      Rep.jac b.2 a.2.1.1 (if a.2.2 then -a.2.1.2 else a.2.1.2) 1 ∧
      List.Forall₂ (fun e g => e.2.2 = g.2 ∧ ∃ Q, IsAff Q e.1.1 e.1.2 ∧ g.1 = signed e.2.1 Q)
        ((gaps l).map fun e => (e.1.1, e.1.2, e.2)) (gaps l') := by
  have f := items_merged (T := tables w P₀ P₁) 0 steps.reverse (fun s h => he _ _ (hs s (List.mem_reverse.1 h))) hok
  rw [e] at f
  obtain ⟨b, l', ⟨e1, Q, hQ, e2⟩, f', k⟩ := List.forall₂_cons_left_iff.1 f
  refine ⟨b, l', k, by rw [e1, (gaps_stand f').1], ?_, (gaps_stand f').2⟩
  rw [e2]
  cases a.2.2
  · exact ⟨_, _, hQ, one_ne_zero, by simp, by simp⟩
  · exact ⟨_, _, hQ.neg, one_ne_zero, by simp, by simp⟩

/-- STATUS: P-521, ADX design, variable time, with or without sums of pairs: from right tables the field-level model gives `Z = 0` only for
no steps, more than 176 steps, more than 70 copies of table entries, or at an addition of equal or opposite points. -/
theorem coreSum_zero {w : ℕ} {P₀ P₁ : C.Point} {sizes : List ℕ} (he : EntriesOk w P₀ P₁ sizes entry) {steps : List PosStep}
    (hs : ∀ s ∈ steps, s.index < sizes.getD s.table 0) (hz : (coreSum paired entry true steps).2.2 = 0) :
    steps = [] ∨ 176 < steps.length ∨ 70 < copies paired 0 steps.reverse ∨ PairedExceptional paired (tables w P₀ P₁) steps := by
  unfold coreSum at hz
  split at hz
  · rename_i e
    refine .inl (List.reverse_eq_nil_iff.1 ?_)
    generalize steps.reverse = l at e
    match l, e with
    | [], _ => rfl
    | [_], e => cases e
    | _ :: _ :: _, e => rw [items] at e; split at e <;> cases e
  rename_i a l e
  split at hz
  · rename_i h; exact .inr (h.imp_right .inl)
  refine .inr (.inr (.inr (Classical.byContradiction fun n => ?_)))
  have hok := pairs_fine (entry := entry) 0 steps.reverse (fun s h => he _ _ (hs s (List.mem_reverse.1 h))) fun c => n (.inl c)
  obtain ⟨b, l', k, g, j, f⟩ := items_points he hs e hok
  simp only [hok, Bool.and_self, ite_true] at hz
  exact horner_x (E := False) (P := b.2) ⟨fun _ => j, fun z => one_ne_zero z⟩ _ f (fun c => n (.inr ⟨b, l', k, g ▸ c⟩)) hz

/-- The last denominator of the table of eight is not zero. -/
theorem link_ne {x y : C.F} (hP : IsAff P x y) : ∀ i ≤ 7, (link x y i).getD 4 0 ≠ 0
  | 0, _ => right_ne_zero_of_mul (C.two_mul_y_ne_zero hP)
  | i + 1, hi => by
    have ih := link_ne hP i (by omega)
    obtain ⟨X, Y, D, F, z, e, hz, h⟩ := link_ok hP i
    simp only [e, List.getD_cons_zero, List.getD_cons_succ] at ih
    obtain ⟨⟨u, v, a, -, rfl, -⟩, u', v', b, -, rfl, -⟩ := h ih
    rw [hz, ← sub_mul]
    refine mul_ne_zero ih (mul_ne_zero (sub_ne_zero.2 fun c => ?_) (pow_ne_zero 2 ih))
    rcases (b.x_eq_iff a).1 c with c | c
    · rcases Nat.eq_zero_or_pos i with rfl | _
      · exact C.small_smul_ne hP.ne_zero (m := 1) (by omega) (by norm_num) (by rw [← sub_eq_zero.2 c]; module)
      · exact C.small_smul_ne hP.ne_zero (m := 2 * i - 1) (by omega) (by omega) (by rw [← sub_eq_zero.2 c.symm]; module)
    · exact C.small_smul_ne hP.ne_zero (m := 2 * i + 3) (by omega) (by omega) (by rw [← add_eq_zero_iff_eq_neg.2 c]; module)

end NistP.Models.Vartime.P521Adx
