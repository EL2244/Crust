import Rime.Mldsa87.Proof.HashBytes.StreamSpec
noncomputable section
namespace Rime.Mldsa87.Streamed
open Finset Function Shared.Games Common
def forth (y : ℕ → SignType) (e : ℕ) (x : ℕ × Bool) : ℕ → SignType :=
  update (update y (1712 + e) (y x.1)) x.1 (if x.2 then -1 else 1)
def state (q : ℕ → ℕ × Bool) : ℕ → ℕ → SignType
  | 0 => fun _ => 0
  | n + 1 => forth (state q n) n (q n)
def marked (n : ℕ) (y : ℕ → SignType) : List ℕ := (List.range n).filter (y · ≠ 0)
variable {q q' : ℕ → ℕ × Bool} {y y' : ℕ → SignType} {r r' : ℕ → ℕ} {n : ℕ}
theorem mem_marked {p : ℕ} : p ∈ marked n y ↔ p < n ∧ y p ≠ 0 := by simp [marked]
theorem marked_nodup : (marked n y).Nodup := List.nodup_range.filter _
theorem marked_congr (h : ∀ p < n, y p = y' p) : marked n y = marked n y' :=
  List.filter_congr fun p hp => by rw [h p (List.mem_range.1 hp)]
theorem marked_card : (marked n y).length = #{p ∈ range n | y p ≠ 0} := by
  rw [← List.toFinset_card_of_nodup marked_nodup]; congr 1; ext p; simp [mem_marked]
theorem state_congr (h : ∀ e < n, q e = q' e) : state q n = state q' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [state, state, ih fun e he => h e (by omega), h n (by omega)]
theorem sign_ne (b : Bool) : (if b then -1 else 1 : SignType) ≠ 0 := by cases b <;> decide
theorem forth_at (x : ℕ × Bool) (p : ℕ) : forth y n x p =
    if p = x.1 then (if x.2 then -1 else 1) else if p = 1712 + n then y x.1 else y p := by
  simp only [forth, update_apply]
theorem marked_forth {x : ℕ × Bool} (z : y (1712 + n) = 0) (hx : x.1 ≤ 1712 + n) :
    (marked (1713 + n) (forth y n x)).length = (marked (1712 + n) y).length + 1 := by
  rw [marked_card, marked_card]
  by_cases c : y x.1 = 0
  · rw [← card_insert_of_notMem (a := x.1) (by simp [c])]
    congr 1; ext p
    simp only [mem_filter, mem_range, mem_insert, forth_at]
    by_cases a : p = x.1
    · simp only [a, if_true, true_or, iff_true]; exact ⟨by omega, sign_ne _⟩
    · by_cases b : p = 1712 + n
      · simp [b, c, b ▸ a]
      · simp only [a, b, if_false, false_or]; exact and_congr_left fun _ => by omega
  · have l : x.1 ≠ 1712 + n := fun e => c (e ▸ z)
    rw [← card_insert_of_notMem (a := 1712 + n) (by simp)]
    congr 1; ext p
    simp only [mem_filter, mem_range, mem_insert, forth_at]
    by_cases a : p = x.1
    · simp only [a, if_true, l, false_or]; exact ⟨fun _ => ⟨by omega, c⟩, fun _ => ⟨by omega, sign_ne _⟩⟩
    · by_cases b : p = 1712 + n
      · simp [b, c, l.symm]
      · simp only [a, b, if_false, false_or]; exact and_congr_left fun _ => by omega
def Ranged (q : ℕ → ℕ × Bool) (n : ℕ) : Prop := ∀ e < n, (q e).1 ≤ 1712 + e
theorem state_facts (h : Ranged q n) : (∀ p, 1712 + n ≤ p → state q n p = 0) ∧ (marked (1712 + n) (state q n)).length = n := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, by simp [marked, state]⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih fun e he => h e (by omega)
    have := h n (by omega)
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [state, forth_at, if_neg (by omega), if_neg (by omega)]; exact a p (by omega)
    · rw [show 1712 + (n + 1) = 1713 + n by omega, state, marked_forth (a _ le_rfl) this, b]

def back (r : ℕ → ℕ) (n : ℕ) (y : ℕ → SignType) (e : ℕ) : ℕ × Bool := (undo r n y).getD e (0, false)
theorem undo_length : (undo r n y).length = n := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => simp [undo, ih]
def last (r : ℕ → ℕ) (n : ℕ) (y : ℕ → SignType) : ℕ := (marked (1713 + n) y).getD (r n) 0
def before (r : ℕ → ℕ) (n : ℕ) (y : ℕ → SignType) : ℕ → SignType := update y (last r n y) (y (1712 + n))
theorem back_lt {e : ℕ} (h : e < n) : back r (n + 1) y e = back r n (before r n y) e :=
  List.getD_append _ _ _ _ (undo_length.symm ▸ h)
theorem back_top : back r (n + 1) y n = (last r n y, decide (y (last r n y) = -1)) := by
  refine (List.getD_append_right _ _ _ _ undo_length.le).trans ?_
  rw [undo_length, Nat.sub_self]; rfl
theorem last_facts (w : (marked (1713 + n) y).length = n + 1) (h : r n ≤ n) : last r n y ≤ 1712 + n ∧ y (last r n y) ≠ 0 := by
  have m : last r n y ∈ marked (1713 + n) y := by
    rw [last, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  exact ⟨by have := (mem_marked.1 m).1; omega, (mem_marked.1 m).2⟩
theorem forth_before (w : (marked (1713 + n) y).length = n + 1) (h : r n ≤ n) (e : ∀ p < 1712 + n, y' p = before r n y p) :
    ∀ p < 1713 + n, forth y' n (last r n y, decide (y (last r n y) = -1)) p = y p := by
  obtain ⟨a, b⟩ := last_facts w h
  intro p hp
  rw [forth_at]
  dsimp only
  split_ifs with c d f
  · rw [c, of_decide_eq_true d]
  · rw [c]; revert b d; cases y (last r n y) <;> simp
  · rw [e _ (by omega), before, update_self, f]
  · rw [e _ (by omega), before, update_of_ne c]
theorem before_weight (w : (marked (1713 + n) y).length = n + 1) (h : r n ≤ n) : (marked (1712 + n) (before r n y)).length = n := by
  have e : ∀ p < 1712 + n, update (before r n y) (1712 + n) 0 p = before r n y p := fun p hp => update_of_ne (by omega) ..
  have := marked_forth (x := (last r n y, decide (y (last r n y) = -1))) (update_self (1712 + n) 0 (before r n y)) (last_facts w h).1
  rw [marked_congr (forth_before w h e), w, marked_congr e] at this
  omega
theorem state_back (w : (marked (1712 + n) y).length = n) (h : ∀ e < n, r e ≤ e) :
    Ranged (back r n y) n ∧ ∀ p < 1712 + n, state (back r n y) n p = y p := by
  induction n generalizing y with
  | zero =>
    refine ⟨nofun, fun p hp => ?_⟩
    by_contra c
    have := List.length_pos_of_mem (mem_marked.2 ⟨hp, fun e => c e.symm⟩)
    omega
  | succ n ih =>
    rw [show 1712 + (n + 1) = 1713 + n by omega] at w ⊢
    obtain ⟨a, b⟩ := ih (before_weight w (h n (by omega))) fun e he => h e (by omega)
    refine ⟨fun e he => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 he with l | rfl
      · rw [back_lt l]; exact a e l
      · rw [back_top]; exact (last_facts w (h e he)).1
    · rw [state, back_top, state_congr fun e he => back_lt he]
      exact forth_before w (h n (by omega)) b
theorem rank_unique (w : (marked (1712 + n) y).length = n) (h : ∀ e < n, r e ≤ e) (h' : ∀ e < n, r' e ≤ e)
    (e : ∀ i < n, back r n y i = back r' n y i) : ∀ i < n, r i = r' i := by
  induction n generalizing y with
  | zero => nofun
  | succ n ih =>
    rw [show 1712 + (n + 1) = 1713 + n by omega] at w
    have a := h n (by omega); have a' := h' n (by omega)
    have t : last r n y = last r' n y := by have := e n (by omega); rw [back_top, back_top] at this; exact congrArg Prod.fst this
    have u : r n = r' n := by
      rw [last, last, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at t
      exact (marked_nodup.getElem_inj_iff).1 t
    have := ih (before_weight w a) (fun i hi => h i (by omega)) (fun i hi => h' i (by omega)) fun i hi => by
      have := e i (by omega)
      rwa [back_lt hi, back_lt hi, before, before, ← t] at this
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with l | rfl
    exacts [this i l, u]
theorem undo_congr (h : ∀ e < n, r e = r' e) : undo r n y = undo r' n y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => simp only [undo, h n (by omega), ih fun e he => h e (by omega)]
theorem rank_exists (h : Ranged q n) : ∃ r : ℕ → ℕ, (∀ e < n, r e ≤ e) ∧
    ∀ y, (∀ p < 1712 + n, y p = state q n p) → ∀ e < n, back r n y e = q e := by
  induction n with
  | zero => exact ⟨0, nofun, fun _ _ => nofun⟩
  | succ n ih =>
    obtain ⟨r, a, b⟩ := ih fun e he => h e (by omega)
    have j := h n (by omega)
    have w := (state_facts h).2
    rw [show 1712 + (n + 1) = 1713 + n by omega] at w ⊢
    have s : state q (n + 1) (q n).1 = if (q n).2 then -1 else 1 := by rw [state, forth_at, if_pos rfl]
    have m : (q n).1 ∈ marked (1713 + n) (state q (n + 1)) := mem_marked.2 ⟨by omega, s ▸ sign_ne _⟩
    have i := List.idxOf_lt_length_iff.2 m
    refine ⟨update r n ((marked (1713 + n) (state q (n + 1))).idxOf (q n).1), fun e he => ?_, fun y hy e he => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 he with l | rfl
      · rw [update_of_ne l.ne]; exact a e l
      · rw [update_self]; omega
    · have t : last (update r n ((marked (1713 + n) (state q (n + 1))).idxOf (q n).1)) n y = (q n).1 := by
        rw [last, update_self, marked_congr hy, List.getD_eq_getElem _ _ i, List.getElem_idxOf]
      rcases Nat.lt_succ_iff_lt_or_eq.1 he with l | rfl
      · rw [back_lt l, back, undo_congr (r' := r) fun x hx => update_of_ne hx.ne ..]
        refine b _ (fun p hp => ?_) e l
        rw [before, t, update_apply, hy _ (by omega), hy _ (by omega), state, forth_at, forth_at]
        split_ifs <;> first | omega | rfl | simp_all
      · rw [back_top, t, hy _ (by omega), s]
        exact Prod.ext rfl (by cases (q e).2 <;> rfl)
end Rime.Mldsa87.Streamed
