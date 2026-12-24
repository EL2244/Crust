import Rust.Std.Spec
/-! # Lists of rising ranges -/
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Rust

/-- The places that ranges cover, in order. -/
abbrev places (R : List Span) : List ℕ := R.flatMap fun r => List.range' r.start.val (r.end.val - r.start.val)
/-- The ranges are not empty, and each ends before the next begins. -/
structure Apart (R : List Span) : Prop where
  ne : ∀ r ∈ R, r.start.val < r.end.val
  sep : R.Pairwise fun a b => a.end.val ≤ b.start.val
variable {R : List Span}

theorem mem_places {a : ℕ} : a ∈ places R ↔ ∃ r ∈ R, r.start.val ≤ a ∧ a < r.end.val := by
  simp only [List.mem_flatMap, List.mem_range'_1]
  exact exists_congr fun r => and_congr_right fun _ => by omega
theorem apart_of (ne : ∀ r ∈ R, r.start.val < r.end.val) (h : (places R).Pairwise (· < ·)) : Apart R := by
  refine ⟨ne, (List.pairwise_flatMap.1 h).2.imp_of_mem fun {a b} ha hb h => ?_⟩
  have := ne a ha; have := ne b hb
  have := h (a.end.val - 1) (by simp only [List.mem_range'_1]; omega) b.start.val (by simp only [List.mem_range'_1]; omega)
  omega
theorem Apart.tail {r} (h : Apart (r :: R)) : Apart R := ⟨fun x hx => h.ne x (by simp [hx]), h.sep.of_cons⟩
theorem Apart.head {r} (h : Apart (r :: R)) : ∀ x ∈ R, r.end.val ≤ x.start.val := (List.pairwise_cons.1 h.sep).1
theorem Apart.sublist {R'} (h : Apart R) (s : R'.Sublist R) : Apart R' := ⟨fun x hx => h.ne x (s.subset hx), h.sep.sublist s⟩
theorem Apart.at (h : Apart R) {i j : ℕ} (hij : i < j) (hj : j < R.length) : (R[i]'(by omega)).end.val ≤ R[j].start.val :=
  List.pairwise_iff_getElem.1 h.sep i j _ hj hij
theorem length_places : (places R).length = (R.map fun x => x.end.val - x.start.val).sum := by
  simp [List.length_flatMap]
theorem Apart.length_le (h : Apart R) : R.length ≤ (places R).length := by
  induction R with
  | nil => simp
  | cons r R ih => have := ih h.tail; have := h.ne r (by simp); simp only [List.flatMap_cons, List.length_append,
      List.length_range', List.length_cons]; simp only [places] at *; omega
/-- Ranges that lie apart between a and b cover at most b - a places. -/
theorem Apart.sum_le (h : Apart R) {a b : ℕ} (hab : a ≤ b) (hi : ∀ r ∈ R, a ≤ r.start.val ∧ r.end.val ≤ b) :
    a + (R.map fun x => x.end.val - x.start.val).sum ≤ b := by
  induction R generalizing a with
  | nil => simpa
  | cons r R ih =>
    have h1 := hi r (by simp); have h2 := h.ne r (by simp)
    have := ih h.tail (a := r.end.val) h1.2 fun x hx => ⟨h.head x hx, (hi x (by simp [hx])).2⟩
    simp only [List.map_cons, List.sum_cons]; omega

/-- The ranges that start below B come first. -/
theorem Apart.lt_count (h : Apart R) (B : ℕ) {i : ℕ} (hi : i < R.length) :
    i < R.countP (fun r => r.start.val < B) ↔ R[i].start.val < B := by
  induction R generalizing i with
  | nil => simp at hi
  | cons r R ih =>
    by_cases c : r.start.val < B
    · rw [List.countP_cons, if_pos (by simpa)]
      cases i with
      | zero => simpa
      | succ i => simpa using ih h.tail (by simpa using hi)
    · have none : R.countP (fun r => r.start.val < B) = 0 := List.countP_eq_zero.2 fun x hx => by
        have := h.head x hx; have := h.ne r (by simp); simp; omega
      rw [List.countP_cons, if_neg (by simpa using c), none]
      cases i with
      | zero => simpa using c
      | succ i =>
        have := h.head _ (List.getElem_mem (l := R) (n := i) (by simpa using hi)); have := h.ne r (by simp)
        simp; omega
theorem count_mono {A B : ℕ} (h : A ≤ B) :
    R.countP (fun r => r.start.val < A) ≤ R.countP (fun r => r.start.val < B) :=
  List.countP_mono_left fun _ _ => by simp; omega
theorem Apart.filter_eq (h : Apart R) {A B : ℕ} (p : Span → Bool) (hp : ∀ r ∈ R, p r ↔ A ≤ r.start.val ∧ r.start.val < B) :
    R.filter p = List.slice (R.countP fun r => r.start.val < A) (R.countP fun r => r.start.val < B) R := by
  induction R with
  | nil => simp [List.slice]
  | cons r R ih =>
    have ih := ih h.tail fun x hx => hp x (by simp [hx])
    have e := hp r (by simp); have ne := h.ne r (by simp)
    have none (C : ℕ) (c : C ≤ r.start.val) : R.countP (fun r => r.start.val < C) = 0 := List.countP_eq_zero.2 fun x hx => by
      have := h.head x hx; simp; omega
    simp only [List.slice, List.countP_cons, decide_eq_true_eq] at ih ⊢
    by_cases a : r.start.val < A
    · have np : ¬ p r = true := by rw [e]; omega
      rw [List.filter_cons_of_neg np, if_pos a, ih]
      by_cases b : r.start.val < B
      · rw [if_pos b]; simp
      · rw [if_neg b, none B (by omega)]; simp
    · rw [if_neg a]; rw [none A (by omega)] at ih ⊢
      by_cases b : r.start.val < B
      · rw [List.filter_cons_of_pos (e.2 ⟨by omega, b⟩), if_pos b, ih]; simp
      · rw [List.filter_cons_of_neg (by rw [e]; omega), if_neg b, ih, none B (by omega)]; simp

theorem idx_range {s n a : ℕ} (l : List ℕ) (h1 : s ≤ a) (h2 : a < s + n) : (List.range' s n ++ l).idxOf? a = some (a - s) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [List.range'_succ, List.cons_append, List.idxOf?_cons]
    by_cases e : s = a
    · simp [e]
    · rw [if_neg (by simpa), ih (by omega) (by omega)]; simp; omega
theorem idx_skip {s n a : ℕ} (l : List ℕ) (h : s + n ≤ a) : (List.range' s n ++ l).idxOf? a = (l.idxOf? a).map (· + n) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.cons_append, List.idxOf?_cons, if_neg (by simp; omega), ih (by omega)]
    cases l.idxOf? a <;> simp; omega
/-- The number of a covered place among all covered places. -/
theorem Apart.idx (h : Apart R) {k a : ℕ} (hk : k < R.length) (h1 : R[k].start.val ≤ a) (h2 : a < R[k].end.val) :
    (places R).idxOf? a = some (((R.take k).map fun x => x.end.val - x.start.val).sum + a - R[k].start.val) := by
  induction R generalizing k with
  | nil => simp at hk
  | cons r R ih =>
    rw [places, List.flatMap_cons]
    cases k with
    | zero => simp only [List.getElem_cons_zero] at h1 h2 ⊢; rw [idx_range _ h1 (by omega)]; simp
    | succ k =>
      simp only [List.getElem_cons_succ] at h1 h2 ⊢
      have hk' : k < R.length := by simpa using hk
      have := h.head _ (List.getElem_mem hk'); have := h.ne r (by simp)
      rw [idx_skip _ (by omega), ih h.tail hk' h1 h2]
      simp; omega

/-- The gaps before each range, from a on. -/
def gaps (a : ℕ) : List Span → List ℕ
  | [] => []
  | r :: R => List.range' a (r.start.val - a) ++ gaps r.end.val R
def lastEnd (a : ℕ) : List Span → ℕ
  | [] => a
  | r :: R => lastEnd r.end.val R
theorem gaps_snoc (a : ℕ) (r : Span) : gaps a (R ++ [r]) = gaps a R ++ List.range' (lastEnd a R) (r.start.val - lastEnd a R) ∧
    lastEnd a (R ++ [r]) = r.end.val := by
  induction R generalizing a with
  | nil => simp [gaps, lastEnd]
  | cons x R ih => simp [gaps, lastEnd, ih]
theorem range'_split {a m b : ℕ} (h1 : a ≤ m) (h2 : m ≤ b) :
    List.range' a (b - a) = List.range' a (m - a) ++ List.range' m (b - m) := by
  rw [show b - a = (m - a) + (b - m) by omega, ← List.range'_append_1, show a + (m - a) = m by omega]
/-- The gaps are the places between a and b that no range covers. -/
theorem Apart.gaps_eq (h : Apart R) {a b : ℕ} (hab : a ≤ b) (hi : ∀ r ∈ R, a ≤ r.start.val ∧ r.end.val ≤ b) :
    a ≤ lastEnd a R ∧ lastEnd a R ≤ b ∧ gaps a R ++ List.range' (lastEnd a R) (b - lastEnd a R) =
      (List.range' a (b - a)).filter (· ∉ places R) := by
  induction R generalizing a with
  | nil => simp [gaps, lastEnd, hab]
  | cons r R ih =>
    have h1 := hi r (by simp); have h2 := h.ne r (by simp)
    obtain ⟨i1, i2, i3⟩ := ih h.tail (a := r.end.val) h1.2 fun x hx => ⟨h.head x hx, (hi x (by simp [hx])).2⟩
    refine ⟨by simp only [lastEnd]; omega, i2, ?_⟩
    rw [gaps, lastEnd, List.append_assoc, i3, range'_split (b := b) h1.1 (by omega), range'_split (a := r.start.val) h2.le h1.2,
      List.filter_append, List.filter_append]
    congr 1
    · refine (List.filter_eq_self.2 fun x hx => ?_).symm
      simp only [List.mem_range'_1] at hx
      simp only [decide_eq_true_eq, mem_places, List.mem_cons]
      rintro ⟨y, rfl | hy, c⟩
      · omega
      · have := h.head y hy; omega
    · rw [(List.filter_eq_nil_iff (l := List.range' r.start.val _)).2, List.nil_append]
      · refine List.filter_congr fun x hx => ?_
        simp only [List.mem_range'_1] at hx
        simp only [mem_places, List.mem_cons, exists_eq_or_imp, decide_eq_decide]
        exact not_congr ⟨Or.inr, fun c => c.resolve_left (by omega)⟩
      · intro x hx
        simp only [List.mem_range'_1] at hx
        simp only [decide_eq_true_eq, mem_places, not_not]
        exact ⟨r, by simp, by omega⟩
end Refine.MoulinUnaided.Prog
