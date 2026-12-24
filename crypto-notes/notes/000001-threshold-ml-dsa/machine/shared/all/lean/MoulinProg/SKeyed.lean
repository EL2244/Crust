import MoulinProg.SBase
import MoulinProg.SStartCode
/-! The places toward which new keys are made. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
variable {R : Par} {i : Place}

theorem rising_le : ∀ (l : List Place) (b : Nat), b ≤ 256 → l.Pairwise (· < ·) → (∀ x ∈ l, b ≤ x.val) → l.length + b ≤ 256
  | [], _, h, _, _ => by simpa using h
  | a :: l, b, _, hp, hb => by
    have h1 := hb a (List.mem_cons_self ..)
    have h2 := a.isLt
    have := rising_le l (a.val + 1) (by omega) (List.pairwise_cons.1 hp).2 fun x hx => (List.pairwise_cons.1 hp).1 x hx
    simp only [List.length_cons]; omega
theorem places_le (hs : R.places.Pairwise (· < ·)) : R.places.length ≤ 256 :=
  rising_le _ 0 (by decide) hs fun _ _ => Nat.zero_le _
theorem places_nodup (hs : R.places.Pairwise (· < ·)) : R.places.Nodup := hs.imp fun h => Fin.ne_of_lt h
theorem mem_span {a n : Nat} {j : Place} : j ∈ span R a n ↔ ∃ k, a ≤ k ∧ k < a + n ∧ R.places[k]? = some j := by
  rw [span, List.mem_iff_getElem?]
  constructor
  · rintro ⟨k, hk⟩
    rw [List.getElem?_take] at hk
    split at hk
    · rw [List.getElem?_drop] at hk; exact ⟨a + k, by omega, by omega, hk⟩
    · cases hk
  · rintro ⟨k, h1, h2, hk⟩
    exact ⟨k - a, by rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop, show a + (k - a) = k by omega, hk]⟩
theorem me_span (hs : R.places.Pairwise (· < ·)) (hi : i ∈ R.places) {a n : Nat} :
    i ∈ span R a n ↔ a ≤ R.places.idxOf i ∧ R.places.idxOf i < a + n := by
  have hl := List.idxOf_lt_length_of_mem hi
  have e : R.places[R.places.idxOf i]? = some i := by rw [List.getElem?_eq_getElem hl, List.getElem_idxOf]
  rw [mem_span]
  refine ⟨fun ⟨k, h1, h2, hk⟩ => ?_, fun ⟨h1, h2⟩ => ⟨_, h1, h2, e⟩⟩
  have := (List.getElem?_inj hl (places_nodup hs)).1 (e.trans hk.symm)
  omega
theorem filter_self {l : List Place} (h : i ∉ l) : l.filter (· ≠ i) = l :=
  List.filter_eq_self.2 fun x hx => decide_eq_true (show x ≠ i from fun e => h (e ▸ hx))
theorem span_count (hs : R.places.Pairwise (· < ·)) (hi : i ∈ R.places) {a n : Nat} (h : a + n ≤ R.places.length) :
    ((span R a n).filter (· ≠ i)).length + bit (a ≤ R.places.idxOf i ∧ R.places.idxOf i < a + n) = n := by
  have l : (span R a n).length = n := by rw [span, List.length_take, List.length_drop]; omega
  by_cases c : i ∈ span R a n
  · rw [bit_pos ((me_span hs hi).1 c), MM.length_filter_ne (S := span R a n) (((places_nodup hs).sublist (List.drop_sublist ..)).sublist (List.take_sublist ..)) c, l]
  · rw [bit_neg fun x => c ((me_span hs hi).2 x), filter_self c, l, Nat.add_zero]
theorem span_S : span R 0 R.S.length = R.S := by rw [span, List.drop_zero, Par.places, List.take_left]
theorem span_N : span R R.S.length R.N.length = R.N := by rw [span, Par.places, List.drop_left, List.take_length]
theorem span_all : span R 0 (R.S.length + R.N.length) = R.places := by
  rw [span, List.drop_zero, List.take_of_length_le (by simp [Par.places])]
theorem length_places : R.places.length = R.S.length + R.N.length := by simp [Par.places]
theorem inS_iff (hs : R.places.Pairwise (· < ·)) (hi : i ∈ R.places) : i ∈ R.S ↔ R.places.idxOf i < R.S.length := by
  have := me_span (a := 0) (n := R.S.length) hs hi
  rw [span_S] at this
  rw [this]; omega
theorem kindOf_cases (R : Par) : (kindOf R = 1 ∧ R.kind = .keygen) ∨ (kindOf R = 3 ∧ R.kind = .reshare) ∨
    ((kindOf R = 2 ∨ kindOf R = 4) ∧ R.kind = .batch) := by
  unfold kindOf
  cases R.kind
  · exact .inl ⟨rfl, rfl⟩
  · refine .inr (.inr ⟨?_, rfl⟩)
    dsimp only; split
    · exact .inl rfl
    · exact .inr rfl
  · exact .inr (.inl ⟨rfl, rfl⟩)
theorem keyed_ok (hs : R.places.Pairwise (· < ·)) (hi : i ∈ R.places) {a n p : Nat} (hp : p = R.places.idxOf i) (h : a + n ≤ R.places.length)
    (e : keyPlaces R i = (span R a n).filter (· ≠ i)) :
    a + n ≤ R.places.length ∧ keyPlaces R i = (span R a n).filter (· ≠ i) ∧ (keyPlaces R i).length + bit (a ≤ p ∧ p < a + n) = n :=
  ⟨h, e, by rw [e, hp]; exact span_count hs hi h⟩
theorem j_keyed.spec (ft hd : Vec) (ht : ft.size = 2) (h : Params R i hd) (ok : R.Ok) (hs : R.places.Pairwise (· < ·)) :
    j_keyed.Does O [] [ft, hd] fun _ out => (out 0).size = 2 ∧ rd (out 0) 0 + rd (out 0) 1 ≤ R.places.length ∧
      keyPlaces R i = (span R (rd (out 0) 0) (rd (out 0) 1)).filter (· ≠ i) ∧
      (keyPlaces R i).length + bit (rd (out 0) 0 ≤ rd hd 10 ∧ rd hd 10 < rd (out 0) 0 + rd (out 0) 1) = rd (out 0) 1 := by
  have sz := h.size
  have bh := h.bnd
  obtain ⟨p1, -, -, -, -, -, p7, p8, p10⟩ := h.par
  have lp := length_places (R := R)
  have kc := kindOf_cases R
  have ins := inS_iff hs h.me
  vc_start
  vc
  all_goals simp only [rd_wr, size_wr, ht]
  all_goals simp only [p7, p8, true_and, Nat.reduceEqDiff, Nat.reduceLT, and_true, and_self, if_true, if_false, false_and, ↓reduceIte]
  · refine keyed_ok hs h.me p10 (by omega) ?_
    have k : R.kind = .keygen := by rcases kc with a | a | a <;> first | exact a.2 | omega
    rw [span_S, keyPlaces, k]
  · refine keyed_ok hs h.me p10 (by omega) ?_
    have k : R.kind = .reshare := by rcases kc with a | a | a <;> first | exact a.2 | omega
    have m : i ∈ R.S := ins.2 (by omega)
    have n : i ∉ span R R.S.length R.N.length := fun x => by have := (me_span hs h.me).1 x; omega
    rw [filter_self n, span_N, keyPlaces, k]
    exact if_pos m
  · refine keyed_ok hs h.me p10 (by omega) ?_
    have k : R.kind = .reshare := by rcases kc with a | a | a <;> first | exact a.2 | omega
    rw [span_all, keyPlaces, k]
    exact if_neg fun m => by have := ins.1 m; omega
  · refine keyed_ok hs h.me p10 (by omega) ?_
    have k : R.kind = .batch := by rcases kc with a | a | a <;> first | exact a.2 | omega
    rw [keyPlaces, k]; rfl
end Threshold.JPf
