import MoulinProg.SBase
/-! Counts and ranges of places. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable {R : Par} {i : Place}

namespace Pl
theorem kind_iff (R : Par) : (kindOf R = 1 ↔ R.kind = .keygen) ∧ (kindOf R = 3 ↔ R.kind = .reshare) ∧ (kindOf R = 4 ↔ R.pk) ∧
    (kindOf R = 2 ↔ R.kind = .batch ∧ ¬ R.pk) ∧ (kindOf R % 2 = 0 ↔ R.kind = .batch) ∧ 1 ≤ kindOf R ∧ kindOf R ≤ 4 := by
  unfold kindOf Par.pk
  cases R.kind <;> simp
  split <;> simp [*]
theorem k_num (R : Par) : R.k = if kindOf R = 2 then 9 else if kindOf R = 4 then 10 else 15 := by
  have c := kind_iff R
  unfold Par.k Par.lens
  by_cases p : R.pk
  · rw [if_pos p, if_neg (fun e => (c.2.2.2.1.1 e).2 p), if_pos (c.2.2.1.2 p)]
  · rw [if_neg p]
    by_cases b : R.kind = .batch
    · rw [if_pos b, if_pos (c.2.2.2.1.2 ⟨b, p⟩)]; rfl
    · rw [if_neg b, if_neg (fun e => b (c.2.2.2.1.1 e).1), if_neg (fun e => p (c.2.2.1.1 e))]; rfl
theorem mem_take_iff {α : Type} [DecidableEq α] {l : List α} {a : α} (h : a ∈ l) (n : Nat) : a ∈ l.take n ↔ l.idxOf a < n := by
  induction l generalizing n with
  | nil => cases h
  | cons b l ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.take_succ_cons, List.mem_cons, List.idxOf_cons, ← Bool.cond_eq_ite]
      by_cases e : b = a
      · subst e; simp
      · have m : a ∈ l := (List.mem_cons.1 h).resolve_left fun x => e x.symm
        rw [show (b == a) = false from by simpa using e, cond_false, ih m]
        exact ⟨fun x => by rcases x with x | x; exact absurd x.symm e; omega, fun x => .inr (by omega)⟩
theorem length_sorted {l : List Place} (h : l.Pairwise (· < ·)) : l.length ≤ 256 := by
  have k : ∀ (l : List Place) a, l.Pairwise (· < ·) → (∀ x ∈ l, a ≤ x.val) → a ≤ 256 → l.length + a ≤ 256 := fun l => by
    induction l with
    | nil => intro a _ _ h; simpa using h
    | cons x l ih =>
      intro a h g _
      have := ih (x.val + 1) (List.pairwise_cons.1 h).2 (fun y hy => (List.pairwise_cons.1 h).1 y hy) x.isLt
      have := g x List.mem_cons_self
      rw [List.length_cons]; omega
  exact k l 0 h (fun _ _ => Nat.zero_le _) (by decide)
theorem nodup_sorted {l : List Place} (h : l.Pairwise (· < ·)) : l.Nodup := h.imp fun e => Fin.ne_of_lt e
theorem span_zero (R : Par) (n : Nat) : span R 0 n = R.places.take n := rfl
theorem span_S (R : Par) : span R 0 R.S.length = R.S := by simp [span, Par.places]
theorem span_N (R : Par) : span R R.S.length R.N.length = R.N := by simp [span, Par.places]
theorem span_all (R : Par) : span R 0 (R.S.length + R.N.length) = R.places := by
  rw [span_zero]; exact List.take_of_length_le (by simp [Par.places])
theorem length_places (R : Par) : R.places.length = R.S.length + R.N.length := by simp [Par.places]
theorem length_span {a n : Nat} (h : a + n ≤ R.places.length) : (span R a n).length = n := by simp [span]; omega
theorem mem_S (h : i ∈ R.places) : i ∈ R.S ↔ R.places.idxOf i < R.S.length := by
  rw [← mem_take_iff h, ← span_zero, span_S]
theorem D_eq (ok : R.Ok) : R.D.length = (if R.kind = .reshare then R.S.length else 2 * R.f + 1) ∧ R.D.length ≤ R.S.length ∧
    R.D = span R 0 R.D.length := by
  have := ok.S_len
  unfold Par.D
  split
  · exact ⟨rfl, Nat.le_refl _, (span_S R).symm⟩
  · have e : (R.S.take (2 * R.f + 1)).length = 2 * R.f + 1 := by rw [List.length_take]; omega
    refine ⟨e, by omega, ?_⟩
    rw [e, span_zero, Par.places, List.take_append_of_le_length this]
theorem mem_D (h : i ∈ R.places) (ok : R.Ok) : i ∈ R.D ↔ R.places.idxOf i < R.D.length := by
  rw [← mem_take_iff h, ← span_zero, ← (D_eq ok).2.2]
theorem mem_span (h : i ∈ R.places) (nd : R.places.Nodup) (a n : Nat) :
    i ∈ span R a n ↔ a ≤ R.places.idxOf i ∧ R.places.idxOf i < a + n := by
  have e : R.places.take (a + n) = R.places.take a ++ span R a n := by rw [span, List.take_add]
  have s : (R.places.take a ++ span R a n).Nodup := e ▸ nd.sublist (List.take_sublist _ _)
  have p := mem_take_iff h (a + n)
  have q := mem_take_iff h a
  rw [e, List.mem_append] at p
  refine ⟨fun m => ⟨Nat.le_of_not_lt fun c => ?_, p.1 (.inr m)⟩, fun m => (p.2 m.2).resolve_left fun c => by have := q.1 c; omega⟩
  exact (List.nodup_append.1 s).2.2 i (q.2 c) i m rfl
theorem length_others (h : i ∈ R.places) (hs : R.places.Pairwise (· < ·)) {a n : Nat} (ha : a + n ≤ R.places.length) :
    ((span R a n).filter (· ≠ i)).length = n - bit (a ≤ R.places.idxOf i ∧ R.places.idxOf i < a + n) ∧
      ((span R a n).filter (· ≠ i)).length ≤ 255 := by
  have nd := nodup_sorted hs
  have sub : (span R a n).Sublist R.places := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have l := length_span ha
  have b1 := length_filter_ne nd h
  have b2 := length_sorted hs
  have b3 := (sub.filter (· ≠ i)).length_le
  refine ⟨?_, by omega⟩
  by_cases m : i ∈ span R a n
  · have := length_filter_ne (nd.sublist sub) m
    rw [bit_pos ((mem_span h nd a n).1 m)]; omega
  · rw [bit_neg fun c => m ((mem_span h nd a n).2 c), List.filter_eq_self.2 fun x hx => by simpa using fun (e : x = i) => m (e ▸ hx)]; omega
theorem nPairs_eq (ok : R.Ok) (b : R.kind = .batch) : nPairs R = (if kindOf R = 2 then 2 * R.K else if 16 < R.K then R.K + R.K / 4 else R.K + 4) ∧
    R.K ≤ 32 := by
  have c := kind_iff R
  have k := ok.K_ok b
  refine ⟨?_, by omega⟩
  unfold nPairs
  by_cases p : R.pk
  · have q := ok.P_ok p
    rw [if_pos p, if_neg (fun e => (c.2.2.2.1.1 e).2 p), Par.task, dif_pos ⟨ok.f_pos, q.1, q.2.1, ok.S_len, by omega⟩]
    simp only [Index.Task.Kc, Index.Task.Ka, Index.Task.K]
    split <;> omega
  · rw [if_neg p, if_pos (c.2.2.2.1.2 ⟨b, p⟩)]

theorem listed_eq (U : Setup) (t : E2E.Head) (round : Nat) : RO.listed U t round = span (U.par t) 0
    (if kindOf (U.par t) % 2 = 0 ∧ (U.par t).k + 8 < round then (U.par t).S.length else (U.par t).S.length + (U.par t).N.length) := by
  have c : kindOf (U.par t) % 2 = 0 ↔ t.kind = .batch := (kind_iff (U.par t)).2.2.2.2.1
  unfold RO.listed
  simp only [c]
  split
  · exact (span_S _).symm
  · exact (span_all _).symm
end Pl
end Threshold.JPf
