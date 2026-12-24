import NistP.Small.Extra.Stage
/-! # A false claim passes fastp_check_claims for at most one in 2^128 of all random bytes -/
namespace NistP.Small.Extra
open Classical Finset NistP.SmallBase Expect Expect.Batch
variable {C : Curve} {K : Consts}

/-- The claims, each with the 16 bytes of its random number -/
def drawn (l : List Bytes) (r : Fin l.length → Fin (2 ^ 128)) : List (Bytes × Bytes) := List.ofFn fun i => (l[i], beBytes 16 (r i))

/-- The group of claim j depends on the number of claims alone. -/
theorem group_of {α : Type} : ∀ n j, j < n → ∃ s t, s ≤ j ∧ j < s + t ∧ s + t ≤ n ∧ ∀ l : List α, l.length = n → (l.drop s).take t ∈ groups l := fun n => by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro j hj
  have f := firstGroup_fits (show 0 < n by omega)
  have e (l : List α) (h : l.length = n) : groups l = l.take (firstGroup n) :: groups (l.drop (firstGroup n)) := by rw [groups, dif_neg (by rintro rfl; simp at h; omega), h]
  by_cases c : j < firstGroup n
  · exact ⟨0, firstGroup n, by omega, by omega, by omega, fun l h => by rw [e l h]; exact List.mem_cons_self⟩
  obtain ⟨s, t, a, b, d, m⟩ := ih (n - firstGroup n) (by omega) (j - firstGroup n) (by omega)
  exact ⟨firstGroup n + s, t, by omega, by omega, by omega, fun l h => by
    rw [e l h]; exact List.mem_cons_of_mem _ (by simpa using m (l.drop (firstGroup n)) (by simp [h]))⟩

/-- The point with these coordinates, if there is one -/
noncomputable def named (C : Curve) (x y : Bytes) : C.Point := if h : ∃ P, Names C x y P then h.choose else 0
theorem named_eq {x y : Bytes} {P : C.Point} (h : Names C x y P) : named C x y = P := by
  rw [named, dif_pos ⟨P, h⟩]; exact (Exists.choose_spec (⟨P, h⟩ : ∃ P, Names C x y P)).2.2.point_eq h.2.2
noncomputable def lack (C : Curve) (x : Bytes) : C.Point :=
  (beNat (part C.bytes x 4) : C.S) • C.G - (beNat (part C.bytes x 5) : C.S) • named C (part C.bytes x 0) (part C.bytes x 1) - named C (part C.bytes x 2) (part C.bytes x 3)

/-- The equation, without the case -/
theorem Passes.sum {g : List (Bytes × Bytes)} (h : Passes C K g) : (∀ i < g.length, lack C (g.getD i default).1 = 0 → Holds C (g.getD i default).1) ∧
    ∑ i ∈ range g.length, weightAt 0 (2 * strip K) (beNat (g.getD i default).2) • lack C (g.getD i default).1 = 0 := by
  obtain ⟨c, so, A, B, f, s⟩ := h
  rw [← so.count]
  have src (i q) (hi : i < c.count) (hq : q < 6) : numberOf C g ((c.source i q - 2000) / 6) ((c.source i q - 2000) % 6) = numberOf C g i q ∧
      (q = 0 ∨ q = 2 → c.source i q + 1 = c.source i (q + 1)) := by
    simp only [Case.source, if_pos hi]
    refine ⟨?_, by rintro (rfl | rfl) <;> rfl⟩
    split <;> rename_i h2
    · rw [← so.same i hi q h2]; exact congrArg₂ (numberOf C g) (by omega) (by omega)
    · exact congrArg₂ (numberOf C g) (by omega) (by omega)
  have n (i) (hi : i < c.count) : Names C (numberOf C g i 0) (numberOf C g i 1) (A i) ∧ Names C (numberOf C g i 2) (numberOf C g i 3) (B i) ∧ beNat (numberOf C g i 4) < C.n ∧ beNat (numberOf C g i 5) < C.n := by
    simpa only [Batch.Formed, Batch.At, Names, (src i 0 hi (by decide)).2 (.inl rfl), (src i 2 hi (by decide)).2 (.inr rfl), Nat.reduceAdd, (src i _ hi (show 0 < 6 by decide)).1, (src i _ hi (show 1 < 6 by decide)).1,
      (src i _ hi (show 2 < 6 by decide)).1, (src i _ hi (show 3 < 6 by decide)).1, (src i _ hi (show 4 < 6 by decide)).1, (src i _ hi (show 5 < 6 by decide)).1] using f i hi
  have d (i) (hi : i < c.count) : lack C (g.getD i default).1 = (beNat (numberOf C g i 4) : C.S) • C.G - (beNat (numberOf C g i 5) : C.S) • A i - B i := by
    rw [← named_eq (n i hi).1, ← named_eq (n i hi).2.1]; rfl
  refine ⟨fun i hi z => ⟨_, _, (n i hi).1, (n i hi).2.1, (n i hi).2.2.1, (n i hi).2.2.2, ?_⟩, Eq.trans (sum_congr rfl fun i hi => ?_) s⟩
  · rw [d i hi, sub_sub, sub_eq_zero, add_comm] at z; exact z
  · have hi := mem_range.1 hi
    simp only [d i hi, Batch.defect, (src i 4 hi (by decide)).1, (src i 5 hi (by decide)).1]

/-- STATUS: if a claim is not true, the verdict allows the status 0 for at most one in 2^128 of all choices of the random bytes. -/
theorem verdict_rare {l : List Bytes} (bad : ∃ x ∈ l, ¬ Holds C x) :
    Vartime.share (fun r : Fin l.length → Fin (2 ^ 128) => Verdict (Holds C) (Passes C K) (groups (drawn l r)) 0) ≤ 1 / 2 ^ 128 := by
  obtain ⟨x, hx, bad⟩ := bad
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨s, t, a, b, le, m⟩ := group_of (α := Bytes × Bytes) _ j hj
  have len (r) : (((drawn l r).drop s).take t).length = t := by simp [drawn]; omega
  have at' (r i) (hi : i < t) : (((drawn l r).drop s).take t).getD i default = (l[s + i], beBytes 16 (r ⟨s + i, by omega⟩)) := by
    rw [List.getD_eq_getElem _ _ ((len r).symm ▸ hi)]; simp [drawn]
  have passes (r) (v : Verdict (Holds C) (Passes C K) (groups (drawn l r)) 0) : Passes C K (((drawn l r).drop s).take t) :=
    (v.2.2 rfl _ (m _ (by simp [drawn]))).resolve_right fun all => bad <| by
      have := all _ (List.getElem_mem (show j - s < _ by rw [len]; omega))
      rw [← List.getD_eq_getElem _ default, at' r _ (by omega)] at this
      simpa only [show s + (j - s) = j by omega] using this
  by_cases some : ∃ r, Verdict (Holds C) (Passes C K) (groups (drawn l r)) 0; swap
  · rw [Vartime.share, filter_eq_empty_iff.2 fun r _ v => some ⟨r, v⟩]; simp
  obtain ⟨r₀, v₀⟩ := some
  have ne : lack C l[j] ≠ 0 := fun z => bad <| by
    have := (passes r₀ v₀).sum.1 (j - s) (by rw [len]; omega)
    rw [at' r₀ _ (by omega)] at this
    simp only [show s + (j - s) = j by omega] at this
    exact this z
  refine le_trans ?_ (weightAt_sound («D» := fun i : Fin l.length => if s ≤ i ∧ i < s + t then lack C l[i] else 0) (j := ⟨j, hj⟩) (by rw [if_pos ⟨a, b⟩]; exact ne) (fun _ => 0) fun _ => 2 * strip K)
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun r hr => ?_)) (Nat.cast_nonneg _)
  have e := (passes r (mem_filter.1 hr).2).sum.2
  rw [len] at e
  simp only [mem_filter, mem_univ, true_and]
  refine Eq.trans ?_ e
  simp only [smul_ite, zsmul_zero]
  rw [← sum_filter]
  refine sum_bij' (fun i _ => i - s) (fun i hi => ⟨s + i, by have := mem_range.1 hi; omega⟩) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => by simp) fun i hi => ?_
  · have := (mem_filter.1 hi).2; exact mem_range.2 (by omega)
  · have := mem_range.1 hi; exact mem_filter.2 ⟨mem_univ _, by dsimp only; omega⟩
  · have := (mem_filter.1 hi).2; exact Fin.ext (by dsimp only; omega)
  · have := (mem_filter.1 hi).2
    rw [at' r _ (by omega)]
    simp only [show s + (i - s) = i by omega, Fin.eta, Fin.getElem_fin]
    rw [beNat_beBytes (r i).2]

end NistP.Small.Extra
