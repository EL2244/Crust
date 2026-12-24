import MoulinCores.Proof.Lift.Range

/-! # A check that a matrix keeps its rank

Columns come in kinds, each with a number of copies. A list of minors is given by kinds. The check removes kinds within a budget of columns, and
asks that some listed minor is left. -/
namespace MoulinCores.Lift
open Common Finset Matrix

/-- The determinant by the first line. -/
def detOf : (n : ℕ) → (Fin n → Fin n → ℤ) → ℤ
  | 0, _ => 1
  | n + 1, M => ∑ j, if M 0 j = 0 then 0 else (-1) ^ j.val * M 0 j * detOf n fun a b => M a.succ (j.succAbove b)
theorem detOf_eq : ∀ (n : ℕ) (M : Fin n → Fin n → ℤ), detOf n M = det (of M)
  | 0, _ => det_isEmpty.symm
  | n + 1, M => by
    rw [detOf, det_succ_row_zero]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · simp [h]
    · rw [detOf_eq]; rfl

/-- Some minor is left, whichever kinds under `n` are removed within the budget. -/
def survives (copies : ℕ → ℕ) : ℕ → ℕ → List (List ℕ) → Bool
  | 0, _, minors => !minors.isEmpty
  | n + 1, budget, minors => survives copies n budget minors &&
    (decide (budget < copies n) || survives copies n (budget - copies n) (minors.filter fun c => !c.contains n))
theorem survives_sound (copies : ℕ → ℕ) (S : ℕ → Prop) [DecidablePred S] : ∀ n budget minors, survives copies n budget minors = true →
    ∑ κ ∈ range n with S κ, copies κ ≤ budget → ∃ c ∈ minors, ∀ κ < n, S κ → κ ∉ c
  | 0, _, minors, h, _ => by
    cases minors with
    | nil => simp [survives] at h
    | cons c _ => exact ⟨c, by simp, by simp⟩
  | n + 1, budget, minors, h, hb => by
    simp only [survives, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [range_add_one, filter_insert] at hb
    split_ifs at hb with hs
    · rw [sum_insert (by simp)] at hb
      obtain ⟨c, hc, e⟩ := survives_sound copies S n _ _ (h.2.resolve_left (by omega)) (by omega)
      obtain ⟨hc, no⟩ := List.mem_filter.1 hc
      refine ⟨c, hc, fun κ hκ sκ => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hκ with l | rfl
      · exact e κ l sκ
      · simpa using no
    · obtain ⟨c, hc, e⟩ := survives_sound copies S n _ _ h.1 hb
      exact ⟨c, hc, fun κ hκ sκ => (Nat.lt_succ_iff_lt_or_eq.1 hκ).elim (e κ · sκ) fun l => (hs (l ▸ sκ)).elim⟩

theorem rank_of_check (e : Engine) (K : ℕ) (kind : Fin e.dealers → ℕ) (col : ℕ → Fin e.lines → ℤ) (copies : ℕ → ℕ) (minors : List (List ℕ))
    (hm : ∀ l p, e.matrix l p = col (kind p) l) (hc : ∀ κ < K, #{p | kind p = κ} = copies κ)
    (hd : ∀ c ∈ minors, (∀ j : Fin e.lines, c.getD j 0 < K ∧ c.getD j 0 ∈ c) ∧ detOf e.lines (fun l j => col (c.getD j 0) l) % q ≠ 0)
    (hs : survives copies K e.f minors = true) (bad : Finset (Fin e.dealers)) (hb : #bad ≤ e.f) : ∃ c, e.Spans bad c := by
  classical
  obtain ⟨c, mem, free⟩ := survives_sound copies (fun κ => ∀ p, kind p = κ → p ∈ bad) K _ _ hs (by
    refine le_trans ?_ hb
    rw [sum_congr rfl fun κ hκ => (hc κ (mem_range.1 (mem_filter.1 hκ).1)).symm, ← card_biUnion]
    · exact card_le_card fun p hp => by
        obtain ⟨κ, hκ, hp⟩ := mem_biUnion.1 hp
        exact (mem_filter.1 hκ).2 p (mem_filter.1 hp).2
    · exact fun κ _ κ' _ ne => disjoint_filter.2 fun p _ a b => ne (a.symm.trans b))
  obtain ⟨inside, det⟩ := hd c mem
  have pick (j : Fin e.lines) : ∃ p, kind p = c.getD j 0 ∧ p ∉ bad := by
    by_contra h
    push Not at h
    exact free _ (inside j).1 h (inside j).2
  choose p hp hp' using pick
  refine ⟨p, hp', ?_⟩
  have : e.modQ.submatrix id p = (Int.castRingHom Fq).mapMatrix (of fun l j : Fin e.lines => col (c.getD j 0) l) := by
    ext l j; simp [Engine.modQ, hm, hp]
  rw [this, ← RingHom.map_det, ← detOf_eq]
  exact Ne.isUnit fun h => det (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 h))

end MoulinCores.Lift
