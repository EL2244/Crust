import LowerBounds.Cheaters.Proof.SearchEvery
/-! # A rule that meets the bound on searching

The rule that takes the signer sets in a fixed order, with no repeats, needs exactly `(C(N, T) + 1) / 2` sessions on
average when the `N - T` spoilers sit at uniformly random places. So the bound of `EveryRule` is tight at `j = N - T`. -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common Finset
open scoped ENNReal

variable {N T : ℕ}

/-- The sets in a fixed order. -/
def order (N T : ℕ) : SignerSet N T ≃ Fin (Fintype.card (SignerSet N T)) := Fintype.equivFin _

/-- Take the sets in order: the next set is the one whose place is the number of sets tried so far. -/
def inOrder (N T : ℕ) (hT : T ≤ N) : Rule N T := fun h =>
  PMF.pure ((order N T).symm ⟨h.length % Fintype.card (SignerSet N T),
    Nat.mod_lt _ (by rw [card_signerSet]; exact Nat.choose_pos hT)⟩)

/-- The one clean set beside `N - T` spoilers. -/
def cleanSet (hT : T ≤ N) (J : SignerSet N (N - T)) : SignerSet N T :=
  ⟨univ \ J.1, by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, J.2]; omega⟩

theorem disjoint_iff_clean (hT : T ≤ N) (J : SignerSet N (N - T)) (S : SignerSet N T) :
    Disjoint S.1 J.1 ↔ S = cleanSet hT J := by
  constructor
  · intro hd
    apply Subtype.ext
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · simp only [cleanSet, mem_sdiff, mem_univ, true_and]; exact disjoint_left.1 hd hx
    · rw [(cleanSet hT J).2, S.2]
  · rintro rfl; simp [cleanSet, disjoint_sdiff_self_left]

/-- The place of the clean set in the order. -/
def place (hT : T ≤ N) (J : SignerSet N (N - T)) : ℕ := (order N T (cleanSet hT J) : ℕ)

theorem place_lt (hT : T ≤ N) (J : SignerSet N (N - T)) : place hT J < Fintype.card (SignerSet N T) :=
  (order N T (cleanSet hT J)).2

theorem survives_inOrder (hT : T ≤ N) (J : SignerSet N (N - T)) :
    ∀ n (h : List (Finset (Fin N))), h.length ≤ place hT J →
      survives (inOrder N T hT) J.1 n h true = ind (n ≤ place hT J - h.length)
  | 0, h, _ => by simp [survives, ind]
  | n + 1, h, hh => by
    have hlt := place_lt hT J
    have hmod : h.length % Fintype.card (SignerSet N T) = h.length := Nat.mod_eq_of_lt (by omega)
    simp only [survives, inOrder, PMF.pure_bind]
    set S := (order N T).symm ⟨h.length % Fintype.card (SignerSet N T), _⟩ with hS
    by_cases he : h.length = place hT J
    · have hd : Disjoint S.1 J.1 := by
        rw [disjoint_iff_clean hT J, hS, Equiv.symm_apply_eq]
        apply Fin.ext; simp only [hmod]; exact he
      simp [hd, ind, he]
    · have hd : ¬ Disjoint S.1 J.1 := by
        rw [disjoint_iff_clean hT J, hS, Equiv.symm_apply_eq]
        intro e; apply he; have := congrArg Fin.val e; simp only at this; rw [hmod] at this; exact this
      rw [if_neg hd, survives_inOrder hT J n (S.1 :: h) (by simp; omega)]
      simp only [List.length_cons]
      congr 1; apply propext; omega

theorem meanSessions_inOrder (hT : T ≤ N) (J : SignerSet N (N - T)) :
    meanSessions (inOrder N T hT) J.1 = place hT J + 1 := by
  unfold meanSessions
  simp only [fun n => survives_inOrder hT J n [] (by simp), List.length_nil, Nat.sub_zero]
  rw [tsum_eq_sum (s := range (place hT J + 1)) (fun n hn => by simp at hn; simp [ind]; omega)]
  rw [Finset.sum_congr rfl fun n hn => by rw [ind_pos (by simp at hn; omega)]]
  simp

/-- Spoilers and clean sets match one to one. -/
def cleanEquiv (hT : T ≤ N) : SignerSet N (N - T) ≃ SignerSet N T where
  toFun := cleanSet hT
  invFun S := ⟨univ \ S.1, by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, S.2]⟩
  left_inv J := Subtype.ext (by simp [cleanSet])
  right_inv S := Subtype.ext (by simp [cleanSet])

theorem two_mul_sum_succ (m : ℕ) : 2 * ∑ k ∈ range m, (k + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- **The bound is met.** Taking the sets in order needs exactly `(C(N, T) + 1) / 2` sessions on average. -/
theorem inOrder_meets (hT : T ≤ N) :
    mean (@unif (SignerSet N (N - T)) _ (signerSet_nonempty (Nat.sub_le N T)))
      (fun J => meanSessions (inOrder N T hT) J.1) = ((N.choose T : ℝ≥0∞) + 1) / 2 := by
  have := signerSet_nonempty (Nat.sub_le N T)
  rw [mean_unif]
  simp only [meanSessions_inOrder]
  have hsum : ∑ J : SignerSet N (N - T), ((place hT J : ℝ≥0∞) + 1) =
      ((∑ k ∈ range (Fintype.card (SignerSet N T)), (k + 1) : ℕ) : ℝ≥0∞) := by
    rw [← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
    rw [← Equiv.sum_comp ((cleanEquiv hT).trans (order N T)) (fun k : Fin _ => ((k : ℕ) + 1 : ℕ) : Fin _ → ℝ≥0∞)]
    simp [place, cleanEquiv]
  rw [hsum]
  have hM : Fintype.card (SignerSet N (N - T)) = Fintype.card (SignerSet N T) := by
    rw [card_signerSet, card_signerSet, Nat.choose_symm hT]
  rw [hM, card_signerSet]
  set m := N.choose T
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hT).ne'
  have hs : 2 * ((∑ k ∈ range m, (k + 1) : ℕ) : ℝ≥0∞) = (m : ℝ≥0∞) * (m + 1) := by
    exact_mod_cast two_mul_sum_succ m
  rw [ENNReal.div_eq_div_iff (by simp) (by simp) hm0 (by simp), hs]

end LowerBounds.Cheaters
