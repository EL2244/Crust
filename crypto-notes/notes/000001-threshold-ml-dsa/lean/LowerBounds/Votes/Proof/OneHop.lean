import LowerBounds.Votes.Statement.OneHop
/-! Peers that give no new signature are dropped one by one, and a union over the sets that remain ends the count. -/
noncomputable section
namespace LowerBounds.Votes.OneHop
open Classical Finset MeasureTheory
open scoped ENNReal
variable {N : ℕ} {Ω Msg Sig : Type} (V : View N Ω Msg Sig)

theorem card_peers : V.peers.card = N - 2 := by
  rw [View.peers, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair V.ne]

theorem drop (h : V.ReadsSignatures) (ω : Ω) (ha : V.accepts ω (V.sent ω)) (W : Finset (Fin N))
    (hW : ∀ i ∈ W, i ∈ V.peers ∧ V.recovers ω i (V.sent ω i) = ∅) :
    V.accepts ω fun i => if i ∈ W then [] else V.sent ω i := by
  induction W using Finset.induction_on with
  | empty => simpa using ha
  | insert a W haW ih =>
    have h1 := ih fun i hi => hW i (mem_insert_of_mem hi)
    have h2 := hW a (mem_insert_self _ _)
    have h3 := h ω _ a h2.1 (by simp [haW]) (by simpa [haW] using h2.2) h1
    convert h3 using 1
    funext i
    by_cases hi : i = a
    · simp [hi]
    · simp [hi, Function.update_of_ne hi]

theorem count_holds : ClaimCount := by
  intro N Ω Msg Sig V T ε h3 hq hR hS
  have cover : {ω | V.accepts ω (V.sent ω) ∧ (V.signers ω).card < T - 2} ⊆
      ⋃ K ∈ V.peers.powersetCard (T - 3), {ω | V.accepts ω (V.onlyFrom K ω)} := by
    rintro ω ⟨ha, hc⟩
    obtain ⟨K, h1, h2, h4⟩ := exists_subsuperset_card_eq (s := V.signers ω) (t := V.peers) (n := T - 3)
      (filter_subset _ _) (by omega) (by rw [card_peers]; omega)
    refine Set.mem_biUnion (mem_coe.2 (mem_powersetCard.2 ⟨h2, h4⟩)) ?_
    have := drop V hR ω ha (V.peers \ K) fun i hi => ⟨(mem_sdiff.1 hi).1, by
      by_contra hne; exact (mem_sdiff.1 hi).2 (h1 (mem_filter.2 ⟨(mem_sdiff.1 hi).1, hne⟩))⟩
    show V.accepts ω (V.onlyFrom K ω)
    convert this using 1
    funext i
    simp [View.onlyFrom]
  refine ((measure_mono cover).trans (measure_biUnion_finset_le _ _)).trans ?_
  refine (sum_le_card_nsmul _ _ ε fun K hK => ?_).trans (le_of_eq ?_)
  · obtain ⟨h1, h2⟩ := mem_powersetCard.1 hK
    exact hS K h1 (by omega)
  · rw [card_powersetCard, card_peers, nsmul_eq_mul]

theorem code_holds : ClaimCode := by
  intro Sig Code r μ p C enc dec h
  have cover : {σ | enc σ ∈ C ∧ dec (enc σ) = σ} ⊆ ⋃ c ∈ C, {dec c} := by
    rintro σ ⟨h1, h2⟩
    exact Set.mem_biUnion (mem_coe.2 h1) h2.symm
  refine ((measure_mono cover).trans (measure_biUnion_finset_le _ _)).trans ?_
  refine (sum_le_card_nsmul _ _ (p ^ r) fun c _ => ?_).trans (le_of_eq (nsmul_eq_mul _ _))
  rw [PMF.toOuterMeasure_apply_singleton]
  exact h _

theorem ways_le (N r B a b : ℕ) (h1 : (N - 2).choose r ≤ 2 ^ a) (h2 : (B + r).choose r ≤ 2 ^ b) :
    ways N r B * 2 ^ 40 ≤ 2 ^ (a + 16 * r + (B + 1 + b) + 10 * r + 40) := by
  simp only [ways, pow_add, pow_mul]
  gcongr

theorem choose_le (n r c : ℕ) (h : n ≤ 2 ^ c) : n.choose r ≤ 2 ^ (c * r) :=
  (Nat.choose_le_pow n r).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left h r)

theorem bytes_holds : ClaimBytes :=
  ⟨(ways_le 25 15 _ 23 (19 * 15) (Nat.choose_le_two_pow _ _) (choose_le _ _ _ (by norm_num))).trans
      (Nat.pow_le_pow_right (by norm_num) (by norm_num)),
    (ways_le 100 65 _ 98 (21 * 65) (Nat.choose_le_two_pow _ _) (choose_le _ _ _ (by norm_num))).trans
      (Nat.pow_le_pow_right (by norm_num) (by norm_num))⟩

end LowerBounds.Votes.OneHop
