import Graupel.IA.Count.Statement
import Graupel.IA.Count.Proof.Count
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
/-! # Proof of the lower bound

Fix `m + 2` parties `Z`. A session leaves out at most `m` parties, so its signer set holds at least two parties of
`Z`, and the session marks a pair of them. The first `(m + 2).choose 2 - 1` sessions mark fewer pairs than `Z` has,
so some pair of `Z` is never marked. The corrupt set is `Z` without that pair: every mark is another pair of `Z`,
so it holds a corrupt party. The rule never learns the corrupt set, since the marks do not depend on it. -/
namespace Graupel.IA
open Finset

lemma verdictBound_self (m : ℕ) : verdictBound m m = (m + 2).choose 2 - 1 := by
  simp [verdictBound]

theorem lower_bound : Lower := by
  intro N T rule hT hTN hcard
  set m := N - T with hm
  obtain ⟨Z, -, hZ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := m + 2)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have hpair : ∀ h, ∃ Q ⊆ Z \ rule h, Q.card = 2 := by
    intro h
    apply exists_subset_card_eq
    have e := le_card_sdiff (rule h) Z
    have := hcard h
    omega
  choose pick hpick_sub hpick_card using hpair
  let build : ℕ → List (Finset (Fin N) × List (Finset (Fin N))) :=
    fun k => Nat.rec [] (fun _ l => l ++ [(rule l, [pick l])]) k
  let mark : ℕ → Finset (Fin N) := fun i => pick (build i)
  let r : Run N := ⟨fun i => rule (build i), fun _ => ∅, fun i => [mark i]⟩
  have hb : ∀ i, r.history i = build i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      unfold Run.history at ih ⊢
      rw [List.range_succ, List.map_append, ih]
      rfl
  have hn : (m + 2).choose 2 - 1 < (Z.powersetCard 2).card := by
    rw [card_powersetCard, hZ]
    have := two_le_choose m
    omega
  have himg : ((range ((m + 2).choose 2 - 1)).image mark).card < (Z.powersetCard 2).card :=
    (card_image_le.trans (by rw [card_range])).trans_lt hn
  obtain ⟨Q, hQ, hQn⟩ := exists_mem_notMem_of_card_lt_card himg
  rw [mem_powersetCard] at hQ
  refine ⟨Z \ Q, r, ?_, fun s => by rw [hb], fun _ => rfl, ?_⟩
  · rw [card_sdiff_of_subset hQ.1, hZ, hQ.2]
    omega
  · intro i hi
    rw [verdictBound_self] at hi
    have hsub : mark i ⊆ Z \ rule (build i) := hpick_sub (build i)
    have h2 : (mark i).card = 2 := hpick_card _
    refine ⟨mark i, rfl, h2, by omega, h2.le, ?_, ?_⟩
    · exact Finset.disjoint_left.2 fun x hx => (mem_sdiff.1 (hsub hx)).2
    · by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      have hMQ : mark i ⊆ Q := by
        intro x hx
        by_contra hxQ
        have hx' : x ∈ mark i ∩ (Z \ Q) :=
          mem_inter.2 ⟨hx, mem_sdiff.2 ⟨(mem_sdiff.1 (hsub hx)).1, hxQ⟩⟩
        rw [hne] at hx'
        simp at hx'
      have e : mark i = Q := eq_of_subset_of_card_le hMQ (by rw [hQ.2, h2])
      exact hQn (mem_image.2 ⟨i, mem_range.2 hi, e⟩)

end Graupel.IA
