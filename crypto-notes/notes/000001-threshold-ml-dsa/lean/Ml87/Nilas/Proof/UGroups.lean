import Ml87.Nilas.Proof.TwinsBox
import Ml87.Nilas.Proof.BoxKeys
-- A copy of `Nilas.Proof.UGroups` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Ranks -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps

theorem rank_mem {IK : Type} {L : Committee IK} {i : ℕ} (ok : L.Ok) (k : (L.key i).isSome) : rank L i ∈ Finset.Icc 1 128 := by
  have i1 : i ≠ 0 := fun c => by simp [Committee.key, c] at k
  have i2 : i - 1 < L.keys.length := by
    rw [Committee.key, if_neg i1, Option.isSome_iff_exists] at k
    exact (List.getElem?_eq_some_iff.1 k.choose_spec).1
  have := ok.2.2.1
  have := ok.2.2.2.2
  refine Finset.mem_Icc.2 ⟨Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, rfl⟩⟩,
    (Finset.card_filter_le ..).trans ?_⟩
  rw [Nat.card_Icc]; omega
/-- Two places of one list with one key and one rank are one place. -/
theorem rank_inj {IK : Type} {L : Committee IK} {i j : ℕ} (e : L.key i = L.key j) (r : rank L i = rank L j) : i = j := by
  have lt {i j : ℕ} (e : L.key i = L.key j) (l : i < j) : rank L i < rank L j := by
    refine Finset.card_lt_card ⟨fun m hm => ?_, fun c => ?_⟩
    · obtain ⟨a, b⟩ := Finset.mem_filter.1 hm
      exact Finset.mem_filter.2 ⟨Finset.Icc_subset_Icc_right l.le a, b.trans e⟩
    · have := Finset.mem_Icc.1 (Finset.mem_filter.1 (c (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, rfl⟩))).1
      omega
  rcases lt_trichotomy i j with l | l | l
  · exact absurd r (lt e l).ne
  · exact l
  · exact absurd r (lt e.symm l).ne'
theorem count_eq {α : Type} (l : List α) (k : α) : l.count k = ((Finset.range l.length).filter fun i => l[i]? = some k).card := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.count_append, ih, List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert,
      Finset.filter_congr (p := fun i => (l ++ [x])[i]? = some k) (q := fun i => l[i]? = some k) fun i hi => by rw [List.getElem?_append_left (Finset.mem_range.1 hi)]]
    by_cases e : x = k <;> simp [e]
/-- A rank is at most the number of places that hold the key. -/
theorem rank_le_count {IK : Type} {L : Committee IK} {j : ℕ} {k : IK} (e : L.key j = some k) : rank L j ≤ L.keys.count k := by
  rw [count_eq]
  refine Finset.card_le_card_of_injOn (· - 1) (fun m hm => ?_) fun m hm m' hm' (c : m - 1 = m' - 1) => ?_
  · obtain ⟨a, b⟩ := Finset.mem_filter.1 hm
    rw [e, Committee.key, if_neg (by have := (Finset.mem_Icc.1 a).1; omega)] at b
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 b).1, b⟩
  · have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm').1).1
    omega
theorem ranked128 : Ranked128 := fun _ _ 𝒜 i =>
  Leaves.of_forall (fun _ ok _ => List.count_le_length.trans (ok.2.2.2.2.trans_le ok.2.2.1)) (𝒜 i)
end Nilas.U
