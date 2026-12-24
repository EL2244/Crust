import Refine.MoulinMajorityFull.Proof.KeyShareForm
import Refine.MoulinMajorityFull.Proof.QuorumOf
open Common _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std moulin_majority_full Finset Shared.Games Moulin.Proof

def setupOf (d : Bytes) : Setup where
  n := committeeSize d
  maxRuns := 0
  maxKeys := 0
  maxBatches := 0
  maxReshares := 0
  maxAttempts := 0
  corrupt := ∅
  committee := fun _ => 0
  point := fun j => j.val + 1
  threshold := fun _ => 2 * ((committeeThreshold d - 1) / 2) + 1
  params := fun _ => if committeeClass d = 32 then .c32 else .c128

theorem setupOf_on_zero (d : Bytes) : (setupOf d).members 0 = univ := by
  ext j; simp [Setup.members, setupOf]

theorem setupOf_f (d : Bytes) (ρ : ℕ) : (setupOf d).f ρ = (committeeThreshold d - 1) / 2 := by
  simp [Setup.f, setupOf]

theorem setupOf_ok (d : Bytes) (h : CommitteeFits d) : (setupOf d).Ok := by
  refine ⟨fun j => ⟨by simp [setupOf], by have := j.isLt; have := h.most; simp [setupOf] at *; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab; simp [setupOf]; exact hab
  · rw [show (setupOf d).corrupt = ∅ from rfl, Finset.inter_empty, Finset.card_empty]; exact Nat.zero_le _
  · by_cases hρ : ρ = 0
    · subst hρ
      right
      rw [setupOf_on_zero, card_univ, Fintype.card_fin]
      have h3 := h.three; have hle := h.le
      refine ⟨by simp [setupOf]; omega, by simp [setupOf]; omega, ?_⟩
      simp only [setupOf, h.cls, if_true]
    · left
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      exact hρ (Finset.mem_filter.1 hj).2.symm

def partiesOf (d : Bytes) (s : List ℕ) : Finset (Party (setupOf d)) := univ.filter fun j => j.val + 1 ∈ s

theorem mem_partiesOf {d : Bytes} {s : List ℕ} {j : Party (setupOf d)} : j ∈ partiesOf d s ↔ j.val + 1 ∈ s := by
  unfold partiesOf; exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem olds_points (d : Bytes) {s : List ℕ} (hr : s.Pairwise (· < ·)) (hin : ∀ x ∈ s, 1 ≤ x ∧ x ≤ committeeSize d) :
    ((partiesOf d s).sort (· ≤ ·)).map (setupOf d).point = s := by
  have hL : (((partiesOf d s).sort (· ≤ ·)).map (setupOf d).point).Pairwise (· < ·) := by
    refine List.Pairwise.map _ (fun a b h => ?_) (((Finset.pairwise_sort (partiesOf d s) (· ≤ ·)).and (Finset.sort_nodup (partiesOf d s) (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2)
    simp only [setupOf]; exact Nat.succ_lt_succ h
  have hmem : ∀ a, a ∈ ((partiesOf d s).sort (· ≤ ·)).map (setupOf d).point ↔ a ∈ s := by
    intro a
    simp only [List.mem_map, Finset.mem_sort, mem_partiesOf]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro ha
      obtain ⟨h1, h2⟩ := hin a ha
      refine ⟨⟨a - 1, by show a - 1 < committeeSize d; omega⟩, ?_, ?_⟩
      · show a - 1 + 1 ∈ s; rwa [Nat.sub_add_cancel h1]
      · show a - 1 + 1 = a; omega
  have hp : List.Perm (((partiesOf d s).sort (· ≤ ·)).map (setupOf d).point) s :=
    (List.perm_ext_iff_of_nodup (hL.imp ne_of_lt) (hr.imp ne_of_lt)).2 hmem
  exact hp.eq_of_sortedLE (hL.imp le_of_lt).sortedLE (hr.imp le_of_lt).sortedLE

theorem committee_head (roster : key_share.Committee) (h : CommitteeFits (bytes roster.val)) :
    CommitteeHead roster ((committeeThreshold (bytes roster.val) - 1) / 2) (committeeSize (bytes roster.val)) := by
  have hl : 3 ≤ roster.val.length := by have := h.length; simp [bytes] at this; omega
  have h3 := h.three
  refine ⟨roster.val[0], roster.val[1], List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), ?_, ?_, ?_⟩
  all_goals simp only [committeeThreshold, committeeSize, bytes, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (show 0 < roster.val.length by omega), List.getElem?_eq_getElem (show 1 < roster.val.length by omega),
    Option.map_some, Option.getD_some, Rust.byte] at *
  all_goals omega

theorem card_partiesOf (d : Bytes) {s : List ℕ} (hr : s.Pairwise (· < ·)) (hin : ∀ x ∈ s, 1 ≤ x ∧ x ≤ committeeSize d) :
    (partiesOf d s).card = s.length := by
  have := congrArg List.length (olds_points d hr hin)
  rwa [List.length_map, Finset.length_sort] at this

theorem task_ok (d : Bytes) {s : List ℕ} (hr : s.Pairwise (· < ·))
    (hin : ∀ x ∈ s, 1 ≤ x ∧ x ≤ committeeSize d) (key : KeyInfo) (hkey : key.committee = 0) {K k w : ℕ} (hK : 4 ≤ K ∧ K ≤ 32 ∧ 4 ∣ K)
    (hmany : 2 * ((committeeThreshold d - 1) / 2) < s.length)
    (hpack : k = 0 ∧ w = 0 ∨ 2 ≤ k ∧ 2 * ((committeeThreshold d - 1) / 2 + k - 1) + 1 ≤ s.length ∧ 2 * ((committeeThreshold d - 1) / 2) < w ∧ w ≤ s.length) :
    (Task.batch (partiesOf d s) key ⟨K, k, w⟩ : MoulinMajority.Task (setupOf d)).Ok := by
  have hc := card_partiesOf d hr hin
  refine ⟨?_, ?_, ?_, hK.1, hK.2.1, hK.2.2, hpack.imp_right fun h => ⟨h.1, ?_, h.2.2.1, hc ▸ h.2.2.2⟩⟩
  · intro j _; simp only [Task.committee, hkey, setupOf_on_zero, Finset.mem_univ]
  · show (partiesOf d s).Nonempty
    rw [← Finset.card_pos, hc]; omega
  · show (setupOf d).threshold key.committee ≤ (partiesOf d s).card
    rw [hc]; show 2 * ((committeeThreshold d - 1) / 2) + 1 ≤ s.length; omega
  · show 2 * ((setupOf d).f key.committee + k - 1) + 1 ≤ _
    rw [hc, setupOf_f]; exact h.2.1

end Refine.MoulinMajorityFull.Batch
