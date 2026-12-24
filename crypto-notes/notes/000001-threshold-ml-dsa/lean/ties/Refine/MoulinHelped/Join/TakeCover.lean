import Refine.MoulinHelped.Core.Proof.Encode.Math
import Refine.MoulinHelped.Core.Proof.Field.Fp
import Refine.MoulinHelped.Core.Proof.Field.Fq
import Refine.MoulinHelped.Core.Proof.Fips.BitsMath
import Refine.MoulinHelped.Core.Proof.Stream.Kept
import MoulinHelped.Proof.Packed.Base
open MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem cutBy_count {l : List (Form × ℕ)} {d : Bytes} {p : List Bytes} (h : cutBy l d = some p) : p.length = l.length := by
  unfold cutBy at h
  dsimp only at h
  split_ifs at h with hc
  · cases h; exact hc.2.length_eq.symm
theorem cut_ps_mem {l : Link G} {common private' : Bytes} {x : Cut G} (hx : l.cut common private' = some x) :
    ∀ f ∈ l.fields, ∀ j ∈ f.sources l.task l.party, ∃ z ∈ x.ps, z.1.2 = j := by
  unfold Link.cut at hx
  simp only [Option.bind_eq_bind, Option.pure_def] at hx
  rcases h1 : cutBy _ common with _ | p1 <;> rw [h1] at hx <;> simp only [Option.bind_none, Option.bind_some] at hx
  · exact absurd hx (by simp)
  rcases h2 : cutBy _ private' with _ | p2 <;> rw [h2] at hx <;> simp only [Option.bind_none, Option.bind_some] at hx
  · exact absurd hx (by simp)
  cases hx
  intro f hf j hj
  have hlen := cutBy_count h2
  rw [List.length_map] at hlen
  have hm : (f, j) ∈ l.fields.flatMap fun f => (f.sources l.task l.party).map (f, ·) :=
    List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨j, hj, rfl⟩⟩
  obtain ⟨n, hn, hnz⟩ := List.getElem_of_mem hm
  refine ⟨((f, j), p2[n]'(by omega)), ?_, rfl⟩
  rw [List.mem_iff_getElem]
  refine ⟨n, by rw [List.length_zip]; omega, ?_⟩
  rw [List.getElem_zip]
  simp only [hnz]

theorem first_fields_keying (l : Link G) (h0 : l.n = 0) (ht : l.attempts = 0) : l.fields = l.task.rounds.getD 0 [] := by
  unfold Link.fields; rw [if_pos ht, h0]
theorem caps_source (t : MoulinHelped.Task G) (s s' : List (Party G)) (i j : Party G) (hj : j ∈ s) (hi : i ∈ s') (hne : i ≠ j) :
    j ∈ (Field.ciphertexts s s').sources t i := by
  unfold Field.sources
  simp only [Field.senders, Field.targets, Bool.false_eq_true, if_false, List.mem_filter]
  exact ⟨hj, decide_eq_true ((List.mem_erase_of_ne hne).2 hi)⟩

theorem cover_first {l : Link G} {common private' : Bytes} {x : Cut G} (hx : l.cut common private' = some x)
    (h0 : l.n = 0) (ht : l.attempts = 0) (hseat : l.party ∈ l.task.partyList ++ l.task.receiverList) :
    ∀ j ∈ l.task.partyList ++ l.task.receiverList, j ≠ l.party →
      (∃ z ∈ x.ps, z.1.2 = j) ∨ (l.party ∈ l.task.parties ∧ j ∈ l.task.parties ∧ ¬ l.task matches .keygen _) := by
  intro j hj hne
  have hf := first_fields_keying l h0 ht
  have hmem := cut_ps_mem hx
  rcases htk : l.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩ <;> rw [htk] at hf hj hseat hmem
  · left
    have hn : (Task.keygen (G := G) ρ).receiverList = [] := by simp [Task.receiverList, Task.receivers]
    rw [hn, List.append_nil] at hj hseat
    refine hmem (.ciphertexts (Task.keygen ρ).partyList (Task.keygen ρ).partyList) (by rw [hf]; simp [Task.rounds]) j ?_
    exact caps_source _ _ _ _ _ hj hseat hne.symm
  · right
    have hn : (Task.batch (G := G) S key K).receiverList = [] := by simp [Task.receiverList, Task.receivers]
    rw [hn, List.append_nil] at hj hseat
    refine ⟨?_, ?_, by simp⟩
    · simpa [Task.partyList] using hseat
    · simpa [Task.partyList] using hj
  · rcases List.mem_append.1 hj with hjo | hjn
    · rcases List.mem_append.1 hseat with hio | hin
      · right; refine ⟨by simpa [Task.partyList] using hio, by simpa [Task.partyList] using hjo, by simp⟩
      · left
        refine hmem (.ciphertexts (Task.reshare S key ρ).partyList (Task.reshare S key ρ).receiverList) (by rw [hf]; simp [Task.rounds]) j ?_
        exact caps_source _ _ _ _ _ hjo hin hne.symm
    · left
      refine hmem (.ciphertexts (Task.reshare S key ρ).receiverList ((Task.reshare S key ρ).partyList ++ (Task.reshare S key ρ).receiverList))
        (by rw [hf]; simp [Task.rounds]) j ?_
      exact caps_source _ _ _ _ _ hjn hseat hne.symm

theorem olds_news_nodup (t : MoulinHelped.Task G) (hok : t.Ok) : (t.partyList ++ t.receiverList).Nodup := by
  rw [List.nodup_append]
  refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, ?_⟩
  intro a ha b hb hab
  subst hab
  simp only [Task.partyList, Task.receiverList, Finset.mem_sort] at ha hb
  rcases t with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  · simp [Task.receivers] at hb
  · simp [Task.receivers] at hb
  · have h1 := hok.1 ha
    simp only [Task.receivers, Task.committee, Setup.members, Finset.mem_filter, Finset.mem_univ, true_and] at hb h1
    have h2 : G.committee a = key.committee := (Finset.mem_filter.1 h1).2
    exact hok.2.2.2.1 (hb.symm.trans h2)
theorem partners_other (t : MoulinHelped.Task G) (i : Party G) (hnd : (t.partyList ++ t.receiverList).Nodup) :
    ∀ j ∈ t.partners i, j ∈ t.partyList ++ t.receiverList ∧ j ≠ i := by
  have hds : t.dealers.Nodup ∧ t.dealers ⊆ t.partyList ++ t.receiverList := by
    have h : ((t.holders.sort (· ≤ ·)).take (2 * t.f + 1)).Nodup ∧ (t.holders.sort (· ≤ ·)).take (2 * t.f + 1) ⊆ t.partyList ++ t.receiverList :=
      ⟨(Finset.sort_nodup _ _).sublist (List.take_sublist _ _), fun x hx => List.mem_append_left _
        ((Finset.mem_sort _).2 (t.holders_subset ((Finset.mem_sort _).1 (List.mem_of_mem_take hx))))⟩
    rcases t with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
    exacts [h, h, ⟨Finset.sort_nodup _ _, List.subset_append_left _ _⟩]
  intro j hj
  unfold Task.partners at hj
  split_ifs at hj
  · exact ((hnd.mem_erase_iff).1 hj).symm
  · have := (hds.1.mem_erase_iff).1 hj
    exact ⟨hds.2 this.2, this.1⟩
end Refine.Helped
