import Refine.MoulinMajority.Join.Base
import MoulinMajority.Proof.CallWireRun
open MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

def afterIdx (n : ℕ) : ℕ := if n ≤ 3 then n else if n = 4 then 7 else n + 1

theorem after_reply_idx (d : Transcript G) (hk : d.task.slots ≠ 0) (n : ℕ) : d.afterCommit.reply n = d.reply (afterIdx n) := by
  unfold Transcript.afterCommit Transcript.reply afterIdx
  rw [if_neg hk]
  simp only [List.reverse_reverse, List.getD_eq_getElem?_getD]
  generalize d.past.reverse = l
  rw [List.getElem?_append, List.length_take]
  rcases Nat.lt_or_ge n 4 with h | h
  · rw [if_pos (show n ≤ 3 by omega)]
    split_ifs with h1
    · rw [List.getElem?_take, if_pos (by omega)]
    · have h2 : l.length ≤ n - 1 := by omega
      rw [List.getElem?_eq_none h2]
      rcases hm : n - 1 - min 3 l.length with _ | m
      · simp [List.getElem?_eq_none (show l.length ≤ 7 - 1 by omega)]
      · rw [List.getElem?_cons_succ, List.getElem?_drop, List.getElem?_eq_none (by omega)]
  · rw [if_neg (show ¬ n - 1 < min 3 l.length by omega), if_neg (show ¬ n ≤ 3 by omega)]
    by_cases h4 : n = 4
    · subst h4
      rw [if_pos rfl]
      rcases hm : 4 - 1 - min 3 l.length with _ | m
      · simp
      · rw [List.getElem?_cons_succ, List.getElem?_drop, List.getElem?_eq_none (by omega),
          List.getElem?_eq_none (by omega)]
    · rw [if_neg h4]
      rcases Nat.lt_or_ge l.length 3 with h3 | h3
      · rcases hm : n - 1 - min 3 l.length with _ | m
        · omega
        · rw [List.getElem?_cons_succ, List.getElem?_drop, List.getElem?_eq_none (by omega),
            List.getElem?_eq_none (by omega)]
      · obtain ⟨m, hm⟩ : ∃ m, n - 1 - min 3 l.length = m + 1 := ⟨n - 5, by omega⟩
        rw [hm, List.getElem?_cons_succ, List.getElem?_drop]
        congr 2; omega

theorem after_replies {d d' : Transcript G} (hk : d.task.slots ≠ 0) (hk' : d'.task.slots ≠ 0)
    (h : ∀ n, (d.reply n).sid = (d'.reply n).sid ∧ (d.reply n).word = (d'.reply n).word) (n : ℕ) :
    (d.afterCommit.reply n).sid = (d'.afterCommit.reply n).sid ∧ (d.afterCommit.reply n).word = (d'.afterCommit.reply n).word := by
  rw [after_reply_idx d hk, after_reply_idx d' hk']; exact h _

theorem olds_pairwise (t : MoulinMajority.Task G) : t.partyList.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
theorem olds_nodup (t : MoulinMajority.Task G) : t.partyList.Nodup := Finset.sort_nodup _ _
theorem take_min_olds (t : MoulinMajority.Task G) (n : ℕ) : (t.partyList ++ t.receiverList).take (min t.partyList.length n) = t.partyList.take n := by
  rw [List.take_append_of_le_length (min_le_left _ _)]
  rcases le_total t.partyList.length n with h | h
  · rw [min_eq_left h, List.take_length, List.take_of_length_le h]
  · rw [min_eq_right h]
/-- The keepers are the first parties of S. -/
theorem keepers_sorted (t : MoulinMajority.Task G) : holders t true = t.partyList.take t.signers.card := by
  have all : t.signers = t.parties → holders t true = t.partyList.take t.signers.card := fun e => by
    rw [holders, if_pos rfl, e, List.take_of_length_le (by simp [Task.partyList])]; rfl
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> try exact all rfl
  have nd := (olds_nodup (.batch S key ⟨K, k + 1, w⟩)).sublist (List.take_sublist w _)
  refine ((List.toFinset_sort _ nd).2 ((olds_pairwise _).sublist (List.take_sublist _ _))).trans ?_
  rw [show (Task.batch S key ⟨K, k + 1, w⟩).signers.card = _ from List.toFinset_card_of_nodup nd, List.length_take, ← List.take_take]
  exact congrArg _ List.take_length.symm

theorem after_rounders (t : MoulinMajority.Task G) : t.afterCommit.rounders ⊆ t.rounders := by
  intro j hj
  simp only [Task.rounders, List.mem_toFinset, Task.after_old, Task.after_f] at hj ⊢
  have e := keepers_sorted t
  simp only [holders, if_true] at e
  rw [e, List.take_take] at hj
  change j ∈ t.partyList.take (2 * t.f + 1)
  rcases le_total (2 * t.f + 1) #t.signers with h | h
  · rwa [min_eq_left h] at hj
  · rw [min_eq_right h, ← min_eq_left h, ← List.take_take] at hj
    exact List.mem_of_mem_take hj
theorem after_ok_of_keeper {t : MoulinMajority.Task G} (ht : t.Ok) {i : Party G} (hi : i ∈ t.signers) : t.afterCommit.Ok := by
  by_cases h : t.slots = 0
  · rwa [Task.after_plain h]
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ht
  obtain ⟨-, -, hw, hS⟩ := h7.resolve_left fun e => Nat.succ_ne_zero _ e.1
  have card : #(Task.batch S key ⟨K, k + 1, w⟩ : MoulinMajority.Task G).signers = w := by
    show #((S.sort (· ≤ ·)).take w).toFinset = w
    rw [List.toFinset_card_of_nodup ((S.sort_nodup _).sublist (List.take_sublist _ _)), List.length_take, Finset.length_sort]
    omega
  refine ⟨(Task.keepers_subset _).trans h1, ⟨i, hi⟩, ?_, h4, h5, h6, .inl ⟨rfl, rfl⟩⟩
  show G.threshold key.committee ≤ #(Task.batch S key ⟨K, k + 1, w⟩ : MoulinMajority.Task G).signers
  rw [card]; exact hw

theorem keeper_of {t : MoulinMajority.Task G} (hk : t.slots ≠ 0) {i : Party G} (hin : i ∈ t.partyList ++ t.receiverList) (hh : ¬ (i ∈ t.parties \ t.signers)) :
    i ∈ t.signers := by
  have hold : i ∈ t.parties := by
    simp only [Task.partyList, Task.receiverList, Task.new_packed hk, List.mem_append, Finset.mem_sort] at hin
    simpa using hin
  by_contra hw; exact hh (Finset.mem_sdiff.2 ⟨hold, hw⟩)

theorem Secrets.after {s : Safe G} {l l' : Link G} {H H' : Here G} (h : Secrets s l H) (hok : l.task.afterCommit.Ok)
    (ht : l'.task = l.task.afterCommit) (hseat : l'.party = l.party) (hsent : l'.sent = l.sent) (hseeds : l'.seeds = l.seeds)
    (haud : l'.audited = l.audited) (hkeys : l'.keys = l.keys) (hruns : l'.runs = l.runs) (hn : 1 ≤ l.n)
    (hHs : H'.sent = H.sent) (hHseeds : H'.seeds = H.seeds) (hHk : H'.keys = H.keys) (hHr : H'.runs = H.runs) :
    Secrets s l' H' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsent, hHs]; exact h.sent
  · rw [hseeds, hHseeds]; exact h.seeds
  · rw [hseeds]; exact h.seedsIn
  · intro hr c hc
    rw [ht, hseat] at hr; rw [haud] at hc; rw [hseeds]
    exact h.audited (after_rounders _ hr) c hc
  · intro j hj hne _
    have hj' : j ∈ l.task.partyList ++ l.task.receiverList := by
      rw [ht] at hj
      simp only [Task.partyList, Task.receiverList, List.mem_append, Finset.mem_sort, Task.after_old, Task.after_new] at hj ⊢
      exact hj.imp (fun x => l.task.keepers_subset x) id
    rw [hkeys, hHk]; exact h.keys j hj' (hseat ▸ hne) (.inl hn)
  · intro _ j hj
    rw [hruns, hHr]
    exact h.runs hn j (ByteBlame.Road.after_partners hok (by rw [← ht, ← hseat]; exact hj))
end Refine.Moulin
