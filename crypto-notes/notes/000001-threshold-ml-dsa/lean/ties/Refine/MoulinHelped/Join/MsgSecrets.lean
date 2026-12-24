import Refine.MoulinHelped.Join.MsgEntry
open MoulinHelped
noncomputable section
namespace Refine.Helped
namespace Msg
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem mem_getD_row {γ : Type} {rows : List (List γ)} {n : ℕ} {x : γ} (h : x ∈ rows.getD n []) : ∃ row ∈ rows, x ∈ row := by
  rw [List.getD_eq_getElem?_getD] at h
  rcases hr : rows[n]? with _ | row
  · simp [hr] at h
  · exact ⟨row, List.mem_of_getElem? hr, by simpa [hr] using h⟩
theorem getD_drop {γ : Type} (rows : List (List γ)) (m n : ℕ) (h : m ≤ n) :
    rows.getD n [] = (rows.drop m).getD (n - m) [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_cancel' h]

theorem octets_late (l : Link G) (by' : List (Party G)) (hmem : Field.octets by' ∈ l.fields) (hn : 2 ≤ l.n) :
    by' = l.task.rounders.sort (· ≤ ·) := by
  unfold Link.fields at hmem
  by_cases ht : l.attempts = 0 <;> [rw [if_pos ht] at hmem; rw [if_neg ht] at hmem]
  · generalize l.n = n at hmem hn
    rcases hT : l.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩ <;> rw [hT] at hmem
    · exfalso
      obtain ⟨row, hrow, hx⟩ := mem_getD_row hmem
      have hno : ∀ row ∈ (Task.keygen ρ : MoulinHelped.Task G).rounds, Field.octets by' ∉ row := by simp [Task.rounds, checkRounds, testing_eq]
      exact hno row hrow hx
    · rcases K with ⟨K, _ | k, w, T⟩
      · rcases n with _ | _ | _ | _ | n
        · omega
        · omega
        · simp [Task.rounds] at hmem
        · simpa [Task.rounds] using hmem
        · rw [getD_drop _ 4 _ (by omega)] at hmem
          exfalso
          obtain ⟨row, hrow, hx⟩ := mem_getD_row hmem
          have hno : ∀ row ∈ (Task.batch S key ⟨K, 0, w, T⟩ : MoulinHelped.Task G).rounds.drop 4, Field.octets by' ∉ row := by
            simp [Task.rounds, checkRounds, testing_eq]
          exact hno row hrow hx
      · rcases n with _ | _ | _ | _ | n
        · omega
        · omega
        · simp [Task.rounds] at hmem
        · simpa [Task.rounds] using hmem
        · rw [getD_drop _ 4 _ (by omega)] at hmem
          exfalso
          obtain ⟨row, hrow, hx⟩ := mem_getD_row hmem
          have hno : ∀ row ∈ (Task.batch S key ⟨K, k + 1, w, T⟩ : MoulinHelped.Task G).rounds.drop 4, Field.octets by' ∉ row := by
            simp [Task.rounds, checkRounds, testing_eq]
          exact hno row hrow hx
    · exfalso
      obtain ⟨row, hrow, hx⟩ := mem_getD_row hmem
      have hno : ∀ row ∈ (Task.reshare S key ρ : MoulinHelped.Task G).rounds, Field.octets by' ∉ row := by simp [Task.rounds, testing_eq]
      exact hno row hrow hx
  · exfalso
    obtain ⟨row, hrow, hx⟩ := mem_getD_row hmem
    have hno : ∀ row ∈ (if l.fast then fastRounds l.task l.attempts l.live else onlineRounds l.task l.attempts l.live l.taken), Field.octets by' ∉ row := by
      split <;> simp [onlineRounds, fastRounds]
    exact hno row hrow hx

theorem alike_message_of {k : Kit G} {X : Tables} {ch : Pick} {w : Wires G} {b : GameState G × Safe G × KemState G} {f : Feed}
    {L : Line} (l : Link G) (H : Here G) (hS : Same l H.l) (hbare : H.bare = false) (hSec : Secrets b.2.1 l H)
    (hkeys : ∀ fd ∈ l.fields, l.party ∈ fd.senders l.task → Tags fd → ∀ j ∈ fd.targets l.task l.party,
      b.2.1.pairs.getD (l.keys j) [] = H.keys j) (B : Message G) :
    Alike k X ch w b f L (l.message B) (H.message B) :=
  alike_message l H hS hbare (fun j => (hSec.sent j).1) hSec.seeds (fun hn j hj => hSec.runs (by omega) j hj)
    (fun by' hm hse hn => hSec.audited (by rw [octets_late l by' hm hn] at hse; simpa using hse)) hkeys B
end Msg
end Refine.Helped
