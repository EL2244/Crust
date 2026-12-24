import MoulinHelped.Witness.Runs.CorruptStart
import MoulinHelped.Witness.Runs.Find2Calm
import MoulinHelped.Witness.Runs.RestCoin
import MoulinHelped.Witness.Runs.RestQuadTable
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon CalmC coinSign coinSign_ne numberedC own' L)
variable {G : Setup}

def batchRepliesC (t : Task G) (base : ℕ) : ℕ → Broadcast G := fun n => if n = 0 then
  { nonces := fun j => if j ∈ hon t then .inl (numberedC t base j) else .inr 0 } else if n = 2 then { audited := range 4 } else {}

theorem batchRepliesC_nonce (t : Task G) (base : ℕ) : ∀ j ∈ hon t, (batchRepliesC t base 0).nonces j = .inl (numberedC t base j) ∧
    ∀ j' i, (batchRepliesC t base 0).nonces j' = .inl i → i < base + #(hon t) := by
  intro j hj
  refine ⟨by simp [batchRepliesC, hj], fun j' i h => ?_⟩
  by_cases hj' : j' ∈ hon t
  · simp only [batchRepliesC, if_true, hj', Sum.inl.injEq] at h
    subst h
    have := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 hj')
    rw [length_sort] at this
    simp only [numberedC]; omega
  · simp [batchRepliesC, hj'] at h

theorem batchRepliesC_audit (t : Task G) (base : ℕ) (h4 : t.attempts = 4) :
    #(batchRepliesC t base 2).audited = t.attempts ∧ (batchRepliesC t base 2).audited ⊆ range (2 * t.attempts) := by
  rw [h4]; refine ⟨by simp [batchRepliesC], ?_⟩
  simp only [batchRepliesC, show (2 : ℕ) ≠ 0 by omega, if_false, if_true]
  intro x hx; simp only [mem_range] at hx ⊢; omega

theorem batch_table (hG : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {K : Size} (t : Task G) (htb : t = .batch S key K)
    (ht : t.Ok) (hk : t.slots = 0) (δ : Row → ℕ → Pair) :
    ∃ T : Table G, (∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) ∧ (∀ i j, T i j .online = 0) ∧
      ¬ Find.Bad t (Find.totals t (own' t T δ)) ∧ ∀ n < t.plan.signs, Find.totals t (own' t T δ) false n = coinSign n := by
  have hn : t.receivers = ∅ := by subst htb; rfl
  obtain ⟨T, hT, hl, htot⟩ := exists_totalsC shifts hG t ht hn (planned G hG t ht hk) δ
    (fun n => if n < t.plan.signs then coinSign n else 0)
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htb; show _ ≤ _ + _ + 32 + _ + _; omega
  refine ⟨T, hT, hl, not_bad_of _ ht _ (fun n hn' => ?_) (fun c hc => ?_), fun n hn' => ?_⟩
  · rw [htot n (by omega), if_pos hn']; exact coinSign_ne n
  · rw [htot (t.plan.signs + t.plan.masks + 16 + c) (by omega), if_neg (by omega)]
  · rw [htot n (by omega), if_pos hn']

theorem batch_earlyC (hG : G.Ok) (t : Task G) (ht : t.Ok) (hK : 0 < t.attempts) (hn : t.receivers = ∅) (T : Table G)
    (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0)
    (haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts))
    (hb : ¬ Find.Bad t (Find.totals t (own' t T δ))) (hk : t.slots = 0 := by first | rfl | assumption) :
    ∃ N κ, 1 < N ∧ N ≤ 30 ∧ CalmC t T δ r N ∧ (∀ j ∈ t.parties, Witness.after t j (L t T δ r N) = .done κ) ∧
      ∀ n < N, ∀ j ∈ t.parties, ∀ κ', Witness.after t j (L t T δ r n) ≠ .done κ' := by
  obtain ⟨N, κ, hN, hd, hmin⟩ := batch_first planned hG t ht hK T δ r haud hb
  obtain ⟨i₀, hi₀⟩ := ht.2.1
  have h1 : 1 < N := by
    by_contra h
    have hd₀ := hd i₀ hi₀
    interval_cases N
    · obtain ⟨k, hk'⟩ := after_zero t T δ r i₀; rw [hk'] at hd₀; cases hd₀
    · obtain ⟨k, hk'⟩ := after_one t T δ r i₀; rw [hk'] at hd₀; cases hd₀
  exact ⟨N, κ, h1, hN, calm_of_firstC t T δ r hT hn (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1)
    (fun n hn' j hj => hmin n hn' j (mem_sdiff.1 hj).1), hd, hmin⟩
end MoulinHelped.Fast.Witness
