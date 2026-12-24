import MoulinHelped.Witness.Runs.HandNfTop
import MoulinHelped.Witness.Runs.HandsBAll
import MoulinHelped.Witness.Runs.HandsBVal
import MoulinHelped.Witness.Runs.ReqTop
import MoulinHelped.Witness.Runs.RestPlan
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem stores_gen {g : Oracles} {t : Task G} {S : Finset (Party G)} {own : Party G → OutputShares} {D₀ : Transcript G}
    (h : KeyGoes g t S own D₀) :
    ∃ key : KeyInfo, (∀ j, ∃ m ≤ 9, ∃ sh, Ask.store key sh ∈ (lateAt g t S own (keyQ t D₀) m j).1) ∧
      (∀ j, ∃ m ≤ 9, Ask.report key ∈ (lateAt g t S own (keyQ t D₀) m j).1) ∧ key.committee = t.committee := by
  obtain ⟨key, hh, hs, hr⟩ := h.stores
  exact ⟨key, fun j => ⟨8, by norm_num, hs j⟩, fun j => ⟨9, le_rfl, hr j⟩, hh⟩

theorem keepOn_eq (hC : G.corrupt = ∅) (ρ : ℕ) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) {N : ℕ} (hN : 2 ≤ N)
    (κ : PrepResult G) (j : Party G) : keepOn ρ T δ r N (fun _ => κ) (fun _ => 0) j = κ.out j (own' (.keygen ρ) T δ j) +
      Pi.single .pad (padOver j (Task.keygen ρ : Task G).parties (own' (.keygen ρ) T δ j).streams .online) := by
  have hN1 : N - 1 + 1 = N := by omega
  simp only [keepOn, entryAt, hN1, own_ge_two (.keygen ρ) T δ r hC hN j, passed_zero (P := []) (by simp)]
  simp [Task.padSet, Task.receivers, Task.holders]

theorem dealers_all (t : Task G) {ρ : ℕ} (htm : t = .keygen ρ) (h : #t.parties ≤ 2 * t.f + 1) : t.dealers.toFinset = t.parties := by
  subst htm
  have hh : (Task.keygen ρ : Task G).holders = (Task.keygen ρ).parties := rfl
  simp only [Task.dealers, hh]
  rw [List.take_of_length_le (by rw [length_sort]; exact h), sort_toFinset]

theorem key_on (hG : G.Ok) (hC : G.corrupt = ∅) {ρ : ℕ} (t : Task G) (htm : t = .keygen ρ) (ht : t.Ok) (hD : #t.parties ≤ 2 * t.f + 1)
    (r : ℕ → Broadcast G) (hnonce : ∀ j ∈ G.members ρ, (r 0).nonces j = .inl (numbered (Task.keygen ρ : Task G) 0 j) ∧
      ∀ j' i, (r 0).nonces j' = .inl i → i < #(G.members ρ)) (haud : (r 2).audited = ∅)
    (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) :
    ∃ T δ N κ key, KeyEarlyOn ρ T δ r N (fun _ => κ) ∧ KeyLateOn g ρ T δ r N (fun _ => κ) (fun _ => 0) 9 key := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hsig : t.plan.signs = 30984 := by rw [htm]; rfl
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T, hb, hT⟩ := make_values_key shifts hG hC t htm ht (planned G hG t ht (by rw [htm]; rfl)) (make_core_nonempty hC t htm ht.2.1)
    (make_core_sub t htm) hlen δ sg0 sg0_ne
  obtain ⟨N, κ, he⟩ := key_early_on planned hG hC t htm ht T δ r hδ hnonce haud hb
    (program_sure_make t ρ htm _ fun n h1 h2 => (hT n h2).trans (sg0_gate n h1))
  obtain ⟨i, hi⟩ := ht.2.1
  have hgo := key_goes_gen hG t ρ htm ht T δ r haud N κ hT i (by subst htm; exact he.done i hi)
    (pad_cancel_all t T δ (dealers_all t htm hD)) g hA t.parties ⟨i, hi⟩ (keepOn ρ T δ r N (fun _ => κ) fun _ => 0)
    (fun j _ => by subst htm; exact keepOn_eq hC ρ T δ r he.long κ j) (D t T δ r N)
  have hnf := hgo.nofail
  obtain ⟨key, hst, hrep, hhome⟩ := stores_gen hgo
  subst htm
  exact ⟨T, δ, N, κ, key, he, KeyLateOn.of (fun _ => wide_zero g) (fun n hn j _ => hnf n hn j) (fun j _ => hst j)
    (fun j _ => hrep j) hhome⟩

theorem key_at_two : KeyAtTwo := by
  obtain ⟨T, δ, N, κ, key, he, hl⟩ := key_on (trio_ok 2) rfl (.keygen 0) rfl make_ok_trio2
    (by show #((trio 2).members 0) ≤ _; rw [trio2_card]; rfl) keyReplies2 keyReplies2_nonce rfl Chain.table fun _ _ _ _ => rfl
  exact ⟨_, T, δ, _, N, _, _, 9, key, he, hl⟩

theorem hands_rest : Hands := hands_nofail pins key_at_two (hand_nofail_of fun _ _ _ _ _ hk => hk.passed)

theorem key_at_table : KeyAtTable := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hnonce : ∀ j, (keyR 0).nonces j = .inl j.val ∧ ∀ j' i, (keyR 0).nonces j' = .inl i → i < 3 := fun j =>
    ⟨rfl, fun j' i h => by
      simp only [keyR, if_true, Sum.inl.injEq] at h
      have := j'.2; simp [trio] at this; omega⟩
  obtain ⟨T, N, κ, hT, he⟩ := key_early_of' planned shifts sg0 sg0_ne δ hδ keyR hnonce rfl fun t htm T hT =>
    program_sure_make t 0 htm _ fun n h1 h2 => (hT n h2).trans (sg0_gate n h1)
  have hold : mk0.parties = univ := trio_on_zero
  have hgo := key_goes_gen (trio_ok 1) mk0 0 rfl mk0_ok T δ keyR rfl N κ hT ⟨0, by decide⟩ (he.done _)
    (pad_cancel_all mk0 T δ (dealers_all mk0 rfl (by rw [hold]; rfl))) Chain.table (fun _ _ _ _ => rfl) univ
    ⟨⟨0, by decide⟩, mem_univ _⟩ (keepK T δ keyR N (fun _ => κ) fun _ => 0)
    (fun j _ => keepOn_eq rfl 0 T δ keyR he.long κ j) (D mk0 T δ keyR N)
  obtain ⟨key, hl⟩ := key_late_goes (fun _ => wide_zero _) hgo
  exact ⟨T, δ, keyR, N, _, _, 9, key, he, hl⟩
end MoulinHelped.Witness
