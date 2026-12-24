import MoulinMajority.Proof.AlgShift
import MoulinMajority.Witness.Runs.HandNfTop
import MoulinMajority.Witness.Runs.HandsBAll
import MoulinMajority.Witness.Runs.HandsBVal
import MoulinMajority.Witness.Runs.ReqGen
import MoulinMajority.Witness.Runs.RestPlan
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem stores_gen (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G) (i₀ : Party G)
    (hnofail : ∀ n < 5, ∀ j, lq g t S own (keyQ t D₀) n j ≠ .fail) :
    ∃ key : KeyInfo, (∀ j, ∃ m ≤ 5, ∃ sh, Ask.store key sh ∈ (lateAt g t S own (keyQ t D₀) m j).1) ∧
      (∀ j, ∃ m ≤ 5, Ask.report key ∈ (lateAt g t S own (keyQ t D₀) m j).1) ∧ key.committee = t.committee := by
  have hw : ∀ n j, lateAt g t S own (keyQ t D₀) n j =
      walkLog g (keyQ t D₀ j) ((List.range n).map fun m => heardAt g t S own (keyQ t D₀) m j) :=
    fun n j => lateAt_walk g t S _ _ j n
  have hnf : ∀ n < 5, ∀ j, (walkLog g (keyQ t D₀ j)
      ((List.range n).map fun m => heardAt g t S own (keyQ t D₀) m j)).2 ≠ .fail :=
    fun n hn j => by rw [← hw]; exact hnofail n hn j
  set γ := fun m j => heardAt g t S own (keyQ t D₀) m j with hγ
  have e0 : ∀ i j, γ 0 i = γ 0 j := heard_same g t S own (keyQ t D₀) 0 (not_spread_key g t S own D₀ 0 rfl)
  have e1 : ∀ i j, γ 1 i = γ 1 j := heard_same g t S own (keyQ t D₀) 1 (not_spread_key g t S own D₀ 1 rfl)
  have e3 : ∀ i j, γ 3 i = γ 3 j := heard_same g t S own (keyQ t D₀) 3 (not_spread_key g t S own D₀ 3 rfl)
  have hfit1 : ∀ j, ∃ c1, fit G.point t.parties t.f (γ 1 j).2 = some c1 := fun j =>
    fit_one_of g t _ j (γ 0 j) (γ 1 j) (by simpa [List.range_succ] using hnf 2 (by norm_num) j)
  have hfit2 : ∀ j, ∃ oa, fit G.point t.parties t.f (γ 2 j).2 = some oa := fun j => by
    obtain ⟨c1, h1⟩ := hfit1 j
    exact fit_two_of g t _ j (γ 0 j) (γ 1 j) (γ 2 j) h1 (by simpa [List.range_succ] using hnf 3 (by norm_num) j)
  obtain ⟨c1, h1⟩ := hfit1 i₀
  obtain ⟨oa, ha⟩ := hfit2 i₀
  have hnf4 : ∀ j, (walkLog g (keyQ t D₀ j) [γ 0 j, γ 1 j, γ 2 j, γ 3 j]).2 ≠ .fail := fun j => by
    simpa [List.range_succ] using hnf 4 (by norm_num) j
  obtain ⟨key, sh, hlog, hhome⟩ := walk_four_store g t _ i₀ (γ 0 i₀) (γ 1 i₀) (γ 2 i₀) (γ 3 i₀) h1 ha (hnf4 i₀)
  have hsame : ∀ j, walkLog g (keyQ t D₀ j) [γ 0 j, γ 1 j, γ 2 j, γ 3 j] =
      walkLog g (keyQ t D₀ i₀) [γ 0 i₀, γ 1 i₀, γ 2 i₀, γ 3 i₀] := fun j => by
    obtain ⟨ob, hb⟩ := hfit2 j
    rw [e0 j i₀, e1 j i₀, e3 j i₀]
    exact (walk_four_eq g t _ i₀ j (γ 0 i₀) (γ 1 i₀) (γ 2 i₀) (γ 2 j) (γ 3 i₀) h1 ha hb).symm
  refine ⟨key, fun j => ⟨4, by norm_num, sh, ?_⟩, fun j => ⟨5, le_rfl, ?_⟩, hhome⟩
  · rw [hw]; simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append,
      List.cons_append]
    rw [hsame j, hlog]; exact List.mem_singleton_self _
  · rw [hw]; simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append,
      List.cons_append]
    obtain ⟨c1j, h1j⟩ := hfit1 j
    obtain ⟨oaj, haj⟩ := hfit2 j
    rw [walk_five_report g t _ j (γ 0 j) (γ 1 j) (γ 2 j) (γ 3 j) (γ 4 j) h1j haj ((congrArg Prod.fst (hsame j)).trans hlog) (hnf4 j)]
    exact List.mem_singleton_self _

theorem keepOn_eq (hC : G.corrupt = ∅) (ρ : ℕ) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) {N : ℕ} (hN : 2 ≤ N)
    (κ : PrepResult G) (j : Party G) : keepOn ρ T δ r N (fun _ => κ) (fun _ => 0) j = κ.out j (own' (.keygen ρ) T δ j) +
      Pi.single .pad (padOver j (Task.keygen ρ : Task G).parties (own' (.keygen ρ) T δ j).streams .online) := by
  have hN1 : N - 1 + 1 = N := by omega
  simp only [keepOn, entryAt, hN1, own_ge_two (.keygen ρ) T δ r hC hN j, passed_zero (P := []) (by simp)]
  simp

theorem dealers_all (t : Task G) {ρ : ℕ} (htm : t = .keygen ρ) (h : #t.parties ≤ 2 * t.f + 1) : t.dealers.toFinset = t.parties := by
  subst htm
  simp only [Task.dealers]
  rw [List.take_of_length_le (by rw [length_sort]; exact h), sort_toFinset]

theorem key_on (hG : G.Ok) (hC : G.corrupt = ∅) {ρ : ℕ} (t : Task G) (htm : t = .keygen ρ) (ht : t.Ok) (hD : #t.parties ≤ 2 * t.f + 1)
    (r : ℕ → Broadcast G) (hnonce : ∀ j ∈ G.members ρ, (r 0).nonces j = .inl (numbered (Task.keygen ρ : Task G) 0 j) ∧
      ∀ j' i, (r 0).nonces j' = .inl i → i < #(G.members ρ)) (haud : (r 2).audited = ∅)
    (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) :
    ∃ T δ N κ key, KeyEarlyOn ρ T δ r N (fun _ => κ) ∧ KeyLateOn g ρ T δ r N (fun _ => κ) (fun _ => 0) 5 key := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hsig : t.plan.signs = 30984 := by rw [htm]; rfl
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T, hb, hT⟩ := make_values_key shifts hG hC t htm ht (planned G hG t ht (by rw [htm]; rfl)) (make_core_nonempty hC t htm ht.2.1)
    (make_core_sub t htm) hlen δ sg0 sg0_ne
  obtain ⟨N, κ, he⟩ := key_early_on planned hG hC t htm ht T δ r hδ hnonce haud hb
    (program_sure_make t ρ htm _ fun n h1 h2 => (hT n h2).trans (sg0_gate n h1))
  obtain ⟨i, hi⟩ := ht.2.1
  have hnf := key_nofail_gen hG t ρ htm ht T δ r haud N κ hT i (by subst htm; exact he.done i hi)
    (pad_cancel_all t T δ (dealers_all t htm hD)) g hA t.parties ⟨i, hi⟩ (keepOn ρ T δ r N (fun _ => κ) fun _ => 0)
    (fun j _ => by subst htm; exact keepOn_eq hC ρ T δ r he.long κ j) (D t T δ r N)
  obtain ⟨key, hst, hrep, hhome⟩ := stores_gen g t t.parties _ _ i hnf
  subst htm
  exact ⟨T, δ, N, κ, key, he, KeyLateOn.of (fun _ => wide_zero g) (fun n hn j _ => hnf n hn j) (fun j _ => hst j)
    (fun j _ => hrep j) hhome⟩

theorem key_at_two : KeyAtTwo := by
  obtain ⟨T, δ, N, κ, key, he, hl⟩ := key_on (trio_ok 2) rfl (.keygen 0) rfl make_ok_trio2
    (by show #((trio 2).members 0) ≤ _; rw [trio2_card]; rfl) keyReplies2 keyReplies2_nonce rfl Chain.table fun _ _ _ _ => rfl
  exact ⟨_, T, δ, _, N, _, _, 5, key, he, hl⟩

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
  have hnf := key_nofail_gen (trio_ok 1) mk0 0 rfl mk0_ok T δ keyR rfl N κ hT ⟨0, by decide⟩ (he.done _)
    (pad_cancel_all mk0 T δ (dealers_all mk0 rfl (by rw [hold]; rfl))) Chain.table (fun _ _ _ _ => rfl) univ
    ⟨⟨0, by decide⟩, mem_univ _⟩ (keepK T δ keyR N (fun _ => κ) fun _ => 0)
    (fun j _ => keepOn_eq rfl 0 T δ keyR he.long κ j) (D mk0 T δ keyR N)
  obtain ⟨key, hl⟩ := key_late_nofail Chain.table (fun _ => wide_zero _) hnf
  exact ⟨T, δ, keyR, N, _, _, 5, key, he, hl⟩
end MoulinMajority.Witness
