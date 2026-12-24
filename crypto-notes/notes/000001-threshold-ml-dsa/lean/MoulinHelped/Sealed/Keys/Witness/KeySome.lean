import MoulinHelped.Sealed.Keys.Witness.Once
import MoulinHelped.Witness.Runs.RestKey
import MoulinHelped.Witness.Runs.MoreZero
/-! # The course of a key generation that ends with the key 0 -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Witness hiding honest Keys Ready Signs Hands Stored Named
open MoulinHelped.Witness.More
open Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora X)

/-- The course of a key generation in committee 0 that ends with shares of the key 0. -/
theorem key_some {G : Setup} (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) (htm : t = .keygen 0) (ht : t.Ok) (hD : #t.parties ≤ 2 * t.f + 1) (r : ℕ → Broadcast G)
    (hnonce : ∀ j ∈ G.members 0, (r 0).nonces j = .inl (numbered (Task.keygen 0 : Task G) 0 j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < #(G.members 0))
    (haud : (r 2).audited = ∅) (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) : ∃ T δ N κ key u, ∃ c : ℕ → Vals, let D₀ := D t T δ r N
    KeyEarlyOn 0 T δ r N (fun _ => κ) ∧
    (∀ j ∈ t.parties, u j = κ.out j (own' t T δ j) + Pi.single .pad (padOver j t.parties (own' t T δ j).streams .online)) ∧ (∀ j ∉ t.parties, u j = 0) ∧
    LCalm g t t.parties u (keyQ t D₀) 9 ∧ key.committee = t.committee ∧ key.t = 0 ∧
    (∀ j, Ask.store key (shareOf (firstLate g t t.parties u D₀)) ∈ (lateAt g t t.parties u (keyQ t D₀) 8 j).1) ∧
    cut (5912, 2608) (c 0) = c 0 ∧ ∀ j ∈ t.parties, shareOf (firstLate g t t.parties u D₀) (u j) = curve t.f c (G.point j) := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  obtain ⟨T, hb, hT⟩ := make_values_key shifts hG hC t htm ht (planned G hG t ht hk) (make_core_nonempty hC t htm ht.2.1)
    (make_core_sub t htm) hlen δ sg0 sg0_ne
  obtain ⟨N, κ, he⟩ := key_early_on planned hG hC t htm ht T δ r hδ hnonce haud hb
    (program_sure_make t 0 htm _ fun n h1 h2 => (hT n h2).trans (sg0_gate n h1))
  obtain ⟨i, hi⟩ := ht.2.1
  let u (j) : OutputShares := if j ∈ t.parties then κ.out j (own' t T δ j) + Pi.single .pad (padOver j t.parties (own' t T δ j).streams .online) else 0
  have hz : ZeroKeep t u := Witness.zero_out _ t 0 _ _ i κ _ _ hG htm ht (agree_ownOf t T (dithOf t δ))
    (replies_true t (own' t T δ) r (fun _ => by rw [haud, htm]; exact ⟨rfl, empty_subset _⟩) hk) (by subst htm; exact he.done i hi) hT
    (pad_cancel_all t T δ (dealers_all t htm hD)) fun j m => if_pos m
  have hnf := (late_goes _ g t t.parties _ (D t T δ r N) hG ht hn hk ht.2.1 hA hz).nofail
  obtain ⟨key, home, -, t0, hst, -⟩ := store_T g t t.parties _ (D t T δ r N) hG ht hn ht.2.1 hA hz hk
  obtain ⟨c, -, -, hc⟩ := share_zero g t t.parties _ (D t T δ r N) hG ht hn hz hk
  refine ⟨T, δ, N, κ, key, u, fun k => cut (5912, 2608) (c k), he, fun j m => if_pos m, fun j m => if_neg m, lcalm_key t g _ _ 9 (fun n hn j _ => fly_of_nofail t g _ _ _ hn j (hnf n hn j))
    fun n _ i _ j _ _ _ _ _ hi hj => align_key t g _ _ _ n i j hi hj, home, t0, hst, by rw [cut_cut]; rfl, fun j m => ?_⟩
  have e : ∀ x : Vals, cut (5912, 2608) x = cutL (5912, 2608) x := fun _ => rfl
  have s : shareOf (firstLate g t t.parties u (D t T δ r N)) (u j) = cut (5912, 2608) (shareOf (firstLate g t t.parties u (D t T δ r N)) (u j)) := by
    simp only [shareOf, keyTagged, cut_cut, min_self]
  rw [s, hc j m]
  simp only [curve, e, map_sum, map_smul]
end MoulinHelped.Sealed.Keys.Seen
