import MoulinMajority.Witness.Runs.ReqLate
import MoulinMajority.Witness.Runs.ReqOut
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem sg0_ne (n : ℕ) : sg0 n ≠ 0 := by
  have h1 : sqrtLow (1 * 1) * sqrtLow (1 * 1) = 1 * 1 := (Up.root_spec 1).2
  rw [mul_one] at h1
  have hne : sqrtLow 1 ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact zero_ne_one h1
  unfold sg0 sgTail
  split_ifs
  · simpa using hne
  · exact one_ne_zero

theorem sg0_gate (n : ℕ) (_h : 30720 ≤ n) : sg0 n = sgTail n := rfl

theorem wide_zero (g : Oracles) : (0 : Vals) ∈ (fixed g drawWideMask).support := by
  rw [drawWideMask, Up.fixed_map, Up.fixed_sample]
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨0, Chain.mem_each fun _ => Chain.zero_value _ Chain.zero_draw _, ?_⟩
  funext k
  simp [Moulin.Engine.nth]

theorem KeyGoes.nofail {g : Oracles} {t : Task G} {S : Finset (Party G)} {own : Party G → OutputShares} {D₀ : Transcript G}
    (h : KeyGoes g t S own D₀) : ∀ n < 5, ∀ j, lq g t S own (keyQ t D₀) n j ≠ .fail := by
  obtain ⟨c1, c3, h⟩ := h
  intro n hn j
  obtain ⟨h1, ⟨oa, ha⟩, h3, hreq⟩ := h j
  interval_cases n
  · obtain ⟨m, k, h, -⟩ := lq_zero_fly g t S own D₀ j
    rw [h]; simp
  · obtain ⟨m, k, h, -⟩ := lq_one_fly g t S own D₀ j
    rw [h]; simp
  · show (lateAt g t S _ _ 2 j).2 ≠ .fail
    rw [lateAt_walk]
    simpa [List.range_succ] using walk_two_fly g t D₀ j _ _ h1
  · show (lateAt g t S _ _ 3 j).2 ≠ .fail
    rw [lateAt_walk]
    simpa [List.range_succ] using walk_three_fly g t D₀ j _ _ _ h1 ha
  · show (lateAt g t S _ _ 4 j).2 ≠ .fail
    rw [lateAt_walk]
    simpa [List.range_succ] using walk_four_fly g t D₀ j _ _ _ _ h1 ha h3 hreq

theorem key_goes_gen (hG : G.Ok) (t : Task G) (ρ : ℕ) (htm : t = .keygen ρ) (ht : t.Ok) (T : Table G) (δ : Row → ℕ → Pair)
    (r : ℕ → Broadcast G) (haud : (r 2).audited = ∅) (N : ℕ) (κ : PrepResult G)
    (hsg : ∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sg0 n) (i : Party G) (hdone : after t i (L t T δ r N) = .done κ)
    (hpad : ∑ j ∈ t.dealers.toFinset, padOver j t.parties (own' t T δ j).streams .online = 0)
    (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) (S : Finset (Party G)) (hS : S.Nonempty) (own : Party G → OutputShares)
    (hown : ∀ j ∈ t.parties, own j = κ.out j (own' t T δ j) + Pi.single .pad (padOver j t.parties (own' t T δ j).streams .online))
    (D₀ : Transcript G) : KeyGoes g t S own D₀ := by
  have htr : t.attempts = 0 := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  exact late_goes G g t S own D₀ hG ht (by rw [htm]; rfl) hk hS hA (zero_out G t ρ _ _ i κ _ own hG htm ht
    (agree_ownOf t T (dithOf t δ)) (replies_true t (own' t T δ) r fun _ => by rw [haud, htr]; exact ⟨rfl, empty_subset _⟩)
    hdone hsg hpad hown)

theorem key_nofail_gen (hG : G.Ok) (t : Task G) (ρ : ℕ) (htm : t = .keygen ρ) (ht : t.Ok) (T : Table G) (δ : Row → ℕ → Pair)
    (r : ℕ → Broadcast G) (haud : (r 2).audited = ∅) (N : ℕ) (κ : PrepResult G)
    (hsg : ∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sg0 n) (i : Party G) (hdone : after t i (L t T δ r N) = .done κ)
    (hpad : ∑ j ∈ t.dealers.toFinset, padOver j t.parties (own' t T δ j).streams .online = 0)
    (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) (S : Finset (Party G)) (hS : S.Nonempty) (own : Party G → OutputShares)
    (hown : ∀ j ∈ t.parties, own j = κ.out j (own' t T δ j) + Pi.single .pad (padOver j t.parties (own' t T δ j).streams .online))
    (D₀ : Transcript G) : ∀ n < 5, ∀ j, lq g t S own (keyQ t D₀) n j ≠ .fail :=
  (key_goes_gen hG t ρ htm ht T δ r haud N κ hsg i hdone hpad g hA S hS own hown D₀).nofail

theorem pad_cancel_all (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (hD : t.dealers.toFinset = t.parties) :
    ∑ j ∈ t.dealers.toFinset, padOver j t.parties (own' t T δ j).streams .online = 0 := by
  rw [← hD]
  exact Find.pads_cancel (agree_ownOf t T (dithOf t δ)) subset_rfl .online
end MoulinMajority.Witness
