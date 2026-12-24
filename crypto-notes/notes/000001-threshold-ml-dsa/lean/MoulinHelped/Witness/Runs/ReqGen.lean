import MoulinHelped.Witness.Runs.ReqLate
import MoulinHelped.Witness.Runs.ReqOut
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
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

theorem wide_zero (g : Oracles) : (0 : MoulinMajority.Vals) ∈ (fixed g drawWideMask).support := by
  rw [drawWideMask, Up.fixed_map, Up.fixed_sample]
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨0, Chain.mem_each fun _ => Chain.zero_value _ Chain.zero_draw _, ?_⟩
  funext k
  simp [Moulin.Engine.nth]

theorem KeyGoes.nofail {g : Oracles} {t : Task G} {S : Finset (Party G)} {own : Party G → OutputShares} {D₀ : Transcript G}
    (h : KeyGoes g t S own D₀) : ∀ n < 9, ∀ j, lq g t S own (keyQ t D₀) n j ≠ .fail := by
  obtain ⟨c1, c3, c4, c5, c6, c7, h⟩ := h
  intro n hn j
  obtain ⟨h1, ⟨oa, ha⟩, h3, hreq, h4, h5, h6, h7, hz⟩ := h j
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
  · show (lateAt g t S _ _ 5 j).2 ≠ .fail
    rw [lateAt_walk]
    simpa [List.range_succ] using walk_five_fly g t D₀ j _ _ _ _ _ h1 ha h3 hreq h4
  · show (lateAt g t S _ _ 6 j).2 ≠ .fail
    rw [lateAt_walk]
    simpa [List.range_succ] using walk_six_fly g t D₀ j _ _ _ _ _ _ h1 ha h3 hreq h4 h5
  · show (lateAt g t S _ _ 7 j).2 ≠ .fail
    rw [lateAt_walk]
    simpa [List.range_succ] using walk_seven_fly g t D₀ j _ _ _ _ _ _ _ h1 ha h3 hreq h4 h5 h6
  · show (lateAt g t S _ _ 8 j).2 ≠ .fail
    rw [lateAt_walk]
    simpa [List.range_succ] using (walk_eight g t D₀ j _ _ _ _ _ _ _ _ h1 ha h3 hreq h4 h5 h6 h7 hz).2.1

theorem KeyGoes.stores {g : Oracles} {t : Task G} {S : Finset (Party G)} {own : Party G → OutputShares} {D₀ : Transcript G}
    (h : KeyGoes g t S own D₀) : ∃ key : KeyInfo, key.committee = t.committee ∧
      (∀ j, ∃ sh, Ask.store key sh ∈ (lateAt g t S own (keyQ t D₀) 8 j).1) ∧
      ∀ j, Ask.report key ∈ (lateAt g t S own (keyQ t D₀) 9 j).1 := by
  obtain ⟨c1, c3, c4, c5, c6, c7, h⟩ := h
  refine ⟨keyMade t c1 c3, rfl, fun j => ⟨keyTagged (heardAt g t S own (keyQ t D₀) 0 j).1.sum, ?_⟩, fun j => ?_⟩ <;>
    obtain ⟨h1, ⟨oa, ha⟩, h3, hreq, h4, h5, h6, h7, hz⟩ := h j <;>
    rw [lateAt_walk] <;> simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append, List.cons_append]
  · rw [(walk_eight g t D₀ j _ _ _ _ _ _ _ _ h1 ha h3 hreq h4 h5 h6 h7 hz).1]; exact List.mem_singleton_self _
  · rw [(walk_eight g t D₀ j _ _ _ _ _ _ _ _ h1 ha h3 hreq h4 h5 h6 h7 hz).2.2]; exact List.mem_singleton_self _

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

theorem pad_cancel_all (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (hD : t.dealers.toFinset = t.parties) :
    ∑ j ∈ t.dealers.toFinset, padOver j t.parties (own' t T δ j).streams .online = 0 := by
  rw [← hD]
  exact Find.pads_cancel (agree_ownOf t T (dithOf t δ)) subset_rfl .online
end MoulinHelped.Witness
