import LowerBounds.Votes.Statement.Bits
import LowerBounds.Votes.Proof.Network
import LowerBounds.Votes.Proof.Tuple
/-! In one hop a peer's inbox does not depend on the nonces, so the peers' calls are independent given the rest. -/
noncomputable section
namespace LowerBounds.Votes.Network
open Classical Finset Common MeasureTheory
open scoped ENNReal
variable {N : ℕ} {E X Msg Sig : Type} {C : Chain N (E × (Fin N → X)) Msg Sig} {s : ℕ} (G : Signing C s)

include G in
/-- What a party holds before it is informed does not depend on the nonces. -/
theorem free_uninformed (e : E) (ν ν' : Fin N → X) (t : ℕ) (x : Fin N) (hx : ¬ C.Informed C.calm t x) :
    C.inbox C.calm (e, ν) t x = C.inbox C.calm (e, ν') t x := by
  induction t using Nat.strong_induction_on generalizing x with
  | _ t ih =>
    funext r z
    by_cases hz : z ≠ x ∧ C.calm.arr r z x ≤ t
    · have hi : ¬ C.Informed C.calm r z := fun hi => hx (.relay hi hz.1 hz.2)
      simp only [Chain.inbox, if_pos hz]
      rw [sends_eq, sends_eq, G.fresh e ν ν' z r hi, ih r ((C.calm.later r z x).trans_le hz.2) z hi]
    · simp only [Chain.inbox, if_neg hz]

include G in
/-- In one hop, neither does what a peer holds while its batches can reach the node in time. -/
theorem free_peer (h : C.OneHop) (e : E) (ν ν' : Fin N → X) {x : Fin N} (hx : x ≠ C.P) :
    C.inbox C.calm (e, ν) (C.last x) x = C.inbox C.calm (e, ν') (C.last x) x := by
  funext r z
  by_cases hz : z ≠ x ∧ C.calm.arr r z x ≤ C.last x
  · have hn : {t | C.calm.arr t x C.P ≤ C.D}.Nonempty := by
      by_contra hn
      have h1 := C.calm.later r z x
      have h2 : C.last x = 0 := by rw [Chain.last, Set.not_nonempty_iff_eq_empty.1 hn, csSup_empty, Nat.bot_eq_zero]
      omega
    have hi := quiet C h hx hz.1 hz.2
      (Nat.sSup_mem hn ⟨C.D, fun t ht => ((C.calm.later t x C.P).trans_le ht).le⟩)
    simp only [Chain.inbox, if_pos hz]
    rw [sends_eq, sends_eq, G.fresh e ν ν' z r hi, free_uninformed G e ν ν' r z hi]
  · simp only [Chain.inbox, if_neg hz]

/-- The calls of one view, once the rest is fixed. -/
def calls (e : E) (ν₀ : Fin N → X) : Tuple.Calls N s X Sig where
  ρ := G.ρ e
  sig i k a := G.call e i k (C.inbox C.calm (e, ν₀) (C.last i) i) a
  msg ν i := G.bits e i (C.late i (C.seen (e, ν)))
  found := G.found e

/-- Many signers and few bits seldom come together. -/
theorem few_bits (h : C.OneHop) {p : ℝ≥0∞} (hp : G.Spread p) (r B : ℕ) :
    C.Pr (fun ω => r ≤ (C.signers ω).card ∧ G.received ω ≤ B) ≤ Tuple.bound (N - 2) s r B p := by
  rw [Chain.Pr, G.law, PMF.toOuterMeasure_bind_apply]
  calc _ ≤ ∑' e, G.rest e * Tuple.bound (N - 2) s r B p := ENNReal.tsum_le_tsum fun e => ?_
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  gcongr
  rw [PMF.toOuterMeasure_map_apply, ← card_peers C]
  obtain ⟨ν₀, -⟩ := (each N (G.ρ e)).support_nonempty
  refine le_trans (measure_mono fun ν hν => ?_)
    (Tuple.claim_holds N s r B X Sig (calls G e ν₀) C.peers p fun i k σ => hp e i k _ σ)
  obtain ⟨R, hR, hc⟩ := exists_subset_card_eq hν.1
  have hp' : R ⊆ C.peers := hR.trans (filter_subset _ _)
  refine ⟨R, hp', hc, (sum_le_sum_of_subset hp').trans hν.2, fun i hi => ⟨?_, fun σ hσ => ?_⟩⟩
  · have := (mem_filter.1 (hR hi)).2
    rw [G.reads] at this
    exact nonempty_iff_ne_empty.2 this
  · obtain ⟨k, hk⟩ := G.new e ν i (hp' hi) σ (by rw [G.reads]; exact hσ)
    exact ⟨k, by rw [← hk, free_peer G h e ν ν₀ ((mem_peers C).1 (hp' hi)).1]; rfl⟩

theorem bits_holds : ClaimBits := by
  intro N s T B E X Msg Sig C G ε p h3 hq h1 hV hS hR hp
  refine le_trans (measure_mono (t := {ω | C.accepts ω (C.seen ω) ∧ (C.signers ω).card < T - 2} ∪
    {ω | T - 2 ≤ (C.signers ω).card ∧ G.received ω ≤ B}) fun ω hω => ?_) ((measure_union_le _ _).trans
    (add_le_add (count_holds N _ Msg Sig C T ε h3 hq h1 hV hS hR) (few_bits G h1 hp _ B)))
  exact (lt_or_ge (C.signers ω).card (T - 2)).imp (fun h => ⟨hω.1, h⟩) fun h => ⟨h, hω.2⟩

theorem bitsEach_holds : ClaimBitsEach := by
  intro N s f B E X Msg Sig C G ε η p hN hf h1 hV hS hR hL hp
  have miss : C.μ.toOuterMeasure (⋃ j ∈ C.peers, {ω | j ∉ C.signers ω}) ≤ (N - 2 : ℕ) * (ε + η) := by
    refine (measure_biUnion_finset_le _ _).trans ((sum_le_card_nsmul _ _ (ε + η) fun j hj =>
      each_holds N _ Msg Sig C f ε η hN hf h1 hV hS hR hL j hj).trans (le_of_eq ?_))
    rw [card_peers, nsmul_eq_mul]
  refine le_trans (measure_mono (t := (⋃ j ∈ C.peers, {ω | j ∉ C.signers ω}) ∪
    {ω | N - 2 ≤ (C.signers ω).card ∧ G.received ω ≤ B}) fun ω hω => ?_) ((measure_union_le _ _).trans
    (add_le_add miss (few_bits G h1 hp _ B)))
  by_cases ha : C.peers ⊆ C.signers ω
  · exact Or.inr ⟨card_peers C ▸ card_le_card ha, hω⟩
  · obtain ⟨j, hj, hn⟩ := not_subset.1 ha
    exact Or.inl (Set.mem_biUnion (mem_coe.2 hj) hn)

theorem row_le (n r B a : ℕ) (h1 : n.descFactorial r / r.factorial * ((B + r).descFactorial r / r.factorial) ≤ 2 ^ a)
    (h2 : a + 26 * r + B + 41 ≤ 25600 * r) : Tuple.bound n (2 ^ 16) r B (2 ^ 10 / 2 ^ 25600) ≤ 1 / 2 ^ 40 := by
  refine Tuple.bytes_le (N := n + 2) (le_trans ?_ (Nat.pow_le_pow_right (by norm_num) h2)) rfl
  rw [← Nat.choose_eq_descFactorial_div_factorial, ← Nat.choose_eq_descFactorial_div_factorial] at h1
  calc OneHop.ways (n + 2) r B * 2 ^ 40 = n.choose r * (B + r).choose r * 2 ^ (26 * r + B + 41) := by
        rw [OneHop.ways, Nat.add_sub_cancel, ← pow_mul, ← pow_mul]
        ring
    _ ≤ 2 ^ a * 2 ^ (26 * r + B + 41) := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (a + 26 * r + B + 41) := by ring

theorem table_holds : ClaimTable := by
  intro row hrow
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_le 23 15 383312 257 (by decide +kernel) (by norm_num)
  · exact row_le 35 23 587760 401 (by decide +kernel) (by norm_num)
  · exact row_le 62 41 1047776 717 (by decide +kernel) (by norm_num)
  · exact row_le 98 65 1661136 1133 (by decide +kernel) (by norm_num)
  · exact row_le 23 23 587792 369 (by decide +kernel) (by norm_num)
  · exact row_le 35 35 894488 561 (by decide +kernel) (by norm_num)
  · exact row_le 62 62 1584552 995 (by decide +kernel) (by norm_num)
  · exact row_le 98 98 2504632 1579 (by decide +kernel) (by norm_num)

end LowerBounds.Votes.Network
