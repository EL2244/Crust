import LowerBounds.Votes.Statement.Network
/-! The schedule that holds the proposals to all peers outside `K`, and all that informed parties send,
but for the batches of `K` to the node. -/
noncomputable section
namespace LowerBounds.Votes.Network
open Classical Finset MeasureTheory
open scoped ENNReal
variable {N : ℕ} {Ω Msg Sig : Type} (C : Chain N Ω Msg Sig)

theorem sends_eq (S : Schedule N) (ω : Ω) (t : ℕ) (x y : Fin N) :
    C.sends S ω t x y = C.code ω x t (C.inbox S ω t x) y := by
  rw [Chain.sends]
  congr 1

theorem mem_peers {i : Fin N} : i ∈ C.peers ↔ i ≠ C.P ∧ i ≠ C.l := by simp [Chain.peers]

theorem card_peers : C.peers.card = N - 2 := by
  rw [Chain.peers, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair C.ne]

/-- In one hop, nothing that the leader sends once it is informed arrives in time. -/
theorem leader_late (h : C.OneHop) {t : ℕ} {y : Fin N} (hi : C.Informed C.calm t y) (hy : y = C.l) (z : Fin N) :
    C.D < C.calm.arr t y z := by
  cases hi with
  | proposal h1 _ _ => exact absurd hy h1
  | relay hx hne harr => subst hy; exact h _ _ _ _ z hx hne C.ne.symm hne.symm harr

/-- In one hop, if a party other than `P` gets a batch through in time, all that it held came from parties that were
not informed. -/
theorem quiet (h : C.OneHop) {s t : ℕ} {z x w : Fin N} (hx : x ≠ C.P) (hz : z ≠ x) (ha : C.calm.arr s z x ≤ t)
    (ht : C.calm.arr t x w ≤ C.D) : ¬ C.Informed C.calm s z := by
  intro hi
  by_cases hl : z = C.l
  · have h1 := leader_late C h hi hl x
    have h2 := C.calm.later t x w
    omega
  · have := h s t z x w hi hl hx hz.symm ha
    omega

/-- The batches that the network holds back. -/
def Held (K : Finset (Fin N)) (s : ℕ) (x y : Fin N) : Prop :=
  (x = C.l ∧ y ∉ K ∧ y ≠ C.P ∧ y ≠ C.l ∧ C.start y ≤ s) ∨
    (C.Informed C.calm s x ∧ x ≠ C.l ∧ (y ≠ C.P ∨ x ∉ K))

/-- The schedule for `K`: held batches arrive after time `D`, and all others as in the calm run. -/
def hold (K : Finset (Fin N)) : Schedule N where
  arr s x y := if Held C K s x y then max (C.calm.arr s x y) (C.D + 1) else C.calm.arr s x y
  later s x y := by
    have := C.calm.later s x y
    split_ifs <;> omega

variable {C} {K : Finset (Fin N)}

theorem le_hold (s : ℕ) (x y : Fin N) : C.calm.arr s x y ≤ (hold C K).arr s x y := by
  simp only [hold]
  split_ifs <;> omega

theorem held_late {s : ℕ} {x y : Fin N} (h : Held C K s x y) : C.D < (hold C K).arr s x y := by
  simp only [hold, if_pos h]
  omega

theorem slot_none {ω : Ω} {t s : ℕ} {x z : Fin N} (h : ¬ (z ≠ x ∧ C.calm.arr s z x ≤ t)) :
    C.inbox (hold C K) ω t x s z = C.inbox C.calm ω t x s z := by
  have h' : ¬ (z ≠ x ∧ (hold C K).arr s z x ≤ t) := fun e => h ⟨e.1, (le_hold s z x).trans e.2⟩
  simp only [Chain.inbox, if_neg h, if_neg h']

theorem slot_eq {ω : Ω} {t s : ℕ} {x z : Fin N} (h : ¬ Held C K s z x)
    (e : C.inbox (hold C K) ω s z = C.inbox C.calm ω s z) :
    C.inbox (hold C K) ω t x s z = C.inbox C.calm ω t x s z := by
  have ha : (hold C K).arr s z x = C.calm.arr s z x := by simp only [hold, if_neg h]
  simp only [Chain.inbox, ha]
  rw [sends_eq, sends_eq, e]

/-- A party that is not yet informed in the calm run sees the same in both runs. -/
theorem same_uninformed (ω : Ω) (t : ℕ) (x : Fin N) (hx : ¬ C.Informed C.calm t x) :
    C.inbox (hold C K) ω t x = C.inbox C.calm ω t x := by
  induction t using Nat.strong_induction_on generalizing x with
  | _ t ih =>
    funext s z
    by_cases hz : z ≠ x ∧ C.calm.arr s z x ≤ t
    · have hi : ¬ C.Informed C.calm s z := fun hi => hx (.relay hi hz.1 hz.2)
      refine slot_eq ?_ (ih s ((C.calm.later s z x).trans_le hz.2) z hi)
      rintro (⟨rfl, -, -, h3, h4⟩ | ⟨h2, -⟩)
      · exact hx (.proposal h3 h4 hz.2)
      · exact hi h2
    · exact slot_none hz

/-- A party of `K` sees the same in both runs, as long as its batches can arrive in time. -/
theorem same_of_mem (h : C.OneHop) (hK : K ⊆ C.peers) (ω : Ω) {t : ℕ} {x w : Fin N} (ht : C.calm.arr t x w ≤ C.D)
    (hx : x ∈ K) :
    C.inbox (hold C K) ω t x = C.inbox C.calm ω t x := by
  funext s z
  by_cases hz : z ≠ x ∧ C.calm.arr s z x ≤ t
  · have hi := quiet C h ((mem_peers C).1 (hK hx)).1 hz.1 hz.2 ht
    refine slot_eq ?_ (same_uninformed ω s z hi)
    rintro (⟨-, h1, -⟩ | ⟨h2, -⟩)
    · exact h1 hx
    · exact hi h2
  · exact slot_none hz

theorem seen_hold (h : C.OneHop) (hK : K ⊆ C.peers) (ω : Ω) :
    C.inbox (hold C K) ω C.D C.P = C.without (C.peers \ K) (C.seen ω) := by
  funext s z
  by_cases hW : z ∈ C.peers \ K ∧ C.Informed C.calm s z
  · have := held_late (y := C.P) (Or.inr ⟨hW.2, ((mem_peers C).1 (mem_sdiff.1 hW.1).1).2,
      Or.inr (mem_sdiff.1 hW.1).2⟩)
    simp only [Chain.without, if_pos hW, Chain.inbox]
    rw [if_neg (by omega)]
  · simp only [Chain.without, if_neg hW, Chain.seen]
    by_cases hz : z ≠ C.P ∧ C.calm.arr s z C.P ≤ C.D
    · refine slot_eq (fun e => e.elim (fun e => e.2.2.1 rfl) fun e => hW ⟨mem_sdiff.2
        ⟨(mem_peers C).2 ⟨hz.1, e.2.1⟩, e.2.2.resolve_left fun e => e rfl⟩, e.1⟩) ?_
      by_cases hi : C.Informed C.calm s z
      · have hl : z ≠ C.l := fun e => absurd (leader_late C h hi e C.P) (not_lt.2 hz.2)
        have hp : z ∈ C.peers := (mem_peers C).2 ⟨hz.1, hl⟩
        exact same_of_mem h hK ω hz.2 (by by_contra hn; exact hW ⟨mem_sdiff.2 ⟨hp, hn⟩, hi⟩)
      · exact same_uninformed ω s z hi
    · exact slot_none hz

theorem informed_calm {t : ℕ} {y : Fin N} (hi : C.Informed (hold C K) t y) : C.Informed C.calm t y := by
  induction hi with
  | proposal h1 h2 h3 => exact .proposal h1 h2 ((le_hold _ _ _).trans h3)
  | relay _ h2 h3 ih => exact .relay ih h2 ((le_hold _ _ _).trans h3)

theorem informed_hold (h : C.OneHop) {y : Fin N} (hi : C.Informed (hold C K) C.D y) : y ∈ K ∨ y = C.P := by
  by_contra hn
  push Not at hn
  cases hi with
  | proposal h1 h2 h3 => exact absurd (held_late (Or.inl ⟨rfl, hn.1, hn.2, h1, h2⟩)) (not_lt.2 h3)
  | @relay s _ x _ hx h2 h3 =>
    have hl : x ≠ C.l := fun e => absurd (leader_late C h (informed_calm hx) e y)
      (not_lt.2 ((le_hold s x y).trans h3))
    exact absurd (held_late (Or.inr ⟨informed_calm hx, hl, Or.inl hn.2⟩)) (not_lt.2 h3)

theorem runs_holds : ClaimRuns := fun _ _ _ _ C h K hK =>
  ⟨hold C K, fun _ hi => informed_hold h hi, seen_hold h hK⟩

/-- In the run for `K` fewer than `T` parties have voted. -/
theorem safe_without {T : ℕ} {ε : ℝ≥0∞} (h : C.OneHop) (hV : C.VotesInformed) (hS : C.Safe T ε) (hK : K ⊆ C.peers)
    (hc : K.card + 2 < T) : C.Pr (fun ω => C.accepts ω (C.without (C.peers \ K) (C.seen ω))) ≤ ε := by
  simp only [← seen_hold h hK]
  refine hS (hold C K) fun ω => lt_of_le_of_lt (card_le_card (t := insert C.P (insert C.l K)) ?_) ?_
  · intro x hx
    by_cases hl : x = C.l
    · simp [hl]
    · rcases informed_hold h (hV _ ω x hl (mem_filter.1 hx).2) with e | e <;> simp [e]
  · have h1 := card_insert_le C.P (insert C.l K)
    have h2 := card_insert_le C.l K
    omega

theorem drop_one (h : C.ReadsSignatures) {ω : Ω} {W : Finset (Fin N)} {i : Fin N} (hi : i ∈ C.peers) (hW : i ∉ W)
    (h0 : C.recovers ω i (C.late i (C.seen ω)) = ∅) (ha : C.accepts ω (C.without W (C.seen ω))) :
    C.accepts ω (C.without (insert i W) (C.seen ω)) := by
  have e : C.late i (C.without W (C.seen ω)) = C.late i (C.seen ω) := by
    funext s
    simp [Chain.late, Chain.without, hW]
  convert h ω _ i hi e (by rw [e]; exact h0) ha using 1
  funext s z
  by_cases h1 : z = i <;> by_cases h2 : C.Informed C.calm s z <;> simp_all [Chain.without]

theorem drop (h : C.ReadsSignatures) {ω : Ω} (ha : C.accepts ω (C.seen ω)) (W : Finset (Fin N))
    (hW : ∀ i ∈ W, i ∈ C.peers ∧ C.recovers ω i (C.late i (C.seen ω)) = ∅) :
    C.accepts ω (C.without W (C.seen ω)) := by
  induction W using Finset.induction_on with
  | empty =>
    convert ha using 1
    funext s z
    simp [Chain.without]
  | insert a W haW ih =>
    exact drop_one h (hW a (mem_insert_self _ _)).1 haW (hW a (mem_insert_self _ _)).2
      (ih fun i hi => hW i (mem_insert_of_mem hi))

theorem count_holds : ClaimCount := by
  intro N Ω Msg Sig C T ε h3 hq h1 hV hS hR
  have cover : {ω | C.accepts ω (C.seen ω) ∧ (C.signers ω).card < T - 2} ⊆
      ⋃ K ∈ C.peers.powersetCard (T - 3), {ω | C.accepts ω (C.without (C.peers \ K) (C.seen ω))} := by
    rintro ω ⟨ha, hc⟩
    obtain ⟨K, k1, k2, k3⟩ := exists_subsuperset_card_eq (s := C.signers ω) (t := C.peers) (n := T - 3)
      (filter_subset _ _) (by omega) (by rw [card_peers]; omega)
    refine Set.mem_biUnion (mem_coe.2 (mem_powersetCard.2 ⟨k2, k3⟩)) ?_
    exact drop hR ha (C.peers \ K) fun i hi => ⟨(mem_sdiff.1 hi).1, by
      by_contra hne
      exact (mem_sdiff.1 hi).2 (k1 (mem_filter.2 ⟨(mem_sdiff.1 hi).1, hne⟩))⟩
  refine ((measure_mono cover).trans (measure_biUnion_finset_le _ _)).trans ?_
  refine (sum_le_card_nsmul _ _ ε fun K hK => ?_).trans (le_of_eq ?_)
  · obtain ⟨k1, k2⟩ := mem_powersetCard.1 hK
    exact safe_without h1 hV hS k1 (by omega)
  · rw [card_powersetCard, card_peers, nsmul_eq_mul]

theorem each_holds : ClaimEach := by
  intro N Ω Msg Sig C f ε η hN hf h1 hV hS hR hL j hj
  have hc : C.peers.card = N - 2 := card_peers C
  obtain ⟨F, hF, hFc⟩ := exists_subset_card_eq (s := C.peers.erase j) (n := f)
    (by rw [card_erase_of_mem hj, hc]; omega)
  have hFp : F ⊆ C.peers := hF.trans (erase_subset _ _)
  have hjF : j ∉ F := fun h => (notMem_erase j C.peers) (hF h)
  have hW : insert j F ⊆ C.peers := insert_subset hj hFp
  have hK : (C.peers \ insert j F).card + 2 < 2 * f + 1 := by
    rw [card_sdiff_of_subset hW, card_insert_of_notMem hjF, hc, hFc]
    omega
  have hs := safe_without h1 hV hS sdiff_subset hK
  rw [Finset.sdiff_sdiff_eq_self hW] at hs
  have cover : {ω | j ∉ C.signers ω} ⊆ {ω | C.accepts ω (C.without (insert j F) (C.seen ω))} ∪
      {ω | ¬ C.accepts ω (C.without F (C.seen ω))} := by
    intro ω hω
    by_cases ha : C.accepts ω (C.without F (C.seen ω))
    · exact Or.inl (drop_one hR hj hjF (by by_contra hne; exact hω (mem_filter.2 ⟨hj, hne⟩)) ha)
    · exact Or.inr ha
  exact (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add hs (hL F hFp hFc)))

end LowerBounds.Votes.Network
