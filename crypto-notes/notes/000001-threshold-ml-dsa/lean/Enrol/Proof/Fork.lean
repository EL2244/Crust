import Enrol.Proof.Step
import Enrol.Statement.Fork

/-! One shift for all runs from the first sharing, and its use along the stages of an adversary. -/

namespace Enrol

open Polynomial Finset

variable {F P Q ι : Type} [Field F] [DecidableEq P] [DecidableEq Q]

theorem stepShift_known (A : Old F P) (com : Committee F Q) (dealers : Finset P) (E : Reads P Q)
    (Y : Finset Q) (U : F[X]) (w : F) {k : Q} {j : P} (hk : E.knows k j) :
    stepShift A com dealers E Y U w k j = 0 := by
  unfold stepShift
  split_ifs with hm
  · rcases (show j ∈ E.old ∨ (k ∈ E.new ∨ k ∈ E.opened j) from hk) with hj | hk' | hk'
    · rw [stepG_old A com dealers E Y U hj, eval_zero, mul_zero]
    · rw [stepG_known A com dealers E Y U hm (Or.inl hk'), mul_zero]
    · rw [stepG_known A com dealers E Y U hm (Or.inr (Or.inl hk')), mul_zero]
  · rfl

theorem stepShift_same (A : Old F P) {c c' : Committee F Q} (h : c.Same c') {D D' : Finset P}
    (E : Reads P Q) (Y : Finset Q) (U : F[X]) (w : F) {k : Q} {j : P} (hj : j ∈ D) (hj' : j ∈ D')
    (hk : k ∈ c.members) : stepShift A c D E Y U w k j = stepShift A c' D' E Y U w k j := by
  obtain ⟨hm, hy, hT⟩ := h
  have hk' : k ∈ c'.members := hm ▸ hk
  have hkn : knownWith c E Y j = knownWith c' E Y j := by simp only [knownWith, hm]
  have hv : vanisher (knownWith c E Y j) c.y = vanisher (knownWith c' E Y j) c'.y := by
    rw [← hkn]
    exact prod_congr rfl fun i hi => by rw [hy i (knownWith_subset c E Y j hi)]
  have hl : j ∈ lostWith c D E Y ↔ j ∈ lostWith c' D' E Y := by
    simp only [lostWith, mem_union, mem_filter, hj, hj', hkn, hT]
  simp only [stepShift, stepG, if_pos hk, if_pos hk', hj, hj', hl, hv, hy k hk]

section Fork

variable [Fintype ι] (A : Old F P) (com : ι → Committee F Q) (dealers : ι → Finset P) (E : Reads P Q)

open Classical in
/-- The shift for all runs: `w U` on the first sharing, where `U` is zero at the parties lost in some
run, and on each pad the shift of a run that it serves. -/
noncomputable def forkShift (w : F) : Coins A Q :=
  (higher (A.T - 1) (C w * vanisher (lostAll com dealers E) A.x),
   fun k j => if h : ∃ i, j ∈ dealers i ∧ k ∈ (com i).members then
     stepShift A (com h.choose) (dealers h.choose) E ∅ (vanisher (lostAll com dealers E) A.x) w k j
     else 0)

theorem forkShift_known (w : F) {k : Q} {j : P} (hk : E.knows k j) :
    (forkShift A com dealers E w).2 k j = 0 := by
  simp only [forkShift]
  split_ifs with h
  · exact stepShift_known A _ _ E ∅ _ w hk
  · rfl

theorem lostAll_root (i : ι) {j : P} (hj : j ∈ lost (com i) (dealers i) E) :
    (vanisher (lostAll com dealers E) A.x).eval (A.x j) = 0 :=
  vanisher_eval_root _ _ (mem_biUnion.2 ⟨i, mem_univ i, hj⟩) (A.x_ne j)

theorem forkShift_at (h1 : OneCommittee com dealers E) (w : F) (i : ι) {k : Q} {j : P} (hj : j ∈ dealers i)
    (hk : k ∈ (com i).members) :
    (forkShift A com dealers E w).2 k j
      = w * (stepG A (com i) (dealers i) E ∅ (vanisher (lostAll com dealers E) A.x) j).eval ((com i).y k) := by
  have h : ∃ i, j ∈ dealers i ∧ k ∈ (com i).members := ⟨i, hj, hk⟩
  have e : stepShift A (com h.choose) (dealers h.choose) E ∅ (vanisher (lostAll com dealers E) A.x) w k j
      = stepShift A (com i) (dealers i) E ∅ (vanisher (lostAll com dealers E) A.x) w k j := by
    by_cases hkn : E.knows k j
    · rw [stepShift_known A _ _ E ∅ _ w hkn, stepShift_known A _ _ E ∅ _ w hkn]
    · exact stepShift_same A (h1 _ i j k h.choose_spec.1 hj h.choose_spec.2 hk hkn) E ∅ _ w
        h.choose_spec.1 hj h.choose_spec.2
  simp only [forkShift, dif_pos h]
  rw [e, stepShift, if_pos hk]

/-- The shift keeps the view of each run, and of each earlier form of it with fewer deals and reads. -/
theorem forkShift_view (h1 : OneCommittee com dealers E) (h : (lostAll com dealers E).card < A.T) (w : F)
    (i : ι) (c : Committee F Q) (D : Finset P) (E' : Reads P Q) (hD : D ⊆ dealers i)
    (hc : D.Nonempty → com i = c) (hold : E'.old ⊆ E.old) (hkn : ∀ k j, E'.knows k j → E.knows k j)
    (s : F) (a : Fin (A.T - 1) → F) (pad : Q → P → F) :
    view A c D E' (s + w) (a + (forkShift A com dealers E w).1) (pad + (forkShift A com dealers E w).2)
      = view A c D E' s a pad := by
  refine view_shift A c D E' s w a pad _ ((natDegree_vanisher_le _ _).trans (by omega))
    (vanisher_eval_zero _ _)
    (fun j hj => lostAll_root A com dealers E i (mem_union_left _ (hold hj)))
    (fun k j hk => forkShift_known A com dealers E w (hkn k j hk)) fun j hj => ?_
  obtain rfl := hc ⟨j, hj⟩
  refine ⟨C w * stepG A (com i) (dealers i) E ∅ (vanisher (lostAll com dealers E) A.x) j,
    degree_C_mul_stepG A _ _ E ∅ _ w j, ?_, fun k hk => ?_⟩
  · rw [eval_mul, eval_C, stepG_eval_zero A _ _ E ∅ _
      (fun j' hj' => lostAll_root A com dealers E i (by rwa [lostWith_empty] at hj')) (hD hj)]
  · rw [forkShift_at A com dealers E h1 w i (hD hj) hk, eval_mul, eval_C]

end Fork

theorem forkHides_holds : ForkHides := by
  intro F P Q ι _ _ _ _ _ _ _ A com dealers E h1 h
  exact sameLaw_of_shift fun w => ⟨Equiv.addRight (forkShift A com dealers E w), fun s ω =>
    funext fun i => forkShift_view A com dealers E h1 h w i (com i) (dealers i) E subset_rfl
      (fun _ => rfl) subset_rfl (fun _ _ hk => hk) s ω.1 ω.2⟩

namespace Stage

omit [DecidableEq P] [DecidableEq Q] in
theorem Grows.refl (st : Stage F P Q ι) : st.Grows st :=
  ⟨fun _ => subset_rfl, fun _ _ => rfl, subset_rfl, fun _ _ h => h⟩

omit [DecidableEq P] [DecidableEq Q] in
theorem Grows.trans {a b c : Stage F P Q ι} (h : a.Grows b) (h' : b.Grows c) : a.Grows c :=
  ⟨fun i => (h.1 i).trans (h'.1 i),
    fun i hi => (h'.2.1 i (hi.mono (h.1 i))).trans (h.2.1 i hi),
    h.2.2.1.trans h'.2.2.1, fun k j hk => h'.2.2.2 k j (h.2.2.2 k j hk)⟩

theorem pads_add (st : Stage F P Q ι) (pad Δ : Q → P → F)
    (h : ∀ k j, st.reads.knows k j → Δ k j = 0) : st.pads (pad + Δ) = st.pads pad + Δ := by
  funext k j
  by_cases hk : st.reads.knows k j
  · simp [pads, hk, h k j hk]
  · simp [pads, hk]

theorem views_shift [Fintype ι] (A : Old F P) {st last : Stage F P Q ι} (hg : st.Grows last)
    (h1 : OneCommittee last.com last.dealers last.reads)
    (h : (lostAll last.com last.dealers last.reads).card < A.T) (w s : F) (ω : Coins A Q) :
    st.views A (s + w) (ω + forkShift A last.com last.dealers last.reads w) = st.views A s ω := by
  funext i
  simp only [views, Prod.fst_add, Prod.snd_add]
  rw [st.pads_add _ _ fun k j hk => forkShift_known A _ _ _ w (hg.2.2.2 k j hk)]
  exact forkShift_view A _ _ _ h1 h w i _ _ _ (hg.1 i) (hg.2.1 i) hg.2.2.1 hg.2.2.2 s ω.1 _

end Stage

section History

variable [Fintype ι] (A : Old F P) (plan : List (ι → View F P Q) → Stage F P Q ι)

theorem history_shift {last : Stage F P Q ι} (h1 : OneCommittee last.com last.dealers last.reads)
    (h : (lostAll last.com last.dealers last.reads).card < A.T) (w s : F) (ω : Coins A Q) (m : ℕ)
    (hm : ∀ m' < m, (stageAt A plan s ω m').Grows last) :
    history A plan (s + w) (ω + forkShift A last.com last.dealers last.reads w) m
      = history A plan s ω m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih' := ih fun m' h' => hm m' (by omega)
    simp only [history, ih']
    exact congrArg (· :: history A plan s ω m) (Stage.views_shift A (hm m (by omega)) h1 h w s ω)

omit [Fintype ι] in
theorem grows_last {n : ℕ} {s : F} {ω : Coins A Q}
    (hg : ∀ m < n, (stageAt A plan s ω m).Grows (stageAt A plan s ω (m + 1))) (m : ℕ) (hm : m ≤ n) :
    (stageAt A plan s ω m).Grows (stageAt A plan s ω n) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact Stage.Grows.refl _
  | succ n ih =>
    rcases Nat.lt_or_ge n m with h | h
    · obtain rfl : m = n + 1 := by omega
      exact Stage.Grows.refl _
    · exact (ih (fun m' h' => hg m' (by omega)) h).trans (hg n (by omega))

end History

theorem adaptiveHides_holds : AdaptiveHides := by
  intro F P Q ι _ _ _ _ _ _ _ A plan n hg hl
  classical
  have le : ∀ s s' v, (univ.filter fun ω : Coins A Q => history A plan s ω (n + 1) = v).card
      ≤ (univ.filter fun ω : Coins A Q => history A plan s' ω (n + 1) = v).card := by
    intro s s' v
    refine card_le_card_of_injOn
      (fun ω => ω + forkShift A (plan v.tail).com (plan v.tail).dealers (plan v.tail).reads (s' - s))
      (fun ω hω => ?_) (add_left_injective _).injOn
    have hv : history A plan s ω (n + 1) = v := by simpa using hω
    have ht : plan v.tail = stageAt A plan s ω n := by rw [← hv]; rfl
    have e := history_shift A plan (hl s ω).1 (hl s ω).2 (s' - s) s ω (n + 1)
      fun m hm => grows_last A plan (hg s ω) m (by omega)
    rw [add_sub_cancel] at e
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, ht]
    exact e.trans hv
  intro s s' v
  convert le_antisymm (le s s' v) (le s' s v)

end Enrol
