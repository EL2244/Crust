import LowerBounds.Joint.Proof.TwoSides
import LowerBounds.Joint.Proof.Calls

/-! # Helpers, and bounds from accepted responses

The messages that cross a cut between a set `S` of parties and the rest bind the coins of one side at a time, so the
coins of `S` from one outcome and the other coins from another give the same messages. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open Var
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K]
  {M A B : Type} {f : A → B → M}

/-- The messages between `S` and the rest. -/
def cut (f : A → B → M) (S : Finset ι) : List (Step ι X M A B) → (∀ i, X i) → List (Option M)
  | [], _ => []
  | .send i j m :: P, ω => (if i ∈ S ↔ j ∈ S then none else some (m (ω i) (histories f P ω i))) :: cut f S P ω
  | .call .. :: P, ω => cut f S P ω

theorem cut_mix (S : Finset ι) : ∀ (P : List (Step ι X M A B)), (∀ h, callsWithin univ h P = 0) →
    ∀ ω ω' : ∀ i, X i, cut f S P ω = cut f S P ω' → cut f S P (S.piecewise ω' ω) = cut f S P ω ∧
      (∀ i ∈ S, histories f P (S.piecewise ω' ω) i = histories f P ω' i) ∧
      ∀ i ∉ S, histories f P (S.piecewise ω' ω) i = histories f P ω i
  | [], _, _, _, _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | .send i j m :: P, hp, ω, ω', e => by
    obtain ⟨e0, e⟩ := List.cons.inj e
    obtain ⟨c, h1, h2⟩ := cut_mix S P hp ω ω' e
    have m1 : i ∈ S → m (S.piecewise ω' ω i) (histories f P (S.piecewise ω' ω) i) = m (ω' i) (histories f P ω' i) :=
      fun hi => by rw [piecewise_eq_of_mem _ _ _ hi, h1 i hi]
    have m2 : i ∉ S → m (S.piecewise ω' ω i) (histories f P (S.piecewise ω' ω) i) = m (ω i) (histories f P ω i) :=
      fun hi => by rw [piecewise_eq_of_notMem _ _ _ hi, h2 i hi]
    have x : ¬ (i ∈ S ↔ j ∈ S) → m (ω i) (histories f P ω i) = m (ω' i) (histories f P ω' i) := fun n => by
      simpa only [if_neg n, Option.some.injEq] using e0
    refine ⟨?_, fun k hk => ?_, fun k hk => ?_⟩
    · simp only [cut, c, List.cons.injEq, and_true]
      split_ifs with n
      · rfl
      · by_cases hi : i ∈ S
        · rw [m1 hi, x n]
        · rw [m2 hi]
    · simp only [histories]
      by_cases hj : k = j
      · subst hj
        rw [update_self, update_self, h1 k hk]
        by_cases hi : i ∈ S
        · rw [m1 hi]
        · rw [m2 hi, x fun n => hi (n.2 hk)]
      · rw [update_of_ne hj, update_of_ne hj, h1 k hk]
    · simp only [histories]
      by_cases hj : k = j
      · subst hj
        rw [update_self, update_self, h2 k hk]
        by_cases hi : i ∈ S
        · rw [m1 hi, x fun n => hk (n.1 hi)]
        · rw [m2 hi]
      · rw [update_of_ne hj, update_of_ne hj, h2 k hk]
  | .call i j a b :: P, hp, ω, ω', e => by
    obtain ⟨c, h1, h2⟩ := cut_mix S P (fun h => (Nat.add_eq_zero_iff.1 (hp h)).2) ω ω' e
    obtain rfl : i = j := by
      by_contra n
      simpa [callsWithin, n] using hp i
    refine ⟨c, fun k hk => ?_, fun k hk => ?_⟩ <;> simp only [histories] <;> by_cases hj : k = i
    · subst hj; rw [update_self, update_self, piecewise_eq_of_mem _ _ _ hk, h1 k hk]
    · rw [update_of_ne hj, update_of_ne hj, h1 k hk]
    · subst hj; rw [update_self, update_self, piecewise_eq_of_notMem _ _ _ hk, h2 k hk]
    · rw [update_of_ne hj, update_of_ne hj, h2 k hk]

/-- The parties of `T` know every message across the cut but those with no end in `T`. -/
theorem exists_cut [Fintype M] (S T : Finset ι) : ∀ (P : List (Step ι X M A B)) (ω : ∀ i, X i),
    ∃ L : Finset (List (Option M)), (∀ ω' : ∀ i, X i, (∀ i ∈ T, ω' i = ω i ∧ histories f P ω' i = histories f P ω i) →
      cut f S P ω' ∈ L) ∧ L.card ≤ Fintype.card M ^ sendsBetween (S \ T) (S ∪ T)ᶜ P
  | [], _ => ⟨{[]}, fun _ _ => mem_singleton.2 rfl, by simp [sendsBetween]⟩
  | .call i j a b :: P, ω => by
    obtain ⟨L, h1, h2⟩ := exists_cut S T P ω
    refine ⟨L, fun ω' e => h1 ω' fun k hk => ⟨(e k hk).1, ?_⟩, h2⟩
    have := (e k hk).2
    by_cases hj : k = j
    · subst hj; simp only [histories, update_self] at this; exact (List.cons.inj this).2
    · simpa only [histories, update_of_ne hj] using this
  | .send i j m :: P, ω => by
    classical
    obtain ⟨L, h1, h2⟩ := exists_cut S T P ω
    have tail : ∀ ω' : ∀ i, X i, (∀ k ∈ T, ω' k = ω k ∧ histories f (.send i j m :: P) ω' k =
        histories f (.send i j m :: P) ω k) → ∀ k ∈ T, ω' k = ω k ∧ histories f P ω' k = histories f P ω k :=
      fun ω' e k hk => ⟨(e k hk).1, by
        have := (e k hk).2
        by_cases hj : k = j
        · subst hj; simp only [histories, update_self] at this; exact (List.cons.inj this).2
        · simpa only [histories, update_of_ne hj] using this⟩
    by_cases c : i ∈ S \ T ∧ j ∈ (S ∪ T)ᶜ ∨ i ∈ (S ∪ T)ᶜ ∧ j ∈ S \ T
    · refine ⟨image₂ List.cons (univ.image some) L, fun ω' e => mem_image₂_of_mem ?_ (h1 ω' (tail ω' e)),
        (card_image₂_le _ _ _).trans ?_⟩
      · rw [if_neg (by simp only [mem_sdiff, mem_compl, mem_union] at c; tauto)]
        exact mem_image_of_mem _ (mem_univ _)
      · rw [sendsBetween, if_pos c, pow_add, pow_one]
        exact Nat.mul_le_mul card_image_le h2
    · refine ⟨L.image (List.cons (if i ∈ S ↔ j ∈ S then none else some (m (ω i) (histories f P ω i)))),
        fun ω' e => mem_image.2 ⟨_, h1 ω' (tail ω' e), ?_⟩, card_image_le.trans (by rwa [sendsBetween, if_neg c, zero_add])⟩
      simp only [cut, List.cons.injEq, and_true]
      split_ifs with n
      · rfl
      · by_cases hi : i ∈ T
        · rw [(tail ω' e i hi).1, (tail ω' e i hi).2]
        · have hj : j ∈ T := by simp only [mem_sdiff, mem_compl, mem_union] at c; tauto
          have := (e j hj).2
          simp only [histories, update_self] at this
          rw [(List.cons.inj this).1]

theorem sendsBetween_empty (S : Finset ι) : ∀ P : List (Step ι X M A B), sendsBetween ∅ S P = 0
  | [] => rfl
  | .send .. :: P => by simp [sendsBetween, sendsBetween_empty S P]
  | .call .. :: P => sendsBetween_empty S P

namespace Protocol
variable (π : Protocol ι X K M A B) (S₁ S₂ : Finset ι)

/-- The key, the messages between the parties that only `S₂` holds and the rest, and what the common parties see. -/
def cutTag (z : K × ∀ i, X i) : List (Option M) × K × ∀ i : ↥(S₁ ∩ S₂), K × X i × List M :=
  (cut π.f (S₂ \ S₁) (π.steps z.1) z.2, π.view (S₁ ∩ S₂) z)

variable {π S₁ S₂}

theorem view_eq {S : Finset ι} {z z' : K × ∀ i, X i} : π.view S z = π.view S z' ↔ z.1 = z'.1 ∧
    ∀ i ∈ S, z.2 i = z'.2 i ∧ histories π.f (π.steps z'.1) z.2 i = histories π.f (π.steps z'.1) z'.2 i := by
  obtain ⟨κ, ω⟩ := z; obtain ⟨κ', ω'⟩ := z'
  simp only [view, see, Prod.mk.injEq, funext_iff, Subtype.forall]
  exact and_congr_right fun e => by subst e; simp

theorem nonempty (π : Protocol ι X K M A B) : Nonempty (K × ∀ i, X i) := by
  by_contra c
  rw [not_nonempty_iff] at c
  simpa using wt_sum (π := π)

theorem helper_mix (hp : π.Plain) (z z' : K × ∀ i, X i) (e : π.cutTag S₁ S₂ z = π.cutTag S₁ S₂ z') :
    π.cutTag S₁ S₂ (z.1, (S₂ \ S₁).piecewise z'.2 z.2) = π.cutTag S₁ S₂ z ∧
    π.view S₁ (z.1, (S₂ \ S₁).piecewise z'.2 z.2) = π.view S₁ z ∧
    π.view S₂ (z.1, (S₂ \ S₁).piecewise z'.2 z.2) = π.view S₂ z' := by
  obtain ⟨κ, ω⟩ := z; obtain ⟨κ', ω'⟩ := z'
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨rfl, e2⟩ := view_eq.1 e2
  obtain ⟨c, h1, h2⟩ := cut_mix (f := π.f) (S₂ \ S₁) _ (hp κ) ω ω' e1
  have out : ∀ i ∈ S₁, (S₂ \ S₁).piecewise ω' ω i = ω i ∧ histories π.f (π.steps κ) ((S₂ \ S₁).piecewise ω' ω) i =
      histories π.f (π.steps κ) ω i := fun i hi =>
    ⟨piecewise_eq_of_notMem _ _ _ (by simp [hi]), h2 i (by simp [hi])⟩
  refine ⟨Prod.ext c (view_eq.2 ⟨rfl, fun i hi => out i (mem_inter.1 hi).1⟩), view_eq.2 ⟨rfl, out⟩,
    view_eq.2 ⟨rfl, fun i hi => ?_⟩⟩
  by_cases c : i ∈ S₁
  · exact ⟨(out i c).1.trans (e2 i (mem_inter.2 ⟨c, hi⟩)).1, (out i c).2.trans (e2 i (mem_inter.2 ⟨c, hi⟩)).2⟩
  · exact ⟨piecewise_eq_of_mem _ _ _ (mem_sdiff.2 ⟨hi, c⟩), h1 i (mem_sdiff.2 ⟨hi, c⟩)⟩

theorem helper_boxes {n : ℕ} {q W : ℤ} {Y : (K × ∀ i, X i) → Fin n → ℤ} (hp : π.Plain) (hY : π.SharedBy S₁ S₂ q W Y)
    (hq : 2 * W < q) : Nonempty (Boxes (π.view S₁) (π.view S₂) (π.cutTag S₁ S₂) (fun _ => W) Y) := by
  obtain ⟨⟨y₁, y₂, hy⟩, hW⟩ := hY
  haveI := nonempty π
  exact exists_boxes y₁ y₂ hy hW (fun _ => hq) fun z z' e =>
    ⟨_, (helper_mix hp z z' e).1, congrArg _ (helper_mix hp z z' e).2.1, congrArg _ (helper_mix hp z z' e).2.2⟩

theorem helper_known [Fintype M] (z z' : K × ∀ i, X i) (e : π.view S₂ z = π.view S₂ z') :
    π.cutTag S₁ S₂ z = π.cutTag S₁ S₂ z' := by
  obtain ⟨e1, e2⟩ := view_eq.1 e
  obtain ⟨L, h1, h2⟩ := exists_cut (f := π.f) (S₂ \ S₁) S₂ (π.steps z'.1) z'.2
  rw [sdiff_eq_empty_iff_subset.2 sdiff_subset, sendsBetween_empty, pow_zero] at h2
  refine Prod.ext ?_ (view_eq.2 ⟨e1, fun i hi => e2 i (mem_inter.1 hi).2⟩)
  simp only [cutTag, e1]
  exact card_le_one.1 h2 _ (h1 _ e2) _ (h1 _ fun _ _ => ⟨rfl, rfl⟩)

theorem helper_advice [Fintype M] (z₀ : K × ∀ i, X i) : ∃ S : Finset _,
    (∀ z, π.view S₁ z = π.view S₁ z₀ → π.cutTag S₁ S₂ z ∈ S) ∧
      S.card ≤ Fintype.card M ^ sendsBetween (S₂ \ S₁) (S₁ ∪ S₂)ᶜ (π.steps z₀.1) := by
  classical
  obtain ⟨L, h1, h2⟩ := exists_cut (f := π.f) (S₂ \ S₁) S₁ (π.steps z₀.1) z₀.2
  rw [Finset.sdiff_idem, sdiff_union_self_eq_union, union_comm] at h2
  refine ⟨L.image fun τ => (τ, π.view (S₁ ∩ S₂) z₀), fun z e => ?_, card_image_le.trans h2⟩
  obtain ⟨e1, e2⟩ := view_eq.1 e
  exact mem_image.2 ⟨_, h1 _ e2, Prod.ext (by simp only [cutTag, e1])
    (view_eq.2 ⟨e1, fun i hi => e2 i (mem_inter.1 hi).1⟩).symm⟩

end Protocol

theorem claimHelpers : ClaimHelpers := by
  intro ι _ _ X _ K _ M A B _ _ π S₁ S₂ n q W Y hn hp hY hq
  obtain ⟨Bx⟩ := Protocol.helper_boxes hp hY hq
  have M0 : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have := Bx.entropy (Protocol.wt_nonneg (π := π)) Protocol.wt_sum hn
    (fun t => (Fintype.card M : ℝ) ^ sendsBetween (S₂ \ S₁) (S₁ ∪ S₂)ᶜ (π.steps t.1)) (fun _ => pow_pos M0 _)
    (fun t => by
      by_cases e : ∃ z₀, π.view S₁ z₀ = t
      · obtain ⟨z₀, rfl⟩ := e
        obtain ⟨S, h1, h2⟩ := Protocol.helper_advice (π := π) (S₁ := S₁) (S₂ := S₂) z₀
        exact ⟨S, h1, by exact_mod_cast h2⟩
      · exact ⟨∅, fun z c => absurd ⟨z, c⟩ e, by simp only [card_empty, Nat.cast_zero]; positivity⟩)
    Protocol.helper_known
  convert this using 5
  simp only [Real.logb_pow, Protocol.view, Protocol.wt, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun κ _ => ?_
  rw [← sum_mul, ← mul_sum, π.coins.wt_sum]; ring

theorem claimAcceptedHelpers : ClaimAcceptedHelpers := by
  intro ι _ _ X _ K _ M A B _ π S₁ S₂ n N q W β Y z pass D V a hp hY hq β0 hz hN D0 V0 d₁ d₂ a0 a1
  obtain ⟨Bx⟩ := Protocol.helper_boxes hp hY hq
  refine Bx.accepted (Protocol.wt_nonneg (π := π)) Protocol.wt_sum (fun t => ?_) Protocol.helper_known β0 hz D0 V0 d₁ d₂ a0 a1
  by_cases e : ∃ z₀, π.view S₁ z₀ = t
  · obtain ⟨z₀, rfl⟩ := e
    obtain ⟨S, h1, h2⟩ := Protocol.helper_advice (π := π) (S₁ := S₁) (S₂ := S₂) z₀
    exact ⟨S, h1, h2.trans (hN _)⟩
  · exact ⟨∅, fun z c => absurd ⟨z, c⟩ e, by simp⟩

section Pair
variable [Fintype A] [Fintype B] [DecidableEq M] {π : Protocol ι X K M A B} {LA LB n : ℕ} {i j : ι}
  {χ : K → ℕ → ι → ι → Bool}

theorem pair_advice (hL : Hides π.f LA LB) {h : ι} (hh : h ∈ ({i, j} : Finset ι)) (z₀ : K × ∀ i, X i) :
    ∃ S : Finset _, (∀ z, π.others h z = π.others h z₀ → (z.1, π.tag {i, j} χ z) ∈ S) ∧
      S.card ≤ LA ^ (charged {i, j} (χ z₀.1) h (π.steps z₀.1)).1 * LB ^ (charged {i, j} (χ z₀.1) h (π.steps z₀.1)).2 := by
  classical
  obtain ⟨S, h1, h2⟩ := exists_trans (U := {i, j}) (χ := χ z₀.1) hL hh (π.steps z₀.1) z₀.2
  refine ⟨S.image fun τ => (z₀.1, (π.tag {i, j} χ z₀).1, τ), fun z hz => ?_, card_image_le.trans h2⟩
  obtain ⟨e1, e2⟩ := Protocol.others_eq hz
  refine mem_image.2 ⟨_, h1 _ e2, Prod.ext e1.symm (Prod.ext (funext fun l => ?_) ?_)⟩
  · exact (e2 l fun c => l.2 (c ▸ hh)).1.symm
  · simp only [Protocol.tag, e1]

theorem pair_few {N : ℕ} (hL : Hides π.f LA LB)
    (hN : ∀ κ, LA ^ (charged {i, j} (χ κ) j (π.steps κ)).1 * LB ^ (charged {i, j} (χ κ) j (π.steps κ)).2 ≤ N) (t) :
    ∃ S : Finset _, (∀ z, π.others j z = t → (z.1, π.tag {i, j} χ z) ∈ S) ∧ S.card ≤ N := by
  by_cases e : ∃ z₀, π.others j z₀ = t
  · obtain ⟨z₀, rfl⟩ := e
    obtain ⟨S, h1, h2⟩ := pair_advice (χ := χ) hL (show j ∈ ({i, j} : Finset ι) by simp) z₀
    exact ⟨S, h1, h2.trans (hN _)⟩
  · exact ⟨∅, fun z c => absurd ⟨z, c⟩ e, by simp⟩

theorem pair_known (hL : Hides π.f LA LB) (h0 : ∀ κ, charged {i, j} (χ κ) i (π.steps κ) = 0) (z z' : K × ∀ i, X i)
    (e : π.others i z = π.others i z') : (z.1, π.tag {i, j} χ z) = (z'.1, π.tag {i, j} χ z') := by
  obtain ⟨S, h1, h2⟩ := pair_advice (χ := χ) hL (show i ∈ ({i, j} : Finset ι) by simp) z'
  rw [h0] at h2
  exact card_le_one.1 (by simpa using h2) _ (h1 z e) _ (h1 z' rfl)

theorem pair_boxes (hij : i ≠ j) {q : ℤ} {W : Fin n → ℤ} {Y : (K × ∀ i, X i) → Fin n → ℤ}
    {y : ∀ i, K × X i × List M → Fin n → ℤ} (hy : ∀ z k, Y z k ≡ ∑ l, y l (π.see z l) k [ZMOD q])
    (hW : ∀ k, Width (W k) fun z => (Y z k : ℝ)) (hq : ∀ k, 2 * W k < q) :
    Nonempty (Boxes (π.others j) (π.others i) (fun z => (z.1, π.tag {i, j} χ z)) W Y) := by
  haveI := Protocol.nonempty π
  refine exists_boxes (fun t k => ∑ l : {l // l ≠ j}, y l (t.2 l) k) (fun t k => y j (t.2 ⟨j, hij.symm⟩) k)
    (fun z k => by
      have := hy z k
      rwa [← add_sum_erase _ _ (mem_univ j), add_comm, sum_subtype (p := (· ≠ j)) (univ.erase j) (by simp)] at this)
    hW hq fun ⟨κ, ω⟩ ⟨κ', ω'⟩ e => ?_
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  have m := Protocol.mem_cell (π := π) (U := {i, j}) (χ := χ) (κ := κ) (ω := ω).2 rfl
  have m' := Protocol.mem_cell (π := π) (U := {i, j}) (χ := χ) (κ := κ) (ω := ω').2 e.symm
  have mν := Protocol.rect_cell κ _ ω m ω' m' j
  refine ⟨(κ, update ω j (ω' j)), Prod.ext rfl (Protocol.mem_cell.1 mν), funext fun k => sum_congr rfl fun l _ => ?_,
    funext fun k => ?_⟩
  · exact congrArg (y l · k) (Protocol.see_cell mν m (update_of_ne l.2 _ _))
  · exact congrArg (y j · k) (Protocol.see_cell mν m' (update_self ..))
end Pair

theorem claimAcceptedCalls : ClaimAcceptedCalls := by
  intro ι _ _ X _ K _ M A B _ _ _ π LA LB n N q W β Y z pass i j χ D V a hij hL ⟨⟨y, hy⟩, hW⟩ hq β0 hz h0 hN D0 V0
    di dj a0 a1
  obtain ⟨Bx⟩ := pair_boxes (χ := χ) (W := fun _ => W) hij hy hW fun _ => hq
  exact Bx.accepted (Protocol.wt_nonneg (π := π)) Protocol.wt_sum (pair_few hL hN) (pair_known hL h0) β0 hz D0 V0
    dj di a0 a1

theorem claimCaught : ClaimCaught := by
  intro ι _ _ X _ K _ M A B _ _ _ π LA LB n N q W β Y z y pass i j χ θ c₁ c₂ hij hL hy hW hq β0 hz h0 hN _ _ di dj
  obtain ⟨Bx⟩ := pair_boxes (χ := χ) hij hy hW hq
  exact Bx.caught (Protocol.wt_nonneg (π := π)) (pair_few hL hN) (pair_known hL h0) β0 hz di dj

theorem claimCallsClipped : ClaimCallsClipped := by
  intro ι _ _ X _ K _ M A B _ _ _ π LA LB n q W a Y y U χ hn hL hY hW hq Yc
  classical
  have cast : ∀ z k, (Yc z k : ℝ) = clipv (a k) W (Y z k) := fun z k => by simp [Yc, clipv]
  refine powers_le hn hL Yc _ fun k => ?_
  obtain ⟨G, g1, g2⟩ := Protocol.assemble (π := π) (U := U) (χ := χ) (fun z => Yc z k)
    (fun z => (Yc z k - π.mean fun z => Yc z k) ^ 2 + 4 * Fintype.card ι * ind (Out (a k) W (Y z k)) * W ^ 2)
    fun κ t w' r hw hr => by
      obtain ⟨b⟩ : Nonempty (∀ i, X i) := ⟨fun i => (dist_nonempty hw.sum_one i).some⟩
      have := clip_indep hw q (a k) W (by exact_mod_cast hW) (by exact_mod_cast hq)
        (fun ω => Y (κ, fun i => r i (ω i)) k) (fun i x => y i (π.see (κ, fun j => r j (update b i x j)) i) k)
        (fun ω => (hY _ k).trans (by
          rw [sum_congr rfl fun i _ => congrArg (y i · k)
            (Protocol.see_cell (hr ω) (hr (update b i (ω i))) (by simp))])) (π.mean fun z => Yc z k)
      simp only [condVar_eq hw, form_sq, ← cast] at this
      refine ((sum_le_sum_of_subset_of_nonneg (subset_univ U) fun h _ _ =>
        sum_nonneg fun ω _ => mul_nonneg (pw_nonneg hw ω) (sq_nonneg _)).trans this).trans (le_of_eq ?_)
      simp only [mul_add, sum_add_distrib, mul_sum, sum_mul]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
  refine ⟨G, g1, g2.trans (le_of_eq ?_)⟩
  simp only [Protocol.var, Protocol.mean, mul_add, sum_add_distrib, mul_sum, sum_mul]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  have : ind (Out (a k) W (Y z k)) = if Yc z k = Y z k then 0 else 1 := by
    have e : Out (a k) W (Y z k) ↔ ¬ Yc z k = Y z k := by
      unfold Out; norm_cast; simp only [Yc]; omega
    simp only [ind, e, ite_not]
  rw [this]; ring

end LowerBounds.Joint
