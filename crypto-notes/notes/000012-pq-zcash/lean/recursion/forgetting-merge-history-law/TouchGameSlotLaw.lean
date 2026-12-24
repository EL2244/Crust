import Mathlib
/-! The touch game and the slot law (Theorem 6). -/
namespace Touch
open Finset

/-- Leaf t arrives at time t. Touches are numbered globally; cnt t touches are done when the turn of
arrival t ends; touch e takes the leaves S e, all already arrived. -/
structure Run where
  cnt : ℕ → ℕ
  S : ℕ → Finset ℕ
  mono : Monotone cnt
  arrived : ∀ t e i, e < cnt t → i ∈ S e → i ≤ t

namespace Run
variable (R : Run)
def ev (t i : ℕ) : Finset ℕ := (range (R.cnt t)).filter (fun e => i ∈ R.S e)
def depth (t i : ℕ) : ℕ := (R.ev t i).card
/-- last touch of leaf i; ⊥ = raw -/
def last (t i : ℕ) : WithBot ℕ := (R.ev t i).max
/-- node classes and raw leaves among the leaves of A present at time t -/
def nodes (A : Finset ℕ) (t : ℕ) : Finset (WithBot ℕ) :=
  (A.filter (fun i => i ≤ t ∧ R.last t i ≠ ⊥)).image (R.last t)
def raw (A : Finset ℕ) (t : ℕ) : Finset ℕ := A.filter (fun i => i ≤ t ∧ R.last t i = ⊥)
def Dep (A : Finset ℕ) (D : ℕ) : Prop := ∀ t ∈ A, ∀ i ∈ A, i ≤ t → R.depth t i ≤ D

lemma ev_mono {t t' : ℕ} (h : t ≤ t') (i : ℕ) : R.ev t i ⊆ R.ev t' i :=
  filter_subset_filter _ (range_subset_range.2 (R.mono h))
lemma depth_mono {t t' : ℕ} (h : t ≤ t') (i : ℕ) : R.depth t i ≤ R.depth t' i :=
  card_le_card (R.ev_mono h i)
lemma last_bot (t i : ℕ) : R.last t i = ⊥ ↔ R.depth t i = 0 := by
  simp only [last, depth, Finset.max_eq_bot, card_eq_zero]
/-- a touched leaf that is not touched again keeps a class holding no later arrival -/
lemma persist {t t' i j : ℕ} (h : t ≤ t') (hd : R.depth t' i ≤ R.depth t i) (h0 : R.depth t i ≠ 0)
    (hj : t < j) : R.last t' i ≠ ⊥ ∧ R.last t' j ≠ R.last t' i := by
  have he : R.ev t i = R.ev t' i := eq_of_subset_of_card_le (R.ev_mono h i) hd
  have hb : R.last t' i ≠ ⊥ := by
    rw [Ne, last_bot]; have := R.depth_mono h i; omega
  refine ⟨hb, fun hl => ?_⟩
  obtain ⟨e, he'⟩ := WithBot.ne_bot_iff_exists.1 hb
  have h1 : e ∈ R.ev t' i := mem_of_max he'.symm
  have h2 : e ∈ R.ev t' j := mem_of_max (hl.trans he'.symm)
  rw [← he] at h1
  simp only [ev, mem_filter, mem_range] at h1 h2
  have := R.arrived t e j h1.1 h2.2
  omega
lemma nodes_sub {A B : Finset ℕ} (h : A ⊆ B) (t : ℕ) : R.nodes A t ⊆ R.nodes B t :=
  image_subset_image (filter_subset_filter _ h)
lemma raw_sub {A B : Finset ℕ} (h : A ⊆ B) (t : ℕ) : R.raw A t ⊆ R.raw B t :=
  filter_subset_filter _ h
lemma split3 (A : Finset ℕ) (t : ℕ) :
    A.card ≤ (A.filter (· < t)).card + 1 + (A.filter (t < ·)).card := by
  have : A ⊆ (A.filter (· < t) ∪ {t}) ∪ A.filter (t < ·) := by
    intro x hx; simp [hx]; omega
  have h1 := card_le_card this
  have h2 := card_union_le (A.filter (· < t) ∪ {t}) (A.filter (t < ·))
  have h3 := card_union_le (A.filter (· < t)) {t}
  simp only [card_singleton] at h3
  omega

theorem recur (Q : ℕ → ℕ → ℕ → Prop) (f : ℕ → ℕ → ℕ)
    (Qm : ∀ a b k a' b', a' ≤ a → b' ≤ b → Q a b k → Q a' b' k)
    (Qs : ∀ a b k, Q (a+1) b (k+1) → Q a b k) (Q0 : ∀ b, ¬ Q 1 b 0)
    (f1 : ∀ k, 1 ≤ f 0 k) (fb : ∀ b k, Q 0 b k → b + 1 ≤ f 0 k)
    (fm : ∀ D k, f D k ≤ f (D+1) k) (fp : ∀ D k, f D (k+1) + f (D+1) k ≤ f (D+1) (k+1)) :
    ∀ D k (A : Finset ℕ), R.Dep A D → (∀ t ∈ A, Q (R.nodes A t).card (R.raw A t).card k) →
      A.card + 1 ≤ f D k := by
  have del : ∀ k (A B : Finset ℕ), B ⊆ A → (∀ t ∈ A, Q (R.nodes A t).card (R.raw A t).card k) →
      (∀ t ∈ B, Q (R.nodes B t).card (R.raw B t).card k) := fun k A B h hq t ht =>
    Qm _ _ _ _ _ (card_le_card (R.nodes_sub h t)) (card_le_card (R.raw_sub h t)) (hq t (h ht))
  intro D
  induction D with
  | zero =>
    intro k A hd hq
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simpa using f1 k
    · have hm := A.max'_mem hA
      refine fb _ _ (Qm _ _ _ _ _ (Nat.zero_le _) (card_le_card ?_) (hq _ hm))
      intro i hi
      have := hd _ hm i hi (A.le_max' i hi)
      simp only [raw, mem_filter, last_bot]
      exact ⟨hi, A.le_max' i hi, by omega⟩
  | succ D ihD =>
    intro k
    induction k with
    | zero =>
      intro A hd hq
      refine (ihD 0 A ?_ hq).trans (fm _ _)
      intro t ht i hi hit
      by_contra hc
      refine Q0 _ (Qm _ _ _ _ _ ?_ le_rfl (hq t ht))
      refine card_pos.2 ⟨R.last t i, mem_image_of_mem _ ?_⟩
      simp only [mem_filter, Ne, last_bot]
      exact ⟨hi, hit, by omega⟩
    | succ k ihk =>
      intro A hd hq
      by_cases hex : ∃ t, t ∈ A ∧ ∃ i ∈ A, i ≤ t ∧ D < R.depth t i
      · classical
        obtain ⟨ht, i, hi, hit, hdi⟩ := Nat.find_spec hex
        have hmin := fun m => @Nat.find_min _ _ hex m
        generalize Nat.find hex = τ at *
        have h1 := ihD (k+1) (A.filter (· < τ)) (by
          intro t ht j hj hjt
          rw [mem_filter] at ht hj
          by_contra hc
          exact hmin t ht.2 ⟨ht.1, j, hj.1, hjt, by omega⟩) (del _ _ _ (filter_subset _ _) hq)
        have h2 := ihk (A.filter (τ < ·)) (fun t ht j hj hjt =>
            hd t (mem_filter.1 ht).1 j (mem_filter.1 hj).1 hjt) (by
          intro t ht
          rw [mem_filter] at ht
          apply Qs
          refine Qm _ _ _ _ _ ?_ (card_le_card (R.raw_sub (filter_subset _ _) t)) (hq t ht.1)
          have hdt := hd t ht.1 i hi (by omega)
          refine card_lt_card ⟨R.nodes_sub (filter_subset _ _) t, fun hs => ?_⟩
          have hp := fun j => R.persist (t := τ) (t' := t) (i := i) (j := j) ht.2.le (by omega) (by omega)
          have : R.last t i ∈ R.nodes A t :=
            mem_image_of_mem _ (mem_filter.2 ⟨hi, by omega, (hp t ht.2).1⟩)
          obtain ⟨j, hj, hje⟩ := mem_image.1 (hs this)
          exact (hp j (mem_filter.1 (mem_filter.1 hj).1).2).2 hje)
        have := split3 A τ
        have := fp D k
        omega
      · refine (ihD _ A ?_ hq).trans (fm _ _)
        intro t ht i hi hit
        by_contra hc
        exact hex ⟨t, ht, i, hi, hit, by omega⟩

lemma pas (D k : ℕ) : (D+(k+1)).choose (k+1) + (D+1+k).choose k = (D+1+(k+1)).choose (k+1) := by
  have : D+1+(k+1) = (D+1+k)+1 := by ring
  rw [this, Nat.choose_succ_succ', show D+(k+1) = D+1+k by ring]; ring

/-- Upper bound for any set A of surviving leaves, in particular A = range N. -/
theorem arrivals_le (D k : ℕ) (A : Finset ℕ) (hd : R.Dep A D)
    (hq : ∀ t ∈ A, (R.nodes A t).card + (R.raw A t).card ≤ k) :
    A.card + 1 ≤ (D+1+k).choose k := by
  refine R.recur (fun a b k => a + b ≤ k) (fun D k => (D+1+k).choose k) ?_ ?_ ?_ ?_ ?_ ?_ ?_ D k A hd hq
  · intros; omega
  · intros; omega
  · intros; omega
  · intro k; exact Nat.choose_pos (by omega)
  · intro b k h; rw [show 0+1+k = k+1 by ring, Nat.choose_succ_self_right]; omega
  · intro D k; exact Nat.choose_le_choose _ (by omega)
  · intro D k; exact (pas (D+1) k).le

theorem arrivals_le_raw (D k c : ℕ) (A : Finset ℕ) (hd : R.Dep A D)
    (hq : ∀ t ∈ A, (R.nodes A t).card ≤ k ∧ (R.raw A t).card ≤ c) :
    A.card + 1 ≤ (c+1) * (D+k).choose k := by
  refine R.recur (fun a b k => a ≤ k ∧ b ≤ c) (fun D k => (c+1) * (D+k).choose k) ?_ ?_ ?_ ?_ ?_ ?_ ?_ D k A hd hq
  · intros; omega
  · intros; omega
  · intros; omega
  · intro k; simp
  · intro b k h; simp; omega
  · intro D k; exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
  · intro D k; rw [← pas D k]; exact (mul_add _ _ _).ge

/-- some k node classes cover all but s of the leaves present -/
def Cov (A : Finset ℕ) (k s : ℕ) : Prop :=
  ∀ t ∈ A, ∃ L : Finset (WithBot ℕ), ⊥ ∉ L ∧ L.card ≤ k ∧
    (A.filter (fun i => i ≤ t ∧ R.last t i ∉ L)).card ≤ s

lemma Cov.del {R : Run} {A B : Finset ℕ} {k s : ℕ} (h : R.Cov A k s) (hB : B ⊆ A) : R.Cov B k s := by
  intro t ht
  obtain ⟨L, h1, h2, h3⟩ := h t (hB ht)
  exact ⟨L, h1, h2, (card_le_card (filter_subset_filter _ hB)).trans h3⟩

lemma last_back {t T i e : ℕ} (h : t ≤ T) (hl : R.last T i = (e : ℕ)) (he : e < R.cnt t) :
    R.last t i = (e : ℕ) ∧ i ∈ R.S e := by
  have h1 : e ∈ R.ev T i := mem_of_max hl
  have h2 : i ∈ R.S e := (mem_filter.1 h1).2
  refine ⟨le_antisymm (hl ▸ Finset.max_mono (R.ev_mono h i)) (Finset.le_max ?_), h2⟩
  exact mem_filter.2 ⟨mem_range.2 he, h2⟩
lemma depth_lt {t T i e : ℕ} (h : t ≤ T) (hl : R.last T i = (e : ℕ)) (he : R.cnt t ≤ e) :
    R.depth t i < R.depth T i := by
  refine card_lt_card ⟨R.ev_mono h i, fun hs => ?_⟩
  have : e < R.cnt t := mem_range.1 (mem_filter.1 (hs (mem_of_max hl))).1
  omega

/-- Part (iii). Peel the final covering classes,
oldest first: one with <= s leaves is deleted, a larger one stays in every later cover. -/
theorem arrivals_le_cover (s : ℕ) : ∀ (D k : ℕ) (A : Finset ℕ), R.Dep A D → R.Cov A k s →
    A.card + 1 ≤ (s+1) * (D+k).choose k := by
  intro D
  induction D with
  | zero =>
    intro k A hd hq
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    obtain ⟨L, h1, -, h3⟩ := hq _ (A.max'_mem hA)
    suffices A.card ≤ s by simpa
    refine le_trans (card_le_card fun i hi => mem_filter.2 ⟨hi, A.le_max' i hi, ?_⟩) h3
    have := hd _ (A.max'_mem hA) i hi (A.le_max' i hi)
    rw [(R.last_bot _ _).2 (by omega)]; exact h1
  | succ D ihD =>
    have peel : ∀ (T j m : ℕ) (B : Finset ℕ) (L : Finset (WithBot ℕ)), ⊥ ∉ L → L.card ≤ j →
        (∀ i ∈ B, i ≤ T ∧ R.depth T i ≤ D+1 ∧ R.last T i ∈ L) → R.Cov B (m+j) s →
        B.card + (s+1) * (D+1+m).choose m ≤ (s+1) * (D+1+(m+j)).choose (m+j) := by
      intro T j
      induction j with
      | zero =>
        intro m B L _ hL hB _
        have : L = ∅ := card_eq_zero.1 (by omega)
        have : B = ∅ := eq_empty_of_forall_notMem (fun i hi => by simpa [this] using (hB i hi).2.2)
        simp [this]
      | succ j ih =>
        intro m B L hb hL hB hq
        have small : ∀ (B' : Finset ℕ) (L' : Finset (WithBot ℕ)), B' ⊆ B → ⊥ ∉ L' → L'.card ≤ j →
            (∀ i ∈ B', R.last T i ∈ L') → B.card ≤ B'.card + s →
            B.card + (s+1) * (D+1+m).choose m ≤ (s+1) * (D+1+(m+(j+1))).choose (m+(j+1)) := by
          intro B' L' h1 h2 h3 h4 h5
          have e : m+(j+1) = m+1+j := by ring
          rw [e] at hq ⊢
          have := ih (m+1) B' L' h2 h3 (fun i hi => ⟨(hB i (h1 hi)).1, (hB i (h1 hi)).2.1, h4 i hi⟩) (hq.del h1)
          rw [← pas D m, mul_add (s+1)] at this
          have h6 : (s+1) * 1 ≤ (s+1) * (D+(m+1)).choose (m+1) :=
            Nat.mul_le_mul_left _ (Nat.choose_pos (by omega))
          omega
        rcases L.eq_empty_or_nonempty with rfl | hne
        · exact small B ∅ le_rfl hb (by simp) (fun i hi => (hB i hi).2.2) (by omega)
        have hmem := L.min'_mem hne
        have hmin := fun x => L.min'_le x
        obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.1 (show L.min' hne ≠ ⊥ from fun h => hb (h ▸ hmem))
        have hmin : ∀ x ∈ L, ((e : ℕ) : WithBot ℕ) ≤ x := fun x hx => le_of_eq_of_le he (L.min'_le x hx)
        have hmem : ((e : ℕ) : WithBot ℕ) ∈ L := by
          have : ((e : ℕ) : WithBot ℕ) = L.min' hne := he
          rw [this]; exact hmem
        have hb' : ⊥ ∉ L.erase (e : ℕ) := fun h => hb (mem_of_mem_erase h)
        have hL' : (L.erase (e : ℕ)).card ≤ j := by rw [card_erase_of_mem hmem]; omega
        by_cases hc : (B.filter (fun i => R.last T i = (e : ℕ))).card ≤ s
        · refine small (B.filter (fun i => ¬ R.last T i = (e : ℕ))) _ (filter_subset _ _) hb' hL' ?_ ?_
          · intro i hi; rw [mem_filter] at hi; exact mem_erase.2 ⟨hi.2, (hB i hi.1).2.2⟩
          · have := card_filter_add_card_filter_not (s := B) (fun i => R.last T i = (e : ℕ)); omega
        push Not at hc
        have hex : ∃ t, e < R.cnt t := by
          obtain ⟨i, hi⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hc)
          exact ⟨T, mem_range.1 (mem_filter.1 (mem_of_max (mem_filter.1 hi).2)).1⟩
        have hτ := Nat.find_spec hex
        have hlt := fun m => @Nat.find_min _ _ hex m
        generalize Nat.find hex = τ at *
        have late : ∀ t i, τ < i → R.last t i ≠ (e : ℕ) := fun t i hi h => by
          have := R.arrived τ e i hτ (mem_filter.1 (mem_of_max h)).2
          omega
        have h1 := ihD (m+(j+1)) (B.filter (· < τ)) (by
          intro t ht i hi _
          rw [mem_filter] at ht hi
          obtain ⟨_, g2, g3⟩ := hB i hi.1
          obtain ⟨e', he'⟩ := WithBot.ne_bot_iff_exists.1 (show R.last T i ≠ ⊥ from fun h => hb (h ▸ g3))
          have g4 : e ≤ e' := WithBot.coe_le_coe.1 (le_of_le_of_eq (hmin _ g3) he'.symm)
          have := hlt t ht.2
          have := R.depth_lt (hB t ht.1).1 he'.symm (by omega)
          omega) (hq.del (filter_subset _ _))
        have h2 := ih m (B.filter (τ < ·)) _ hb' hL' (by
          intro i hi
          rw [mem_filter] at hi
          obtain ⟨g1, g2, g3⟩ := hB i hi.1
          exact ⟨g1, g2, mem_erase.2 ⟨late T i hi.2, g3⟩⟩) (by
          intro t ht
          rw [mem_filter] at ht
          obtain ⟨L2, h1, h2, h3⟩ := hq t ht.1
          obtain ⟨i, hi, hiL⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt h3 hc)
          rw [mem_filter] at hi
          obtain ⟨g1, g2⟩ := R.last_back (hB t ht.1).1 hi.2 (lt_of_lt_of_le hτ (R.mono ht.2.le))
          have g3 := R.arrived τ e i hτ g2
          have hL2 : ((e : ℕ) : WithBot ℕ) ∈ L2 := by
            by_contra hh
            exact hiL (mem_filter.2 ⟨hi.1, by omega, g1 ▸ hh⟩)
          refine ⟨L2.erase (e : ℕ), fun h => h1 (mem_of_mem_erase h), by rw [card_erase_of_mem hL2]; omega,
            le_trans (card_le_card ?_) h3⟩
          intro j hj
          rw [mem_filter, mem_filter] at hj
          exact mem_filter.2 ⟨hj.1.1, hj.2.1, fun h => hj.2.2 (mem_erase.2 ⟨late t j hj.1.2, h⟩)⟩)
        have := split3 B τ
        rw [← add_assoc m j 1] at h1 ⊢
        rw [← pas D (m+j), mul_add (s+1)]
        omega
    intro k A hd hq
    rcases A.eq_empty_or_nonempty with rfl | hA
    · exact Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
    have hT := A.max'_mem hA
    obtain ⟨L, h1, h2, h3⟩ := hq _ hT
    have h4 := card_filter_add_card_filter_not (s := A) (fun i => i ≤ A.max' hA ∧ R.last (A.max' hA) i ∉ L)
    have := peel (A.max' hA) k 0 (A.filter (fun i => ¬ (i ≤ A.max' hA ∧ R.last (A.max' hA) i ∉ L))) L h1 h2
      (fun i hi => by
        rw [mem_filter] at hi
        have := A.le_max' i hi.1
        exact ⟨this, hd _ hT i hi.1 this, by by_contra hh; exact hi.2 ⟨this, hh⟩⟩)
      (by rw [zero_add]; exact hq.del (filter_subset _ _))
    simp only [zero_add, Nat.choose_zero_right] at this
    omega

/-- floors at n = 4,096: 28 / 11 / 4 -/
theorem floors (D : ℕ) (A : Finset ℕ) (hA : 4096 ≤ A.card) (hd : R.Dep A D) :
    (R.Cov A 2 9 → 28 ≤ D) ∧ (R.Cov A 3 13 → 11 ≤ D) ∧ (R.Cov A 7 24 → 4 ≤ D) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> by_contra hc <;> have h1 := R.arrivals_le_cover _ _ _ A hd h
  · have : (D+2).choose 2 ≤ Nat.choose 29 2 := Nat.choose_le_choose _ (by omega)
    have : Nat.choose 29 2 = 406 := by decide
    omega
  · have : (D+3).choose 3 ≤ Nat.choose 13 3 := Nat.choose_le_choose _ (by omega)
    have : Nat.choose 13 3 = 286 := by decide
    omega
  · have : (D+7).choose 7 ≤ Nat.choose 10 7 := Nat.choose_le_choose _ (by omega)
    have : Nat.choose 10 7 = 120 := by decide
    omega

/-- at most k classes after each of the arrivals 0..n-1 -/
def KCl (n k : ℕ) : Prop := ∀ t < n, (R.nodes (range n) t).card + (R.raw (range n) t).card ≤ k

/-- in a run of any length with at most k classes after each arrival, at most C(d+1+k,k)-1 leaves end at depth <= d -/
theorem shallow (n k d : ℕ) (h : R.KCl n k) :
    ((range n).filter (fun i => R.depth (n-1) i ≤ d)).card + 1 ≤ (d+1+k).choose k := by
  apply R.arrivals_le
  · intro t ht i hi _
    rw [mem_filter, mem_range] at ht hi
    exact (R.depth_mono (by omega) i).trans hi.2
  · intro t ht
    have h0 := h t (mem_range.1 (mem_filter.1 ht).1)
    have h1 := card_le_card (R.nodes_sub (filter_subset (fun i => R.depth (n-1) i ≤ d) (range n)) t)
    have h2 := card_le_card (R.raw_sub (filter_subset (fun i => R.depth (n-1) i ≤ d) (range n)) t)
    omega

/-- depth sum >= D(n+1) - C(D+1+k,k+1) + 1 for every n, D -/
theorem depth_sum (n k : ℕ) (h : R.KCl n k) (D : ℕ) :
    D * (n+1) + 1 ≤ ∑ i ∈ range n, min (R.depth (n-1) i) D + (D+1+k).choose (k+1) := by
  induction D with
  | zero => simp [add_comm 1 k]
  | succ D ih =>
    have h1 := R.shallow n k D h
    have h2 := card_filter_add_card_filter_not (s := range n) (fun i => R.depth (n-1) i ≤ D)
    have h3 : ∑ i ∈ range n, min (R.depth (n-1) i) (D+1) = ∑ i ∈ range n, min (R.depth (n-1) i) D
        + ((range n).filter (fun i => ¬ R.depth (n-1) i ≤ D)).card := by
      rw [card_filter, ← sum_add_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      split_ifs <;> omega
    rw [h3, show D+1+1+k = (D+1+k)+1 by ring, Nat.choose_succ_succ', add_mul D 1]
    rw [card_range] at h2
    omega

/-- mean depth > (kD-1)/(k+1) at n = C(D+1+k,k)-1 -/
theorem mean (n k D : ℕ) (hk : 1 ≤ k) (hn : n + 1 = (D+1+k).choose k) (h : R.KCl n k) :
    ((k:ℤ) * D - 1) * n < (k+1) * ∑ i ∈ range n, (R.depth (n-1) i : ℤ) := by
  have h1 := R.depth_sum n k h D
  have h2 : ∑ i ∈ range n, min (R.depth (n-1) i) D ≤ ∑ i ∈ range n, R.depth (n-1) i :=
    sum_le_sum (fun i _ => min_le_left _ _)
  have h3 := Nat.choose_succ_right_eq (D+1+k) k
  rw [← hn, show D+1+k-k = D+1 by omega] at h3
  have h4 : D * (n+1) + 1 ≤ ∑ i ∈ range n, R.depth (n-1) i + (D+1+k).choose (k+1) := by omega
  generalize (D+1+k).choose (k+1) = c at *
  rw [← Nat.cast_sum]
  generalize ∑ i ∈ range n, R.depth (n-1) i = S at *
  zify at h3 h4 hk
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0:ℤ) ≤ k+1 by omega)
  have h6 : (0:ℤ) ≤ k * D := by positivity
  nlinarith
/-- Part (iv), first claim, under the constraint of (iii), which that of (ii) implies -/
theorem shallow_cover (n k s d : ℕ) (h : R.Cov (range n) k s) :
    ((range n).filter (fun i => R.depth (n-1) i ≤ d)).card + 1 ≤ (s+1) * (d+k).choose k := by
  refine R.arrivals_le_cover s d k _ ?_ (h.del (filter_subset _ _))
  intro t ht i hi _
  rw [mem_filter, mem_range] at ht hi
  exact (R.depth_mono (by omega) i).trans hi.2

/-- Part (iv), the sum of the depths: if at most N d leaves end at depth <= d, the depths add up to at least
the sum of max(0, n - N d) (the subtraction is that of ℕ) -/
theorem depth_sum_ge (n : ℕ) (N : ℕ → ℕ)
    (h : ∀ d, ((range n).filter (fun i => R.depth (n-1) i ≤ d)).card ≤ N d) (D : ℕ) :
    ∑ d ∈ range D, (n - N d) ≤ ∑ i ∈ range n, R.depth (n-1) i := by
  refine le_trans ?_ (sum_le_sum (fun i _ => min_le_left (R.depth (n-1) i) D))
  induction D with
  | zero => simp
  | succ D ih =>
    have h1 := h D
    have h2 := card_filter_add_card_filter_not (s := range n) (fun i => R.depth (n-1) i ≤ D)
    have h3 : ∑ i ∈ range n, min (R.depth (n-1) i) (D+1) = ∑ i ∈ range n, min (R.depth (n-1) i) D
        + ((range n).filter (fun i => ¬ R.depth (n-1) i ≤ D)).card := by
      rw [card_filter, ← sum_add_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      split_ifs <;> omega
    rw [h3, sum_range_succ]
    rw [card_range] at h2
    omega

/-- the sums of depths behind the means 18.1, 7.6 and 3.0 at n = 4,096 -/
theorem mean_floors :
    (R.Cov (range 4096) 2 9 → 74116 ≤ ∑ i ∈ range 4096, R.depth 4095 i) ∧
    (R.Cov (range 4096) 3 13 → 31053 ≤ ∑ i ∈ range 4096, R.depth 4095 i) ∧
    (R.Cov (range 4096) 7 24 → 12263 ≤ ∑ i ∈ range 4096, R.depth 4095 i) := by
  have key : ∀ k s D, R.Cov (range 4096) k s →
      ∑ d ∈ range D, (4096 - ((s+1) * (d+k).choose k - 1)) ≤ ∑ i ∈ range 4096, R.depth 4095 i :=
    fun k s D h => R.depth_sum_ge 4096 _ (fun d => by have := R.shallow_cover 4096 k s d h; omega) D
  exact ⟨fun h => le_of_eq_of_le (by decide +kernel) (key _ _ 28 h),
    fun h => le_of_eq_of_le (by decide +kernel) (key _ _ 11 h),
    fun h => le_of_eq_of_le (by decide +kernel) (key _ _ 4 h)⟩

/-- the constraint of (ii) implies that of (iii) -/
theorem cov_of_raw {A : Finset ℕ} {k c : ℕ}
    (h : ∀ t ∈ A, (R.nodes A t).card ≤ k ∧ (R.raw A t).card ≤ c) : R.Cov A k c := by
  intro t ht
  refine ⟨R.nodes A t, ?_, (h t ht).1, le_trans (card_le_card ?_) (h t ht).2⟩
  · simp only [nodes, mem_image, mem_filter]
    rintro ⟨i, ⟨-, -, h1⟩, h2⟩; exact h1 h2
  · intro i hi
    rw [mem_filter] at hi
    refine mem_filter.2 ⟨hi.1, hi.2.1, ?_⟩
    by_contra hb
    exact hi.2.2 (mem_image_of_mem _ (mem_filter.2 ⟨hi.1, hi.2.1, hb⟩))
end Run

/-! Equality: runs that attain the bounds, with one touch (possibly of no leaf) after each arrival. -/
open Run

/-- the run whose touch after arrival e takes the leaves T e -/
def once (T : ℕ → Finset ℕ) (h : ∀ e, ∀ i ∈ T e, i ≤ e) : Run :=
  ⟨fun t => t+1, T, fun _ _ h => by simpa using h, fun t e i h1 h2 => by have := h e i h2; omega⟩

lemma mem_ev {T h t i e} : e ∈ (once T h).ev t i ↔ e ≤ t ∧ i ∈ T e :=
  mem_filter.trans (and_congr_left' (mem_range.trans Nat.lt_succ_iff))

/-- play T1 for n arrivals, touch everything after one more, then play T2 on the later arrivals -/
def cat (T1 : ℕ → Finset ℕ) (n : ℕ) (T2 : ℕ → Finset ℕ) (e : ℕ) : Finset ℕ :=
  if e < n then T1 e else if e = n then range (n+1) else (T2 (e-(n+1))).image (· + (n+1))

section cat
variable {T1 T2 : ℕ → Finset ℕ} (h1 : ∀ e, ∀ i ∈ T1 e, i ≤ e) (h2 : ∀ e, ∀ i ∈ T2 e, i ≤ e) (n : ℕ)
include h1 h2
lemma cat_ok : ∀ e, ∀ i ∈ cat T1 n T2 e, i ≤ e := by
  intro e i hi
  unfold cat at hi
  split_ifs at hi with a b
  · exact h1 e i hi
  · simp at hi; omega
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
    have := h2 _ j hj; omega
lemma ev_early {t : ℕ} (ht : t < n) (i : ℕ) :
    (once _ (cat_ok h1 h2 n)).ev t i = (once T1 h1).ev t i := by
  refine filter_congr fun e he => ?_
  have : e < n := by simp [once] at he; omega
  simp [once, cat, this]
lemma ev_old {t i : ℕ} (ht : n ≤ t) (hi : i ≤ n) :
    (once _ (cat_ok h1 h2 n)).ev t i = insert n ((range n).filter (fun e => i ∈ T1 e)) := by
  ext e
  simp only [mem_ev, cat, mem_filter, mem_range, mem_insert]
  split_ifs with a b
  · simp [a, a.ne]; omega
  · simp [b]; omega
  · simp [a, b]; omega
lemma ev_new (t i : ℕ) :
    (once _ (cat_ok h1 h2 n)).ev (t+(n+1)) (i+(n+1)) = ((once T2 h2).ev t i).image (· + (n+1)) := by
  ext e
  simp only [mem_ev, cat, mem_image]
  split_ifs with a b
  · constructor
    · rintro ⟨-, h⟩; have := h1 _ _ h; omega
    · rintro ⟨x, -, h⟩; omega
  · simp [b]; omega
  · obtain ⟨x, rfl⟩ : ∃ x, e = x + (n+1) := ⟨e - (n+1), by omega⟩
    simp
lemma last_old {t i : ℕ} (ht : n ≤ t) (hi : i ≤ n) :
    (once _ (cat_ok h1 h2 n)).last t i = (n : ℕ) := by
  unfold last
  rw [ev_old h1 h2 n ht hi]
  refine le_antisymm (Finset.max_le fun a ha => ?_) (le_max (mem_insert_self _ _))
  simp only [mem_insert, mem_filter, mem_range] at ha
  exact WithBot.coe_le_coe.2 (show a ≤ n by omega)
lemma last_new (t i : ℕ) :
    (once _ (cat_ok h1 h2 n)).last (t+(n+1)) (i+(n+1)) = ((once T2 h2).last t i).map (· + (n+1)) := by
  unfold last
  rw [ev_new h1 h2]
  generalize (once T2 h2).ev t i = s
  have hf : Monotone (WithBot.map (· + (n+1)) : WithBot ℕ → WithBot ℕ) :=
    WithBot.monotone_map_iff.2 fun _ _ h => by simpa using h
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s _ ih => rw [image_insert, max_insert, max_insert, ih, hf.map_max]; rfl
end cat

theorem attain (Q : ℕ → ℕ → ℕ → Prop) (N : ℕ → ℕ → ℕ)
    (Qm : ∀ a b k a' b', a' ≤ a → b' ≤ b → Q a b k → Q a' b' k)
    (Qs : ∀ a b k, Q a b k → Q (a+1) b (k+1)) (Q1 : ∀ k, Q 1 0 (k+1))
    (N0 : ∀ D k, D = 0 ∨ k = 0 → Q 0 (N D k) k)
    (Np : ∀ D k, N (D+1) (k+1) = N (D+1) k + (N D (k+1) + 1)) (D k : ℕ) :
    ∃ T h, (once T h).Dep (range (N D k)) D ∧ ∀ t ∈ range (N D k),
      Q ((once T h).nodes (range (N D k)) t).card ((once T h).raw (range (N D k)) t).card k := by
  have base : ∀ D k, D = 0 ∨ k = 0 → ∃ T h, (once T h).Dep (range (N D k)) D ∧ ∀ t ∈ range (N D k),
      Q ((once T h).nodes (range (N D k)) t).card ((once T h).raw (range (N D k)) t).card k := by
    intro D k h0
    refine ⟨fun _ => ∅, by simp, fun t _ i _ _ => by simp [depth, ev, once], fun t _ => ?_⟩
    refine Qm _ _ _ _ _ ?_ ?_ (N0 D k h0)
    · simp [nodes, last, ev, once]
    · exact (card_filter_le _ _).trans (by simp)
  induction D generalizing k with
  | zero => exact base 0 k (Or.inl rfl)
  | succ D ihD =>
    induction k with
    | zero => exact base _ 0 (Or.inr rfl)
    | succ k ihk =>
      obtain ⟨T1, h1, d1, q1⟩ := ihD (k+1)
      obtain ⟨T2, h2, d2, q2⟩ := ihk
      rw [Np]
      generalize N D (k+1) = n at *
      generalize N (D+1) k = m at *
      refine ⟨cat T1 n T2, cat_ok h1 h2 n, fun t ht i hi hit => ?_, fun t ht => ?_⟩
      · rw [mem_range] at ht hi
        unfold depth
        by_cases a : t < n
        · rw [ev_early h1 h2 n a]
          exact (d1 t (mem_range.2 a) i (mem_range.2 (by omega)) hit).trans (by omega)
        by_cases b : i ≤ n
        · rw [ev_old h1 h2 n (by omega) b]
          refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          rcases b.eq_or_lt with rfl | b
          · rw [filter_false_of_mem]; · simp
            intro e he hh; have := h1 e _ hh; simp at he; omega
          · have := d1 (n-1) (mem_range.2 (by omega)) i (mem_range.2 b) (by omega)
            simpa [depth, ev, once, show n - 1 + 1 = n by omega] using this
        · obtain ⟨i, rfl⟩ : ∃ x, i = x + (n+1) := ⟨i - (n+1), by omega⟩
          obtain ⟨t, rfl⟩ : ∃ x, t = x + (n+1) := ⟨t - (n+1), by omega⟩
          rw [ev_new h1 h2]
          exact card_image_le.trans (d2 t (mem_range.2 (by omega)) i (mem_range.2 (by omega)) (by omega))
      · rw [mem_range] at ht
        rcases lt_trichotomy t n with a | rfl | a
        · have e : ∀ i, (once _ (cat_ok h1 h2 n)).last t i = (once T1 h1).last t i := fun i => by
            unfold last; rw [ev_early h1 h2 n a]
          refine Qm _ _ _ _ _ (card_le_card fun x hx => ?_) (card_le_card fun x hx => ?_) (q1 t (mem_range.2 a))
          · simp only [nodes, e, mem_image, mem_filter, mem_range] at hx ⊢
            obtain ⟨i, ⟨-, u, v⟩, w⟩ := hx
            exact ⟨i, ⟨by omega, u, v⟩, w⟩
          · simp only [raw, e, mem_filter, mem_range] at hx ⊢
            exact ⟨by omega, hx.2⟩
        · refine Qm _ _ _ _ _ (card_le_one_iff_subset_singleton.2 ⟨((t : ℕ) : WithBot ℕ), fun x hx => ?_⟩)
            (le_of_eq (card_eq_zero.2 (filter_false_of_mem fun i _ hh => ?_))) (Q1 k)
          · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
            rw [last_old h1 h2 t le_rfl (mem_filter.1 hi).2.1]; simp
          · have := last_old h1 h2 t le_rfl hh.1
            rw [hh.2] at this; simp at this
        · obtain ⟨t, rfl⟩ : ∃ x, t = x + (n+1) := ⟨t - (n+1), by omega⟩
          refine Qm _ _ _ _ _ ?_ ?_ (Qs _ _ _ (q2 t (mem_range.2 (by omega))))
          · refine le_trans (card_le_card (t := insert ((n : ℕ) : WithBot ℕ)
              (((once T2 h2).nodes (range m) t).image (WithBot.map (· + (n+1))))) fun x hx => ?_)
              ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))
            obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
            simp only [mem_filter, mem_range] at hi
            by_cases b : i ≤ n
            · rw [last_old h1 h2 n (by omega) b]; simp
            · obtain ⟨i, rfl⟩ : ∃ x, i = x + (n+1) := ⟨i - (n+1), by omega⟩
              rw [last_new h1 h2] at hi ⊢
              refine mem_insert_of_mem (mem_image_of_mem _ (mem_image_of_mem _
                (mem_filter.2 ⟨mem_range.2 (by omega), by omega, fun hb => hi.2.2 (by rw [hb]; rfl)⟩)))
          · refine le_trans (card_le_card (t := ((once T2 h2).raw (range m) t).image (· + (n+1)))
              fun i hi => ?_) card_image_le
            simp only [raw, mem_filter, mem_range] at hi
            by_cases b : i ≤ n
            · have := last_old h1 h2 n (t := t + (n+1)) (by omega) b
              rw [hi.2.2] at this; simp at this
            · obtain ⟨i, rfl⟩ : ∃ x, i = x + (n+1) := ⟨i - (n+1), by omega⟩
              rw [last_new h1 h2] at hi
              exact mem_image_of_mem _ (mem_filter.2 ⟨mem_range.2 (by omega), by omega, by simpa using hi.2.2⟩)

/-- Equality in (i): a run with C(D+1+k,k) - 1 arrivals, depth <= D and at most k classes -/
theorem attain_classes (D k : ℕ) : ∃ (R : Run) (n : ℕ), n + 1 = (D+1+k).choose k ∧
    R.Dep (range n) D ∧ R.KCl n k := by
  have pos : ∀ D k, 0 < (D+1+k).choose k := fun D k => Nat.choose_pos (by omega)
  obtain ⟨T, h, a, b⟩ := attain (fun a b k => a + b ≤ k) (fun D k => (D+1+k).choose k - 1)
    (by intros; omega) (by intros; omega) (by intros; omega)
    (by rintro D k (rfl | rfl) <;> simp [add_comm 1])
    (fun D k => by have := pas (D+1) k; have := pos D (k+1); have := pos (D+1) k; omega) D k
  exact ⟨_, _, by have := pos D k; omega, a, fun t ht => b t (mem_range.2 ht)⟩

/-- Equality in (ii) and (iii): a run with (c+1) C(D+k,k) - 1 arrivals, depth <= D, at most k node classes
and at most c raw leaves -/
theorem attain_raw (D k c : ℕ) : ∃ (R : Run) (n : ℕ), n + 1 = (c+1) * (D+k).choose k ∧
    R.Dep (range n) D ∧ (∀ t ∈ range n, (R.nodes (range n) t).card ≤ k ∧ (R.raw (range n) t).card ≤ c) ∧
    R.Cov (range n) k c := by
  have pos : ∀ D k : ℕ, 0 < (c+1) * (D+k).choose k := fun D k =>
    Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  obtain ⟨T, h, a, b⟩ := attain (fun a b k => a ≤ k ∧ b ≤ c) (fun D k => (c+1) * (D+k).choose k - 1)
    (by intros; omega) (by intros; omega) (by intros; omega)
    (by rintro D k (rfl | rfl) <;> simp)
    (fun D k => by
      have := congrArg ((c+1) * ·) (pas D k)
      have := pos D (k+1); have := pos (D+1) k
      simp only [mul_add (c+1)] at *; omega) D k
  exact ⟨_, _, by have := pos D k; omega, a, b, cov_of_raw _ b⟩

/-- Part (v), before taking roots: D = D(n,k) is the D with C(D+k,k) <= n < C(D+1+k,k) -/
theorem root_bounds (n k D : ℕ) (h1 : (D+k).choose k ≤ n) (h2 : n < (D+1+k).choose k) :
    (D+1)^k ≤ k.factorial * n ∧ k.factorial * n < (D+1+k)^k := by
  constructor
  · refine (Nat.pow_succ_le_ascFactorial (D+1) k).trans ?_
    rw [Nat.ascFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left _ h1
  · refine lt_of_lt_of_le ?_ (Nat.ascFactorial_le_pow_add (D+1) k)
    rw [Nat.ascFactorial_eq_factorial_mul_choose]
    exact Nat.mul_lt_mul_of_pos_left h2 k.factorial_pos
end Touch
#print axioms Touch.Run.arrivals_le
#print axioms Touch.Run.arrivals_le_raw
#print axioms Touch.Run.arrivals_le_cover
#print axioms Touch.Run.floors
#print axioms Touch.Run.shallow
#print axioms Touch.Run.shallow_cover
#print axioms Touch.Run.depth_sum_ge
#print axioms Touch.Run.mean
#print axioms Touch.Run.mean_floors
#print axioms Touch.attain_classes
#print axioms Touch.attain_raw
#print axioms Touch.root_bounds
