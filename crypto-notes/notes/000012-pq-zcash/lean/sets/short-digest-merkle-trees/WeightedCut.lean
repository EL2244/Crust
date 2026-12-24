import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
The sampler of cuts behind Theorem 5, the lower bound on digests read.
Nodes V, edges E u v ("v is an input of call u"), symbols S, root set Y.
Call outputs weigh at least 1, symbols weigh anything nonnegative.
-/

open Finset

namespace WeightedCut

variable {V : Type*} [Fintype V] [DecidableEq V] (E : V → V → Prop) [DecidableRel E]

/-- Inputs of W that lie outside W. -/
def N (W : Finset V) : Finset V :=
  univ.filter (fun v => v ∉ W ∧ ∃ u ∈ W, E u v)

lemma mem_N {W : Finset V} {v : V} : v ∈ N E W ↔ v ∉ W ∧ ∃ u ∈ W, E u v := by
  simp [N]

/-- Weight of the inputs of W outside W and outside the invented calls X. -/
noncomputable def f (c : V → ℝ) (X W : Finset V) : ℝ := ∑ v ∈ N E W \ X, c v

/-- Weight of the symbols that are inputs of W. -/
noncomputable def sw (c : V → ℝ) (S W : Finset V) : ℝ := ∑ v ∈ N E W ∩ S, c v

lemma f_nonneg {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) (X W : Finset V) : 0 ≤ f E c X W :=
  sum_nonneg (fun v _ => hc v)

lemma sw_nonneg {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) (S W : Finset V) : 0 ≤ sw E c S W :=
  sum_nonneg (fun v _ => hc v)

lemma f_submod {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) (X A B : Finset V) :
    f E c X (A ∪ B) + f E c X (A ∩ B) ≤ f E c X A + f E c X B := by
  unfold f
  have h1 : (N E (A ∪ B) \ X) ∪ (N E (A ∩ B) \ X) ⊆ (N E A \ X) ∪ (N E B \ X) := by
    intro v hv
    simp only [mem_union, mem_sdiff, mem_N, mem_inter] at hv ⊢
    rcases hv with ⟨⟨hn, u, hu, he⟩, hx⟩ | ⟨⟨hn, u, hu, he⟩, hx⟩
    · rcases hu with hu | hu
      · exact Or.inl ⟨⟨fun h => hn (Or.inl h), u, hu, he⟩, hx⟩
      · exact Or.inr ⟨⟨fun h => hn (Or.inr h), u, hu, he⟩, hx⟩
    · by_cases hA : v ∈ A
      · exact Or.inr ⟨⟨fun h => hn ⟨hA, h⟩, u, hu.2, he⟩, hx⟩
      · exact Or.inl ⟨⟨hA, u, hu.1, he⟩, hx⟩
  have h2 : (N E (A ∪ B) \ X) ∩ (N E (A ∩ B) \ X) ⊆ (N E A \ X) ∩ (N E B \ X) := by
    intro v hv
    simp only [mem_union, mem_sdiff, mem_N, mem_inter] at hv ⊢
    obtain ⟨⟨⟨hn, _⟩, hx⟩, ⟨⟨_, u, hu, he⟩, _⟩⟩ := hv
    exact ⟨⟨⟨fun h => hn (Or.inl h), u, hu.1, he⟩, hx⟩,
      ⟨⟨fun h => hn (Or.inr h), u, hu.2, he⟩, hx⟩⟩
  have e1 : ∑ v ∈ (N E (A ∪ B) \ X) ∪ (N E (A ∩ B) \ X), c v
      + ∑ v ∈ (N E (A ∪ B) \ X) ∩ (N E (A ∩ B) \ X), c v
      = ∑ v ∈ N E (A ∪ B) \ X, c v + ∑ v ∈ N E (A ∩ B) \ X, c v := sum_union_inter
  have e2 : ∑ v ∈ (N E A \ X) ∪ (N E B \ X), c v + ∑ v ∈ (N E A \ X) ∩ (N E B \ X), c v
      = ∑ v ∈ N E A \ X, c v + ∑ v ∈ N E B \ X, c v := sum_union_inter
  have c1 := sum_le_sum_of_subset_of_nonneg (f := c) h1 (fun v _ _ => hc v)
  have c2 := sum_le_sum_of_subset_of_nonneg (f := c) h2 (fun v _ _ => hc v)
  linarith

lemma f_insert_of_mem (c : V → ℝ) {X W : Finset V} {u : V} (hu : u ∈ N E W) (hx : u ∉ X) :
    f E c (insert u X) W + c u = f E c X W := by
  unfold f
  have h : N E W \ insert u X = (N E W \ X).erase u := by
    ext v
    simp only [mem_sdiff, mem_insert, mem_erase]
    tauto
  rw [h]
  exact sum_erase_add _ _ (mem_sdiff.mpr ⟨hu, hx⟩)

/-- W contains Y and avoids the symbols S and the invented calls X. -/
def Adm (S X Y W : Finset V) : Prop := Y ⊆ W ∧ Disjoint W S ∧ Disjoint W X

lemma exists_min (c : V → ℝ) (S X Y : Finset V) (h : Adm S X Y Y) :
    ∃ W, Adm S X Y W ∧ ∀ W', Adm S X Y W' → f E c X W ≤ f E c X W' := by
  classical
  let T : Finset (Finset V) := univ.filter (fun W => Adm S X Y W)
  have hT : T.Nonempty := ⟨Y, by simp [T, h]⟩
  obtain ⟨W, hW, hmin⟩ := exists_min_image T (f E c X) hT
  exact ⟨W, (mem_filter.mp hW).2, fun W' hW' => hmin W' (mem_filter.mpr ⟨mem_univ _, hW'⟩)⟩

/-- p = (X, W): a cut. The computed calls W contain Y, and their inputs are invented calls X or symbols. -/
def Good (S Y : Finset V) (p : Finset V × Finset V) : Prop :=
  Y ⊆ p.2 ∧ Disjoint p.2 S ∧ Disjoint p.2 p.1 ∧ Disjoint p.1 S ∧ N E p.2 ⊆ p.1 ∪ S

/-- Mass of the pairs whose invented calls miss A, discounted by the symbol weight. -/
noncomputable def val (c : V → ℝ) (S : Finset V) (μ : Finset V × Finset V → ℝ)
    (A : Finset V) : ℝ :=
  ∑ p, if Disjoint p.1 A then μ p * (2 : ℝ) ^ (-(sw E c S p.2)) else 0

lemma two_pos' (x : ℝ) : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x

lemma two_mono {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

lemma two_add (x y : ℝ) : (2 : ℝ) ^ (x + y) = (2 : ℝ) ^ x * (2 : ℝ) ^ y :=
  Real.rpow_add (by norm_num) x y

lemma val_nonneg (c : V → ℝ) (S : Finset V) {μ : Finset V × Finset V → ℝ}
    (hμ : ∀ p, 0 ≤ μ p) (A : Finset V) : 0 ≤ val E c S μ A := by
  refine sum_nonneg (fun p _ => ?_)
  split_ifs
  · exact mul_nonneg (hμ p) (two_pos' _).le
  · exact le_refl _

lemma val_anti (c : V → ℝ) (S : Finset V) {μ : Finset V × Finset V → ℝ}
    (hμ : ∀ p, 0 ≤ μ p) {A B : Finset V} (h : A ⊆ B) : val E c S μ B ≤ val E c S μ A := by
  refine sum_le_sum (fun p _ => ?_)
  by_cases hB : Disjoint p.1 B
  · have hA : Disjoint p.1 A := hB.mono_right h
    simp only [hA, hB, ite_true, le_refl]
  · simp only [hB, ite_false]
    split_ifs
    · exact mul_nonneg (hμ p) (two_pos' _).le
    · exact le_refl _

lemma val_mix (c : V → ℝ) (S : Finset V) (μ₁ μ₂ : Finset V × Finset V → ℝ) (a b : ℝ)
    (A : Finset V) :
    val E c S (fun p => a * μ₁ p + b * μ₂ p) A = a * val E c S μ₁ A + b * val E c S μ₂ A := by
  unfold val
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun p _ => ?_)
  split_ifs
  · ring
  · ring

/-- The sampler, by induction on the number of undecided nodes. -/
theorem sampler_aux {c : V → ℝ} {S : Finset V} (hc : ∀ v, 0 ≤ c v) (h1 : ∀ v, v ∉ S → 1 ≤ c v)
    (n : ℕ) :
    ∀ (X Y : Finset V) (m : ℝ), (univ \ (Y ∪ X)).card ≤ n → Disjoint X S → Adm S X Y Y →
      (∀ W, Adm S X Y W → m ≤ f E c X W) →
      ∃ μ : Finset V × Finset V → ℝ, (∀ p, 0 ≤ μ p) ∧ (∑ p, μ p = 1) ∧
        (∀ p, μ p ≠ 0 → Good E S Y p) ∧
        ∀ A, Adm S X Y A → (2 : ℝ) ^ (-(2 * f E c X A - m)) ≤ val E c S μ A := by
  have stop : ∀ (X Y : Finset V) (m : ℝ), Disjoint X S → Adm S X Y Y → N E Y ⊆ X ∪ S →
      (∀ W, Adm S X Y W → m ≤ f E c X W) →
      ∃ μ : Finset V × Finset V → ℝ, (∀ p, 0 ≤ μ p) ∧ (∑ p, μ p = 1) ∧
        (∀ p, μ p ≠ 0 → Good E S Y p) ∧
        ∀ A, Adm S X Y A → (2 : ℝ) ^ (-(2 * f E c X A - m)) ≤ val E c S μ A := by
    intro X Y m hXS hY hN hm
    refine ⟨fun p => if p = (X, Y) then 1 else 0, ?_, by simp, ?_, ?_⟩
    · intro p
      dsimp only
      split_ifs <;> norm_num
    · intro p hp
      have : p = (X, Y) := by
        by_contra hne
        exact hp (by simp [hne])
      subst this
      exact ⟨Subset.refl _, hY.2.1, hY.2.2, hXS, hN⟩
    · intro A hA
      have hv : val E c S (fun p => if p = (X, Y) then 1 else 0) A
          = (2 : ℝ) ^ (-(sw E c S Y)) := by
        unfold val
        rw [sum_eq_single (X, Y)]
        · simp [hA.2.2.symm]
        · intro p _ hp
          simp [hp]
        · intro h
          exact absurd (mem_univ _) h
      rw [hv]
      have hsub : N E Y ∩ S ⊆ N E A \ X := by
        intro v hv
        obtain ⟨hvN, hvS⟩ := mem_inter.mp hv
        obtain ⟨_, a, haY, hae⟩ := (mem_N E).mp hvN
        refine mem_sdiff.mpr ⟨(mem_N E).mpr ⟨fun h => disjoint_left.mp hA.2.1 h hvS,
          a, hA.1 haY, hae⟩, fun h => disjoint_left.mp hXS h hvS⟩
      have h2 : sw E c S Y ≤ f E c X A :=
        sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hc v)
      have h3 := hm A hA
      exact two_mono (by linarith)
  induction n with
  | zero =>
    intro X Y m hn hXS hY hm
    refine stop X Y m hXS hY ?_ hm
    have h0 : univ \ (Y ∪ X) = ∅ := card_eq_zero.mp (by omega)
    intro v hv
    have hvu : v ∈ Y ∪ X := sdiff_eq_empty_iff_subset.mp h0 (mem_univ v)
    rcases mem_union.mp hvu with h | h
    · exact absurd h ((mem_N E).mp hv).1
    · exact mem_union_left _ h
  | succ n ih =>
    intro X Y m hn hXS hY hm
    by_cases hN : N E Y ⊆ X ∪ S
    · exact stop X Y m hXS hY hN hm
    obtain ⟨u, huN, huXS⟩ := not_subset.mp hN
    have huX : u ∉ X := fun h => huXS (mem_union_left _ h)
    have huS : u ∉ S := fun h => huXS (mem_union_right _ h)
    obtain ⟨huY, b, hbY, hbe⟩ := (mem_N E).mp huN
    have hcu := h1 u huS
    have hmem : u ∈ (univ : Finset V) \ (Y ∪ X) := by
      simp only [mem_sdiff, mem_univ, mem_union, true_and]
      tauto
    have hcard := card_erase_add_one hmem
    have hn1 : (univ \ (insert u Y ∪ X)).card ≤ n := by
      have h : (univ : Finset V) \ (insert u Y ∪ X) = (univ \ (Y ∪ X)).erase u := by
        ext v
        simp only [mem_sdiff, mem_insert, mem_erase, mem_univ, mem_union]
        tauto
      rw [h]
      omega
    have hn2 : (univ \ (Y ∪ insert u X)).card ≤ n := by
      have h : (univ : Finset V) \ (Y ∪ insert u X) = (univ \ (Y ∪ X)).erase u := by
        ext v
        simp only [mem_sdiff, mem_insert, mem_erase, mem_univ, mem_union]
        tauto
      rw [h]
      omega
    -- branch 1: u joins the root side
    have hY1 : Adm S X (insert u Y) (insert u Y) :=
      ⟨Subset.refl _, disjoint_insert_left.mpr ⟨huS, hY.2.1⟩,
        disjoint_insert_left.mpr ⟨huX, hY.2.2⟩⟩
    obtain ⟨W1, hW1, hmin1⟩ := exists_min E c S X (insert u Y) hY1
    have hW1Y : Y ⊆ W1 := (subset_insert _ _).trans hW1.1
    have hρ : m ≤ f E c X W1 := hm W1 ⟨hW1Y, hW1.2.1, hW1.2.2⟩
    obtain ⟨μ₁, p1, s1, g1, H1⟩ := ih X (insert u Y) (f E c X W1) hn1 hXS hY1 hmin1
    -- branch 2: u is invented
    have hY2 : Adm S (insert u X) Y Y :=
      ⟨Subset.refl _, hY.2.1, disjoint_insert_right.mpr ⟨huY, hY.2.2⟩⟩
    obtain ⟨μ₂, p2, s2, g2, H2⟩ := ih (insert u X) Y (m - c u) hn2
      (disjoint_insert_left.mpr ⟨huS, hXS⟩) hY2 (by
        intro W hW
        have hX' := disjoint_insert_right.mp hW.2.2
        have huNW : u ∈ N E W := (mem_N E).mpr ⟨hX'.1, b, hW.1 hbY, hbe⟩
        have e := f_insert_of_mem E c huNW huX
        have h := hm W ⟨hW.1, hW.2.1, hX'.2⟩
        linarith)
    set y : ℝ := (2 : ℝ) ^ (-(f E c X W1 - m)) with hy
    have hy0 : 0 < y := two_pos' _
    have hy1 : y ≤ 1 := by
      have := two_mono (x := -(f E c X W1 - m)) (y := 0) (by linarith)
      rwa [Real.rpow_zero] at this
    refine ⟨fun p => y * μ₁ p + (1 - y) * μ₂ p, ?_, ?_, ?_, ?_⟩
    · intro p
      exact add_nonneg (mul_nonneg hy0.le (p1 p)) (mul_nonneg (by linarith) (p2 p))
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, s1, s2]
      ring
    · intro p hp
      by_cases e1 : μ₁ p = 0
      · have e2 : μ₂ p ≠ 0 := by
          intro e2
          exact hp (by simp [e1, e2])
        exact g2 p e2
      · have g := g1 p e1
        exact ⟨(subset_insert _ _).trans g.1, g.2⟩
    · intro A hA
      rw [val_mix]
      set t : ℝ := (2 : ℝ) ^ (-(2 * f E c X A - m)) with ht
      have ht0 : 0 < t := two_pos' _
      have v2 := val_nonneg E c S p2 A
      by_cases huA : u ∈ A
      · have h := H1 A ⟨insert_subset huA hA.1, hA.2.1, hA.2.2⟩
        have e : t = y * (2 : ℝ) ^ (-(2 * f E c X A - f E c X W1)) := by
          rw [ht, hy, ← two_add]
          congr 1
          ring
        have h' := mul_le_mul_of_nonneg_left h hy0.le
        have h'' : 0 ≤ (1 - y) * val E c S μ₂ A := mul_nonneg (by linarith) v2
        linarith
      · have huNA : u ∈ N E A := (mem_N E).mpr ⟨huA, b, hA.1 hbY, hbe⟩
        have eA := f_insert_of_mem E c huNA huX
        have hdel : 2 * t ≤ val E c S μ₂ A := by
          have h := H2 A ⟨hA.1, hA.2.1, disjoint_insert_right.mpr ⟨huA, hA.2.2⟩⟩
          have e : 2 * t = (2 : ℝ) ^ ((1 : ℝ) + -(2 * f E c X A - m)) := by
            rw [two_add, Real.rpow_one]
          rw [e]
          exact (two_mono (by linarith)).trans h
        have hadd : y * t ≤ val E c S μ₁ A := by
          have hA' : Adm S X (insert u Y) (A ∪ W1) :=
            ⟨hW1.1.trans subset_union_right, disjoint_union_left.mpr ⟨hA.2.1, hW1.2.1⟩,
              disjoint_union_left.mpr ⟨hA.2.2, hW1.2.2⟩⟩
          have h := H1 (A ∪ W1) hA'
          have hs := f_submod E hc X A W1
          have hi := hm (A ∩ W1) ⟨subset_inter hA.1 hW1Y,
            hA.2.1.mono_left inter_subset_left, hA.2.2.mono_left inter_subset_left⟩
          have e : y * t = (2 : ℝ) ^ (-(f E c X W1 - m) + -(2 * f E c X A - m)) := by
            rw [two_add]
          rw [e]
          exact ((two_mono (by linarith)).trans h).trans
            (val_anti E c S p1 subset_union_left)
        have a1 := mul_le_mul_of_nonneg_left hadd hy0.le
        have a2 := mul_le_mul_of_nonneg_left hdel (show 0 ≤ 1 - y by linarith)
        have a3 : 0 ≤ (1 - y) ^ 2 * t := mul_nonneg (sq_nonneg _) ht0.le
        nlinarith

/-- The biased sampler. m is any lower bound on f over the admissible sets of calls. -/
theorem sampler {c : V → ℝ} {S : Finset V} (hc : ∀ v, 0 ≤ c v) (h1 : ∀ v, v ∉ S → 1 ≤ c v)
    (X Y : Finset V) (m : ℝ) (hX : Disjoint X S) (hY : Adm S X Y Y)
    (hm : ∀ W, Adm S X Y W → m ≤ f E c X W) :
    ∃ μ : Finset V × Finset V → ℝ, (∀ p, 0 ≤ μ p) ∧ (∑ p, μ p = 1) ∧
      (∀ p, μ p ≠ 0 → Good E S Y p) ∧
      ∀ A, Adm S X Y A → (2 : ℝ) ^ (-(2 * f E c X A - m)) ≤ val E c S μ A :=
  sampler_aux E hc h1 _ X Y m le_rfl hX hY hm

/-- The weighted cut lemma. -/
theorem weighted_cut {c : V → ℝ} {S : Finset V} (hc : ∀ v, 0 ≤ c v)
    (h1 : ∀ v, v ∉ S → 1 ≤ c v) (Y : Finset V) (hY : Disjoint Y S) :
    ∃ μ : Finset V × Finset V → ℝ, (∀ p, 0 ≤ μ p) ∧ (∑ p, μ p = 1) ∧
      (∀ p, μ p ≠ 0 → Y ⊆ p.2 ∧ Disjoint p.2 S ∧ Disjoint p.2 p.1 ∧ Disjoint p.1 S ∧
        N E p.2 ⊆ p.1 ∪ S) ∧
      ∀ A, Y ⊆ A → Disjoint A S →
        (2 : ℝ) ^ (-(2 * ∑ v ∈ N E A, c v)) ≤
          ∑ p : Finset V × Finset V, if Disjoint p.1 A
            then μ p * (2 : ℝ) ^ (-(∑ v ∈ N E p.2 ∩ S, c v)) else 0 := by
  obtain ⟨μ, h0, hs, hg, H⟩ := sampler E hc h1 ∅ Y 0 (disjoint_empty_left _)
    ⟨Subset.refl _, hY, disjoint_empty_right _⟩ (fun W _ => f_nonneg E hc _ _)
  refine ⟨μ, h0, hs, hg, ?_⟩
  intro A hYA hAS
  have h := H A ⟨hYA, hAS, disjoint_empty_right _⟩
  simpa [f, val, sw] using h

open Classical in
/-- Mass of the pairs that miss A and fix symbol weight at most G. -/
theorem weighted_mass {c : V → ℝ} {S : Finset V} (hc : ∀ v, 0 ≤ c v)
    (h1 : ∀ v, v ∉ S → 1 ≤ c v) (Y : Finset V) (hY : Disjoint Y S) :
    ∃ μ : Finset V × Finset V → ℝ, (∀ p, 0 ≤ μ p) ∧ (∑ p, μ p = 1) ∧
      (∀ p, μ p ≠ 0 → Good E S Y p) ∧
      ∀ (G : ℝ) (A : Finset V), Y ⊆ A → Disjoint A S →
        (2 : ℝ) ^ (-(2 * ∑ v ∈ N E A, c v)) - (2 : ℝ) ^ (-G) ≤
          ∑ p : Finset V × Finset V,
            if Disjoint p.1 A ∧ (∑ v ∈ N E p.2 ∩ S, c v) ≤ G then μ p else 0 := by
  obtain ⟨μ, h0, hs, hg, H⟩ := weighted_cut E hc h1 Y hY
  refine ⟨μ, h0, hs, hg, ?_⟩
  intro G A hYA hAS
  have h := H A hYA hAS
  have hterm : ∀ p : Finset V × Finset V,
      (if Disjoint p.1 A then μ p * (2 : ℝ) ^ (-(∑ v ∈ N E p.2 ∩ S, c v)) else 0) ≤
        (if Disjoint p.1 A ∧ (∑ v ∈ N E p.2 ∩ S, c v) ≤ G then μ p else 0)
          + μ p * (2 : ℝ) ^ (-G) := by
    intro p
    have hG : 0 ≤ μ p * (2 : ℝ) ^ (-G) := mul_nonneg (h0 p) (two_pos' _).le
    by_cases hd : Disjoint p.1 A
    · by_cases hw : (∑ v ∈ N E p.2 ∩ S, c v) ≤ G
      · rw [ite_eq_left hd, ite_eq_left ⟨hd, hw⟩]
        have hs0 : 0 ≤ ∑ v ∈ N E p.2 ∩ S, c v := sum_nonneg (fun v _ => hc v)
        have h2 : (2 : ℝ) ^ (-(∑ v ∈ N E p.2 ∩ S, c v)) ≤ 1 := by
          have := two_mono (x := -(∑ v ∈ N E p.2 ∩ S, c v)) (y := 0) (by linarith)
          simpa using this
        have h3 := mul_le_mul_of_nonneg_left h2 (h0 p)
        linarith
      · rw [ite_eq_left hd, ite_eq_right (fun h => hw h.2)]
        have h2 : (2 : ℝ) ^ (-(∑ v ∈ N E p.2 ∩ S, c v)) ≤ (2 : ℝ) ^ (-G) :=
          two_mono (by linarith [not_le.mp hw])
        have h3 := mul_le_mul_of_nonneg_left h2 (h0 p)
        linarith
    · rw [ite_eq_right hd, ite_eq_right (fun h => hd h.1)]
      linarith
  have hsum := sum_le_sum (s := univ) (fun p _ => hterm p)
  rw [sum_add_distrib, ← sum_mul, hs, one_mul] at hsum
  linarith

open Classical in
/-- Averaged form: one pair serves a distribution of evaluated sets. -/
theorem weighted_pigeon {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω)
    (hsum : ∑ ω, π ω = 1) {c : V → ℝ} {S : Finset V} (hc : ∀ v, 0 ≤ c v)
    (h1 : ∀ v, v ∉ S → 1 ≤ c v) (Y : Finset V) (hY : Disjoint Y S) (G : ℝ)
    (A : Ω → Finset V) (hYA : ∀ ω, Y ⊆ A ω) (hAS : ∀ ω, Disjoint (A ω) S)
    (hpos : (2 : ℝ) ^ (-G) < ∑ ω, π ω * (2 : ℝ) ^ (-(2 * ∑ v ∈ N E (A ω), c v))) :
    ∃ p : Finset V × Finset V, Good E S Y p ∧ (∑ v ∈ N E p.2 ∩ S, c v) ≤ G ∧
      (∑ ω, π ω * (2 : ℝ) ^ (-(2 * ∑ v ∈ N E (A ω), c v))) - (2 : ℝ) ^ (-G) ≤
        ∑ ω, if Disjoint p.1 (A ω) then π ω else 0 := by
  obtain ⟨μ, h0, hs, hg, H⟩ := weighted_mass E hc h1 Y hY
  set L : ℝ := (∑ ω, π ω * (2 : ℝ) ^ (-(2 * ∑ v ∈ N E (A ω), c v))) - (2 : ℝ) ^ (-G) with hL
  have hL0 : 0 < L := by linarith
  let g : Finset V × Finset V → ℝ := fun p =>
    ∑ ω, if Disjoint p.1 (A ω) ∧ (∑ v ∈ N E p.2 ∩ S, c v) ≤ G then π ω else 0
  have havg : L ≤ ∑ p, μ p * g p := by
    have e1 : L = ∑ ω, π ω * ((2 : ℝ) ^ (-(2 * ∑ v ∈ N E (A ω), c v)) - (2 : ℝ) ^ (-G)) := by
      simp only [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hsum, one_mul]
    have e2 : ∑ p, μ p * g p = ∑ ω, π ω * ∑ p : Finset V × Finset V,
        if Disjoint p.1 (A ω) ∧ (∑ v ∈ N E p.2 ∩ S, c v) ≤ G then μ p else 0 := by
      simp only [g, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl (fun ω _ => sum_congr rfl (fun p _ => ?_))
      split_ifs
      · ring
      · ring
    rw [e1, e2]
    exact sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (H G (A ω) (hYA ω) (hAS ω)) (hπ ω))
  have hex : ∃ p, μ p ≠ 0 ∧ L ≤ g p := by
    by_contra hne
    have hlt : ∀ p, μ p ≠ 0 → g p < L := fun p hp => not_le.mp (fun h => hne ⟨p, hp, h⟩)
    have hp0 : ∃ p, μ p ≠ 0 := by
      by_contra h
      have hz : ∀ p, μ p = 0 := fun p => not_not.mp (fun hp => h ⟨p, hp⟩)
      simp [hz] at hs
    obtain ⟨p0, hp0⟩ := hp0
    have hle : ∀ p ∈ (univ : Finset (Finset V × Finset V)), μ p * g p ≤ μ p * L := by
      intro p _
      by_cases hp : μ p = 0
      · simp [hp]
      · exact mul_le_mul_of_nonneg_left (hlt p hp).le (h0 p)
    have hst : ∑ p, μ p * g p < ∑ p, μ p * L :=
      sum_lt_sum hle ⟨p0, mem_univ _,
        mul_lt_mul_of_pos_left (hlt p0 hp0) (lt_of_le_of_ne (h0 p0) (Ne.symm hp0))⟩
    rw [← sum_mul, hs, one_mul] at hst
    linarith
  obtain ⟨p, hp, hLg⟩ := hex
  have hw : (∑ v ∈ N E p.2 ∩ S, c v) ≤ G := by
    by_contra hw
    have : g p = 0 := sum_eq_zero (fun ω _ => ite_eq_right (fun h => hw h.2))
    linarith
  refine ⟨p, hg p hp, hw, hLg.trans (le_of_eq ?_)⟩
  refine sum_congr rfl (fun ω _ => ?_)
  simp only [hw, and_true]

open Classical in
/-- The second bound of Theorem 5, with means. If no cut with symbols of length at most K above it
is missed with mass above 2^-s, then E m + s E z / K >= (s - 1) / 2, where m counts the call
outputs and z is the length of the symbols that the evaluated set reads. -/
theorem floor_mean {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω)
    (hsum : ∑ ω, π ω = 1) (S Y : Finset V) (hY : Disjoint Y S)
    (len : V → ℝ) (hlen : ∀ v, 0 ≤ len v) (K s : ℝ) (hK0 : 0 < K) (hs0 : 0 ≤ s)
    (A : Ω → Finset V) (hYA : ∀ ω, Y ⊆ A ω) (hAS : ∀ ω, Disjoint (A ω) S)
    (hsound : ∀ p : Finset V × Finset V, Good E S Y p → (∑ v ∈ N E p.2 ∩ S, len v) ≤ K →
      (∑ ω, if Disjoint p.1 (A ω) then π ω else 0) ≤ (2 : ℝ) ^ (-s)) :
    (s - 1) / 2 ≤ (∑ ω, π ω * ((N E (A ω) \ S).card : ℝ))
      + s * (∑ ω, π ω * ∑ v ∈ N E (A ω) ∩ S, len v) / K := by
  set c : V → ℝ := fun v => if v ∈ S then s / K * len v else 1 with hcdef
  have hθ : 0 ≤ s / K := div_nonneg hs0 hK0.le
  have hc : ∀ v, 0 ≤ c v := fun v => by
    simp only [hcdef]; split_ifs
    · exact mul_nonneg hθ (hlen v)
    · exact zero_le_one
  have h1 : ∀ v, v ∉ S → 1 ≤ c v := fun v hv => by simp [hcdef, hv]
  have hS : ∀ W : Finset V, ∑ v ∈ W ∩ S, c v = s / K * ∑ v ∈ W ∩ S, len v := fun W => by
    rw [mul_sum]
    exact sum_congr rfl fun v hv => by simp [hcdef, (mem_inter.mp hv).2]
  have hW : ∀ W : Finset V,
      ∑ v ∈ W, c v = ((W \ S).card : ℝ) + s / K * ∑ v ∈ W ∩ S, len v := fun W => by
    rw [← hS]
    conv_lhs => rw [← sdiff_union_inter W S, sum_union (disjoint_sdiff_inter W S)]
    congr 1
    rw [card_eq_sum_ones, Nat.cast_sum]
    exact sum_congr rfl fun v hv => by simp [hcdef, (mem_sdiff.mp hv).2]
  set a : Ω → ℝ := fun ω => -(2 * ∑ v ∈ N E (A ω), c v) with ha
  have jensen : (2 : ℝ) ^ (∑ ω, π ω * a ω) ≤ ∑ ω, π ω * (2 : ℝ) ^ a ω := by
    have g := Real.geom_mean_le_arith_mean_weighted univ π (fun ω => (2 : ℝ) ^ a ω)
      (fun ω _ => hπ ω) hsum (fun ω _ => (two_pos' _).le)
    refine le_trans (le_of_eq ?_) g
    rw [Real.rpow_sum_of_pos (by norm_num)]
    refine prod_congr rfl fun ω _ => ?_
    rw [← Real.rpow_mul (by norm_num), mul_comm]
  have top : ∑ ω, π ω * (2 : ℝ) ^ a ω ≤ (2 : ℝ) ^ (1 - s) := by
    have e : (2 : ℝ) ^ (1 - s) = 2 * (2 : ℝ) ^ (-s) := by
      rw [sub_eq_add_neg, two_add, Real.rpow_one]
    have pos := two_pos' (-s)
    by_cases hpos : (2 : ℝ) ^ (-s) < ∑ ω, π ω * (2 : ℝ) ^ a ω
    · rcases hs0.eq_or_lt with h0 | h0
      · have : ∑ ω, π ω * (2 : ℝ) ^ a ω ≤ ∑ ω, π ω * 1 :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
              have := sum_nonneg (s := N E (A ω)) fun v _ => hc v
              simp only [ha]; linarith)) (hπ ω)
        simp only [mul_one, hsum] at this
        rw [e, ← h0]; simp; linarith
      · obtain ⟨p, hg, hw, hm⟩ := weighted_pigeon E π hπ hsum hc h1 Y hY s A hYA hAS hpos
        rw [hS] at hw
        have hk : (∑ v ∈ N E p.2 ∩ S, len v) ≤ K := by
          have h2 : s / K * (∑ v ∈ N E p.2 ∩ S, len v) ≤ s / K * K := by
            rw [div_mul_cancel₀ _ hK0.ne']; exact hw
          exact le_of_mul_le_mul_left h2 (div_pos h0 hK0)
        have := hsound p hg hk
        simp only [ha]
        linarith
    · rw [e]; linarith
  have hle : ∑ ω, π ω * a ω ≤ 1 - s :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp (jensen.trans top)
  have e2 : ∑ ω, π ω * a ω = -2 * ((∑ ω, π ω * ((N E (A ω) \ S).card : ℝ))
      + s * (∑ ω, π ω * ∑ v ∈ N E (A ω) ∩ S, len v) / K) := by
    rw [mul_div_right_comm, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    simp only [ha, hW]; ring
  linarith

/-- Rebuilding below a pair in an acyclic graph, with symbols rechosen in order of rank: the computed
calls, the invented calls and the fixed symbols keep their values, every other symbol follows the new rule
on the new values, and only invented calls are false. -/
theorem rebuild_adaptive {α : Type*} {S Y : Finset V} {p : Finset V × Finset V}
    (h : Good E S Y p) (r : V → ℕ) (hr : ∀ u v, E u v → r v < r u)
    (g : V → (V → α) → α) (hg : ∀ u a b, (∀ v, E u v → a v = b v) → g u a = g u b)
    (l : V → α) (hl : ∀ u, u ∉ S → l u = g u l)
    (σ : V → (V → α) → α) (hσ : ∀ s a b, (∀ v, r v < r s → a v = b v) → σ s a = σ s b) :
    ∃ l' : V → α, (∀ v, v ∈ p.2 ∨ v ∈ p.1 ∨ v ∈ N E p.2 → l' v = l v) ∧
      (∀ y ∈ Y, l' y = l y) ∧
      (∀ s ∈ S, s ∉ N E p.2 → l' s = σ s l') ∧
      ∀ u, u ∉ S → u ∉ p.1 → l' u = g u l' := by
  obtain ⟨hYW, hWS, _, hXS, hN⟩ := h
  let T : (V → α) → (V → α) := fun a v =>
    if v ∈ p.2 ∨ v ∈ p.1 ∨ v ∈ N E p.2 then l v else if v ∈ S then σ v a else g v a
  have stab : ∀ n v, r v < n → ∀ a b, T^[n] a v = T^[n] b v := by
    intro n
    induction n with
    | zero => intro v hv; omega
    | succ n ih =>
      intro v hv a b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have e1 : g v (T^[n] a) = g v (T^[n] b) :=
        hg v _ _ (fun x hx => ih x (by have := hr v x hx; omega) a b)
      have e2 : σ v (T^[n] a) = σ v (T^[n] b) :=
        hσ v _ _ (fun x hx => ih x (by omega) a b)
      simp only [T] at e1 e2 ⊢
      rw [e1, e2]
  let n := univ.sup r + 1
  have hn : ∀ v, r v < n := fun v => Nat.lt_succ_of_le (le_sup (f := r) (mem_univ v))
  have fix : ∀ v, T^[n] l v = T (T^[n] l) v := by
    intro v
    rw [← Function.iterate_succ_apply' T n l, Function.iterate_succ_apply]
    exact stab n v (hn v) l (T l)
  have keep : ∀ v, v ∈ p.2 ∨ v ∈ p.1 ∨ v ∈ N E p.2 → T^[n] l v = l v := by
    intro v hv
    rw [fix v]
    exact ite_eq_left hv
  refine ⟨T^[n] l, keep, fun y hy => keep y (Or.inl (hYW hy)), ?_, ?_⟩
  · intro s hs hsN
    have hv : ¬ (s ∈ p.2 ∨ s ∈ p.1 ∨ s ∈ N E p.2) := by
      rintro (h | h | h)
      · exact disjoint_left.mp hWS h hs
      · exact disjoint_left.mp hXS h hs
      · exact hsN h
    rw [fix s]
    exact (ite_eq_right hv).trans (ite_eq_left hs)
  · intro u huS huX
    by_cases huW : u ∈ p.2
    · rw [keep u (Or.inl huW), hl u huS]
      refine hg u _ _ (fun v hv => (keep v ?_).symm)
      by_cases hvW : v ∈ p.2
      · exact Or.inl hvW
      · exact Or.inr (Or.inr ((mem_N E).mpr ⟨hvW, u, huW, hv⟩))
    · have hv : ¬ (u ∈ p.2 ∨ u ∈ p.1 ∨ u ∈ N E p.2) := by
        rintro (h | h | h)
        · exact huW h
        · exact huX h
        · rcases mem_union.mp (hN h) with h' | h'
          · exact huX h'
          · exact huS h'
      rw [fix u]
      exact (ite_eq_right hv).trans (ite_eq_right huS)

/-! An instance: a root over n leaf calls, each on one symbol; the verifier opens t leaves. -/
section flat
variable (n t : ℕ)

/-- none is the root, some (inl i) a leaf call, some (inr i) its symbol. -/
def flatE : Option (Fin n ⊕ Fin n) → Option (Fin n ⊕ Fin n) → Prop
  | none, some (.inl _) => True
  | some (.inl i), some (.inr j) => i = j
  | _, _ => False

open Classical in
/-- A cut with at most K symbols above it is missed for at most K ^ t of the n ^ t challenges. -/
theorem flat_sound (K : ℕ) (p : Finset (Option (Fin n ⊕ Fin n)) × Finset (Option (Fin n ⊕ Fin n)))
    (g : Good (flatE n) (univ.image fun i => some (.inr i)) {none} p)
    (h : (N (flatE n) p.2 ∩ univ.image fun i => some (.inr i)).card ≤ K) :
    (univ.filter fun ω : Fin t → Fin n =>
      Disjoint p.1 (insert none (univ.image fun j => some (.inl (ω j))))).card ≤ K ^ t := by
  obtain ⟨g1, g2, -, -, g5⟩ := g
  let T : Finset (Fin n) := univ.filter fun i => some (.inl i) ∈ p.2
  have hT : T.card ≤ K := le_trans (card_le_card_of_injOn (fun i => some (.inr i)) (fun i hi => by
    have m : some (.inr i) ∈ (univ.image fun i => some (.inr i) : Finset (Option (Fin n ⊕ Fin n))) := by simp
    exact mem_coe.2 (mem_inter.2 ⟨(mem_N _).2 ⟨fun q => disjoint_left.1 g2 q m, _,
      (mem_filter.1 hi).2, rfl⟩, m⟩)) fun _ _ _ _ e => by simpa using e) h
  refine le_trans (card_le_card (t := Fintype.piFinset fun _ => T) fun ω hω => ?_)
    (by simpa using Nat.pow_le_pow_left hT t)
  refine Fintype.mem_piFinset.2 fun j => mem_filter.2 ⟨mem_univ _, by_contra fun q => ?_⟩
  rcases mem_union.1 (g5 ((mem_N _).2 ⟨q, none, g1 (mem_singleton_self _), trivial⟩)) with a | a
  · exact disjoint_left.1 (mem_filter.1 hω).2 a (by simp)
  · simp at a

open Classical in
/-- The hypothesis of floor_mean holds at s = 108 and K = 2 ^ 15, for 30 openings among 2 ^ 19 leaves. -/
theorem flat_std (p : Finset (Option (Fin (2 ^ 19) ⊕ Fin (2 ^ 19))) × Finset _)
    (g : Good (flatE _) (univ.image fun i => some (.inr i)) {none} p)
    (h : ∑ _v ∈ N (flatE _) p.2 ∩ univ.image fun i => some (.inr i), (1 : ℝ) ≤ 2 ^ 15) :
    (∑ ω : Fin 30 → Fin (2 ^ 19),
      if Disjoint p.1 (insert none (univ.image fun j => some (.inl (ω j))))
      then (1 / 2 ^ 570 : ℝ) else 0) ≤ (2 : ℝ) ^ (-108 : ℝ) := by
  have := flat_sound _ 30 (2 ^ 15) p g (by rw [sum_const, nsmul_one] at h; exact_mod_cast h)
  rw [← sum_filter, sum_const, nsmul_eq_mul, Real.rpow_neg (by norm_num),
    show (108 : ℝ) = (108 : ℕ) by norm_num, Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) (by positivity)).trans ?_
  rw [← pow_mul]; push_cast
  rw [mul_one_div, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

open Classical in
/-- So floor_mean applies to this graph. -/
theorem flat_floor : let S : Finset (Option (Fin (2 ^ 19) ⊕ Fin (2 ^ 19))) := univ.image fun i => some (.inr i)
    let A := fun ω : Fin 30 → Fin (2 ^ 19) => insert none (univ.image fun j => some (Sum.inl (ω j)))
    ((108 : ℝ) - 1) / 2 ≤ (∑ ω, 1 / 2 ^ 570 * ((N (flatE _) (A ω) \ S).card : ℝ))
      + 108 * (∑ ω, 1 / 2 ^ 570 * ∑ _v ∈ N (flatE _) (A ω) ∩ S, (1 : ℝ)) / 2 ^ 15 :=
  floor_mean (flatE _) (fun _ => 1 / 2 ^ 570) (fun _ => by positivity)
    (by rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; exact mul_one_div_cancel (by positivity))
    _ {none} (by simp) (fun _ => 1) (fun _ => zero_le_one) _ _ (by positivity) (by norm_num) _
    (fun _ => by simp) (fun _ => by simp [disjoint_left]) flat_std
end flat

end WeightedCut

#print axioms WeightedCut.sampler
#print axioms WeightedCut.weighted_cut
#print axioms WeightedCut.weighted_mass
#print axioms WeightedCut.weighted_pigeon
#print axioms WeightedCut.floor_mean
#print axioms WeightedCut.rebuild_adaptive
#print axioms WeightedCut.flat_floor
