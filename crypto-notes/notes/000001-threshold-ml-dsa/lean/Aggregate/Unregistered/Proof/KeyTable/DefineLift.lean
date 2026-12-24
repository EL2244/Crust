import Aggregate.Outer.Proof.Quantum.Whole
import Aggregate.Unregistered.Statement.KeyTable.Define
open Compressed

open Classical Finset Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Oracle.Flow
open scoped ComplexConjugate

namespace Aggregate.Circuit.Unregistered.KDefine

variable {C V : Type}

structure MeetsK [Fintype V] (S : System C V) (N : Nums) (W : ℕ) : Prop where
  keys : ∀ j k, chance {u | S.key j u = k} ≤ N.r2
  inside : ∀ D ch, S.bad D ch →
    S.last ch ∈ S.rd D ch ∧ S.kind (S.last ch) = .round ∧ ∀ c ∈ S.rd D ch, D c ≠ none
  lemmaL : ∀ (D : DB C V) ch j, ¬ S.ST D → j ∉ S.rd D ch →
    (S.bad (D.drop j) ch ↔ S.bad D ch) ∧ S.rd (D.drop j) ch = S.rd D ch
  last : ∀ (D : DB C V) j, D j = none → S.lastChance D j ≤ N.κ
  inner : ∀ (D : DB C V) j s, D j = none → D.AtMost s → S.kind j = .round →
    chance {u | ∃ ch, S.Edge D j u ch ∧ S.last ch ≠ j} ≤ s * N.cc
  tree : ∀ (D : DB C V) j s, D j = none → D.AtMost s → S.kind j = .tree →
    chance {u | ∃ ch, S.Edge D j u ch} ≤ N.β * s * N.r2
  msgList : ∀ (D : DB C V) j s, D j = none → D.AtMost s → S.kind j = .msgList →
    chance {u | ∃ ch, S.Edge D j u ch} ≤ s * N.r2
  parents : ∀ D ch, ¬ S.ST D → S.bad D ch → S.count D ch .round ≤ N.R ∧
    ((S.count D ch .tree ≤ N.n0 ∧ S.count D ch .msgList ≤ (W + 1 : ℕ)) ∨
      (S.count D ch .tree = 0 ∧ S.count D ch .msgList ≤ (4 * W + 4 : ℕ)))
  removal : ∀ (E : DB C V) ch j, ¬ S.ST E → S.bad E ch → E j = none →
    chance {u | ¬ S.ST (E.put j u) ∧ j ∈ S.rd (E.put j u) ch} ≤
      if S.kind j = .tree then N.n0 * N.r2 else 0

noncomputable def paramsK (N : Nums) (W q n : ℕ) (a e : ℝ) : Params :=
  { liftParams N q n a e with
    lamB := (N.β * N.n0 + W + 1) * N.r2
    μ := fun i => 2 * (N.n0 + N.R + W + 1) * N.β * (q + i) * N.r2 / e }

variable [Fintype V]

theorem encard_rd {S : System C V} {N : Nums} {W : ℕ} (hM : MeetsK S N W) (hN : Ok N W) {D : DB C V}
    {ch : S.Ch} (hst : ¬ S.ST D) (hb : S.bad D ch) : (S.rd D ch).encard ≤ (N.n0 + N.R + W + 1 : ℕ) := by
  have hsub : S.rd D ch ⊆ ({c | c ∈ S.rd D ch ∧ S.kind c = .round} ∪
      {c | c ∈ S.rd D ch ∧ S.kind c = .tree}) ∪ {c | c ∈ S.rd D ch ∧ S.kind c = .msgList} := by
    intro c hc
    cases hk : S.kind c
    · exact Or.inl (Or.inl ⟨hc, hk⟩)
    · exact Or.inl (Or.inr ⟨hc, hk⟩)
    · exact Or.inr ⟨hc, hk⟩
  have hsum : (S.rd D ch).encard ≤
      S.count D ch .round + S.count D ch .tree + S.count D ch .msgList :=
    (Set.encard_mono hsub).trans ((Set.encard_union_le _ _).trans
      (add_le_add (Set.encard_union_le _ _) le_rfl))
  obtain ⟨hR, ⟨ht, hl⟩ | ⟨ht, hl⟩⟩ := hM.parents D ch hst hb
  · refine hsum.trans ((add_le_add (add_le_add hR ht) hl).trans (le_of_eq ?_))
    push_cast
    ring
  · refine hsum.trans ((add_le_add (add_le_add hR ht.le) hl).trans ?_)
    have h : N.R + 0 + (4 * W + 4) ≤ N.n0 + N.R + W + 1 := by have := hN.2; omega
    exact_mod_cast h

theorem row_inner {S : System C V} {N : Nums} {W : ℕ} (hM : MeetsK S N W) (hOk : Ok N W) (x : ℚ) (s : ℕ)
    (D' : DB C V) (ch : S.Ch) (F : Finset C) (hx : 1 < x) (hst : ¬ S.ST D') (hb : S.bad D' ch)
    (hF : ∀ j ∈ F, j ∈ S.rd D' ch) (hl : S.last ch ∉ F) :
    ∑ j ∈ F, weight S N x s ch j ≤ x * N.R * s * N.cc + (N.β * N.n0 + W + 1) * s * N.r2 := by
  have hr := hOk.1.r2_nonneg
  obtain ⟨⟨hκ, hc, -, h4, -⟩, hW⟩ := hOk
  have h1 : 0 ≤ x * s * N.cc := by
    have : 0 ≤ x := by linarith
    positivity
  have h2 : 0 ≤ N.β * s * N.r2 := by positivity
  have h3 : 0 ≤ s * N.r2 := by positivity
  have hterm : ∀ j ∈ F, weight S N x s ch j ≤
      ((if S.kind j = .round then x * s * N.cc else 0) +
        ((if S.kind j = .tree then N.β * s * N.r2 else 0) +
          (if S.kind j = .msgList then s * N.r2 else 0))) := by
    intro j hj
    have hne : j ≠ S.last ch := fun e => hl (e ▸ hj)
    unfold weight
    rw [if_neg hne]
    cases hk : S.kind j <;> simp
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [Finset.sum_add_distrib]
  have hsum : ∀ (k : Kind) (c : ℚ), ∑ j ∈ F, (if S.kind j = k then c else 0) =
      ((F.filter fun j => S.kind j = k).card : ℚ) * c := fun k c => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hsum, hsum]
  obtain ⟨hR, hrest⟩ := hM.parents D' ch hst hb
  have hround := mul_le_mul_of_nonneg_right (card_kind_le S .round hF hR) h1
  have hfold : ((4 * W + 4 : ℕ) : ℚ) ≤ N.β * N.n0 + W + 1 := by
    have : 4 * W + 4 ≤ N.β * N.n0 + W + 1 := by nlinarith
    exact_mod_cast this
  rcases hrest with ⟨ht, hl'⟩ | ⟨ht, hl'⟩
  · have a := mul_le_mul_of_nonneg_right (card_kind_le S .tree hF ht) h2
    have b := mul_le_mul_of_nonneg_right (card_kind_le S .msgList hF hl') h3
    push_cast at a b
    nlinarith
  · have a := mul_le_mul_of_nonneg_right
      (card_kind_le S .tree (m := 0) hF (by rw [ht]; simp)) h2
    have b := mul_le_mul_of_nonneg_right (card_kind_le S .msgList hF hl') h3
    have c := mul_le_mul_of_nonneg_right hfold h3
    push_cast at a b c
    nlinarith

theorem row_le {S : System C V} {N : Nums} {W : ℕ} (hM : MeetsK S N W) (hOk : Ok N W) (x : ℚ) (s : ℕ)
    (D' : DB C V) (ch : S.Ch) (F : Finset C) (hx : 1 < x) (hst : ¬ S.ST D') (hb : S.bad D' ch)
    (hF : ∀ j ∈ F, j ∈ S.rd D' ch) :
    ∑ j ∈ F, weight S N x s ch j ≤
      N.κ * x / (x - 1) + x * N.R * s * N.cc + (N.β * N.n0 + W + 1) * s * N.r2 := by
  have hA : 0 ≤ N.κ * x / (x - 1) := div_nonneg (mul_nonneg hOk.1.1 (by linarith)) (by linarith)
  have h := row_inner hM hOk x s D' ch (F.erase (S.last ch)) hx hst hb
    (fun j hj => hF j (Finset.mem_of_mem_erase hj)) (Finset.notMem_erase _ _)
  by_cases hl : S.last ch ∈ F
  · rw [← Finset.add_sum_erase F _ hl]
    have : weight S N x s ch (S.last ch) = N.κ * x / (x - 1) := by
      unfold weight; rw [if_pos rfl]
    linarith
  · rw [Finset.erase_eq_of_notMem hl] at h
    linarith

theorem rows_column {S : System C V} {N : Nums} {W : ℕ} (hM : MeetsK S N W) (x : ℚ) (s : ℕ)
    (pick : DB C V → S.Ch) (D : DB C V) (j : C) (hx : 1 < x) (hj : D j = none)
    (hs : D.AtMost s) :
    (∀ u, S.Edge D j u (pick (D.put j u)) → 0 < weight S N x s (pick (D.put j u)) j) ∧
    ∑ u : V, (if S.Edge D j u (pick (D.put j u)) then
      1 / (Fintype.card V * weight S N x s (pick (D.put j u)) j) else 0) ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hlast := hM.last D j hj
  unfold System.lastChance at hlast
  have hwA : 0 < N.κ → 0 < N.κ * x / (x - 1) := fun h => by positivity
  have hnot : ∀ u ch, S.Edge D j u ch → S.kind j ≠ .round → j ≠ S.last ch := fun u ch he hk h =>
    hk (h ▸ (hM.inside _ ch he.2.1).2.1)
  have hash : ∀ w : ℚ, S.kind j ≠ .round →
      (∀ ch, j ≠ S.last ch → weight S N x s ch j = w) →
      chance {u | ∃ ch, S.Edge D j u ch} ≤ w →
      (∀ u, S.Edge D j u (pick (D.put j u)) → 0 < weight S N x s (pick (D.put j u)) j) ∧
      ∑ u : V, (if S.Edge D j u (pick (D.put j u)) then
        1 / (Fintype.card V * weight S N x s (pick (D.put j u)) j) else 0) ≤ 1 := by
    intro w hk hw hm
    have hw0 : 0 ≤ w := (chance_nonneg _).trans hm
    refine ⟨fun u he => ?_, le_trans (Finset.sum_le_sum fun u _ => ?_)
      (sum_class_le {u | ∃ ch, S.Edge D j u ch} (w := w) hm zero_le_one id (by rw [one_mul]))⟩
    · rw [hw _ (hnot u _ he hk)]
      exact (chance_pos_of_mem (A := {u | ∃ ch, S.Edge D j u ch}) ⟨_, he⟩).trans_le hm
    · by_cases he : S.Edge D j u (pick (D.put j u))
      · rw [if_pos he, if_pos (show u ∈ {u | ∃ ch, S.Edge D j u ch} from ⟨_, he⟩),
          hw _ (hnot u _ he hk)]
      · rw [if_neg he]
        split_ifs
        · positivity
        · exact le_rfl
  cases hk : S.kind j with
  | tree =>
    exact hash _ (by rw [hk]; simp) (fun ch h => by unfold weight; rw [if_neg h, hk])
      (hM.tree D j s hj hs hk)
  | msgList =>
    exact hash _ (by rw [hk]; simp) (fun ch h => by unfold weight; rw [if_neg h, hk])
      (hM.msgList D j s hj hs hk)
  | round =>
    have hin := hM.inner D j s hj hs hk
    have hκ : 0 ≤ N.κ := (chance_nonneg _).trans hlast
    have hsc : 0 ≤ s * N.cc := (chance_nonneg _).trans hin
    have hwB : 0 < s * N.cc → 0 < x * s * N.cc := fun h => by rw [mul_assoc]; positivity
    have hA := sum_class_le {u | ∃ ch, S.Edge D j u ch ∧ S.last ch = j}
      (w := N.κ * x / (x - 1)) (t := (x - 1) / x) hlast (by positivity) hwA
      (le_of_eq (by field_simp))
    have hB := sum_class_le {u | ∃ ch, S.Edge D j u ch ∧ S.last ch ≠ j}
      (w := x * s * N.cc) (t := 1 / x) hin (by positivity) hwB (le_of_eq (by field_simp))
    have hA0 : 0 ≤ 1 / ((Fintype.card V : ℚ) * (N.κ * x / (x - 1))) := by positivity
    have hB0 : 0 ≤ 1 / ((Fintype.card V : ℚ) * (x * s * N.cc)) := by
      rw [mul_assoc x]; positivity
    refine ⟨fun u he => ?_, ?_⟩
    · unfold weight
      by_cases hl : j = S.last (pick (D.put j u))
      · rw [if_pos hl]
        exact hwA ((chance_pos_of_mem (A := {u | ∃ ch, S.Edge D j u ch ∧ S.last ch = j})
          ⟨_, he, hl.symm⟩).trans_le hlast)
      · rw [if_neg hl, hk]
        exact hwB ((chance_pos_of_mem (A := {u | ∃ ch, S.Edge D j u ch ∧ S.last ch ≠ j})
          ⟨_, he, fun h => hl h.symm⟩).trans_le hin)
    · have hone : (x - 1) / x + 1 / x = 1 := by field_simp; ring
      refine le_trans ?_ ((add_le_add hA hB).trans hone.le)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases he : S.Edge D j u (pick (D.put j u))
      · rw [if_pos he]
        unfold weight
        by_cases hl : j = S.last (pick (D.put j u))
        · rw [if_pos hl, if_pos (show u ∈ {u | ∃ ch, S.Edge D j u ch ∧ S.last ch = j} from
            ⟨_, he, hl.symm⟩)]
          split_ifs <;> linarith
        · rw [if_neg hl, hk, if_pos (show u ∈ {u | ∃ ch, S.Edge D j u ch ∧ S.last ch ≠ j} from
            ⟨_, he, fun h => hl h.symm⟩)]
          split_ifs <;> linarith
      · rw [if_neg he]
        split_ifs <;> linarith

variable [Fintype C]

theorem bil_of_rows [Nonempty V] {S : System C V} {N : Nums} {W : ℕ} (hM : MeetsK S N W) (s : ℕ)
    (pick : DB C V → S.Ch) (x : ℚ) (hx : 1 < x) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (Ed : DB C V → C → V → Prop)
    (hEd : ∀ E j u, Ed E j u → E j = none ∧ (E.put j u).AtMost s ∧ S.Edge E j u (pick (E.put j u)))
    (hrow : ∀ (D : DB C V) (F : Finset C), ¬ S.ST D → S.bad D (pick D) →
      (∀ j ∈ F, j ∈ S.rd D (pick D)) → (∀ j ∈ F, ∃ u, D j = some u ∧ Ed (D.drop j) j u) →
      ((∑ j ∈ F, weight S N x s (pick D) j : ℚ) : ℝ) ≤ ρ) :
    Bil Ed √ρ := by
  have key := Bil.schur Ed (fun D j => (weight S N x s (pick D) j : ℝ)) 1 ρ
    zero_le_one hρ ?_ ?_ ?_
  · simpa using key
  · intro E j u h
    obtain ⟨hj, hs, he⟩ := hEd E j u h
    refine ⟨hj, ?_⟩
    have := (rows_column hM x s pick E j hx hj (atMost_of_put hs)).1 u he
    exact_mod_cast this
  · intro E j
    by_cases hj : E j = none
    · by_cases hs : E.AtMost s
      · have hcol := (rows_column hM x s pick E j hx hj hs)
        have hq := hcol.2
        have hq' : ((∑ u : V, (if S.Edge E j u (pick (E.put j u)) then
            1 / (Fintype.card V * weight S N x s (pick (E.put j u)) j) else 0) : ℚ) : ℝ)
            ≤ 1 := by exact_mod_cast hq
        refine le_trans ?_ hq'
        rw [Rat.cast_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases he : S.Edge E j u (pick (E.put j u))
        · rw [if_pos he]
          have hp : (0 : ℝ) < (weight S N x s (pick (E.put j u)) j : ℚ) := by
            exact_mod_cast hcol.1 u he
          have hM0 : (0 : ℝ) < Fintype.card V := card_pos'
          push_cast
          split_ifs
          · exact le_rfl
          · positivity
        · rw [if_neg he, if_neg (show ¬ Ed E j u from fun h => he (hEd E j u h).2.2)]
          simp
      · have : ∀ u, ¬ Ed E j u := fun u h => hs (atMost_of_put (hEd E j u h).2.1)
        simp [this]
    · have : ∀ u, ¬ Ed E j u := fun u h => hj (hEd E j u h).1
      simp [this]
  · intro D
    have hall : ∀ F : Finset C, (∀ j ∈ F, ∃ u, D j = some u ∧ Ed (D.drop j) j u) →
        ∑ j ∈ F, ((weight S N x s (pick D) j : ℚ) : ℝ) ≤ ρ := by
      intro F hF
      have hedge : ∀ j ∈ F, ¬ S.ST D ∧ S.bad D (pick D) ∧ j ∈ S.rd D (pick D) := by
        intro j hj
        obtain ⟨u, hu, h⟩ := hF j hj
        have he := (hEd _ _ _ h).2.2
        unfold System.Edge at he
        rwa [drop_put_self hu] at he
      rcases F.eq_empty_or_nonempty with rfl | ⟨j0, hj0⟩
      · simpa using hρ
      · have := hrow D F (hedge j0 hj0).1 (hedge j0 hj0).2.1 (fun j hj => (hedge j hj).2.2) hF
        rwa [Rat.cast_sum] at this
    rw [← Finset.sum_filter]
    exact hall _ fun j hj => (Finset.mem_filter.mp hj).2

theorem lift_creLo [Nonempty V] {S : System C V} {N : Nums} {W : ℕ} (hM : MeetsK S N W) (hOk' : Ok N W)
    (q n : ℕ) (a e : ℝ) : ∀ s ≤ q + n, ∀ pick : DB C V → S.Ch, Bil (fun E j u => E j = none ∧
      (E.put j u).AtMost s ∧ S.Edge E j u (pick (E.put j u)))
      √((paramsK N W q n a e).gLo ^ 2 + (paramsK N W q n a e).lamB * s) := by
  have hOk := hOk'.1
  have hr2 : (0 : ℝ) ≤ N.r2 := by exact_mod_cast hOk.r2_nonneg
  have hc : (0 : ℝ) ≤ N.cc := by exact_mod_cast hOk.2.1
  have hκ : (0 : ℝ) ≤ N.κ := by exact_mod_cast hOk.1
  intro s hs pick
  refine Bil.of_forall fun ε hε => ?_
  set A : ℝ := N.R * s * N.cc with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨x, hx, hxb⟩ := best_x N.κ A ε hκ hA0 hε
  have hx0 : (0 : ℝ) < (x : ℝ) - 1 := by
    have : (1 : ℝ) < x := by exact_mod_cast hx
    linarith
  set ρ : ℝ := N.κ * x / (x - 1) + x * A + (N.β * N.n0 + W + 1) * s * N.r2 with hρ
  have hρ0 : 0 ≤ ρ := by
    have : (0 : ℝ) ≤ x := by linarith
    have : 0 ≤ (N.κ : ℝ) * x / (x - 1) := by positivity
    positivity
  have hb := bil_of_rows hM s pick x hx ρ hρ0 _ (fun E j u h => h) (by
    intro D F hst hbad hin _
    have := row_le hM hOk' x s D (pick D) F hx hst hbad hin
    have h' : ((∑ j ∈ F, weight S N x s (pick D) j : ℚ) : ℝ) ≤
        ((N.κ * x / (x - 1) + x * N.R * s * N.cc + (N.β * N.n0 + W + 1) * s * N.r2 : ℚ) : ℝ) := by
      exact_mod_cast this
    refine h'.trans (le_of_eq ?_)
    simp only [hρ, hA]; push_cast; ring)
  refine Bil.mono hb (fun E j u h => h) (Real.sqrt_le_sqrt ?_)
  simp only [paramsK, liftParams]
  have hAq : A ≤ N.R * ((q : ℝ) + n) * N.cc := by
    simp only [hA]
    have : (s : ℝ) ≤ q + n := by exact_mod_cast hs
    have : (0 : ℝ) ≤ N.R * N.cc := by positivity
    nlinarith
  have hsq : (√(N.κ : ℝ) + √A) ^ 2 ≤ (√(N.κ : ℝ) + √(N.R * ((q : ℝ) + n) * N.cc)) ^ 2 := by
    have := Real.sqrt_le_sqrt hAq
    have : 0 ≤ √(N.κ : ℝ) + √A := by positivity
    nlinarith
  nlinarith

theorem lift_creHi [Nonempty V] {S : System C V} {N : Nums} {W : ℕ} (hM : MeetsK S N W) (hOk' : Ok N W)
    (q n : ℕ) (a e : ℝ) : ∀ s ≤ q + n, ∀ pick : DB C V → S.Ch, Bil (fun E j u => E j = none ∧
      (E.put j u).AtMost s ∧ S.Edge E j u (pick (E.put j u)) ∧ S.last (pick (E.put j u)) ≠ j)
      √((paramsK N W q n a e).gHi ^ 2 + (paramsK N W q n a e).lamB * s) := by
  have hOk := hOk'.1
  have hr2 : (0 : ℝ) ≤ N.r2 := by exact_mod_cast hOk.r2_nonneg
  have hc : (0 : ℝ) ≤ N.cc := by exact_mod_cast hOk.2.1
  intro s hs pick
  refine Bil.of_forall fun ε hε => ?_
  set A : ℝ := N.R * s * N.cc with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show (1 : ℝ) < 1 + ε / (A + 1) by
    have : 0 < ε / (A + 1) := by positivity
    linarith)
  have hx : (1 : ℚ) < x := by exact_mod_cast hx1
  have hxA : (x : ℝ) * A ≤ A + ε := by
    have h1 : (x : ℝ) * A ≤ (1 + ε / (A + 1)) * A := mul_le_mul_of_nonneg_right hx2.le hA0
    have h2 : ε / (A + 1) * A ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  set ρ : ℝ := x * A + (N.β * N.n0 + W + 1) * s * N.r2 with hρ
  have hρ0 : 0 ≤ ρ := by
    have : (0 : ℝ) ≤ x := by linarith
    positivity
  have hb := bil_of_rows hM s pick x hx ρ hρ0
    (fun E j u => E j = none ∧ (E.put j u).AtMost s ∧ S.Edge E j u (pick (E.put j u)) ∧
      S.last (pick (E.put j u)) ≠ j) (fun E j u h => ⟨h.1, h.2.1, h.2.2.1⟩) (by
    intro D F hst hbad hin hF
    have hlast : S.last (pick D) ∉ F := by
      intro hm
      obtain ⟨u, hu, h⟩ := hF _ hm
      have := h.2.2.2
      rw [drop_put_self hu] at this
      exact this rfl
    have := row_inner hM hOk' x s D (pick D) F hx hst hbad hin hlast
    have h' : ((∑ j ∈ F, weight S N x s (pick D) j : ℚ) : ℝ) ≤
        ((x * N.R * s * N.cc + (N.β * N.n0 + W + 1) * s * N.r2 : ℚ) : ℝ) := by
      exact_mod_cast this
    refine h'.trans (le_of_eq ?_)
    simp only [hρ, hA]; push_cast; ring)
  refine Bil.mono hb (fun E j u h => h) (Real.sqrt_le_sqrt ?_)
  simp only [paramsK, liftParams, Real.sqrt_zero, zero_add]
  have hAq : A ≤ N.R * ((q : ℝ) + n) * N.cc := by
    simp only [hA]
    have : (s : ℝ) ≤ q + n := by exact_mod_cast hs
    have : (0 : ℝ) ≤ N.R * N.cc := by positivity
    nlinarith
  have hsq : (√(N.R * ((q : ℝ) + n) * N.cc)) ^ 2 = N.R * ((q : ℝ) + n) * N.cc :=
    Real.sq_sqrt (by positivity)
  nlinarith

omit [Fintype C] in
theorem lift_removal {S : System C V} {N : Nums} {W : ℕ} (hM : MeetsK S N W) (hOk : N.Ok) (q n : ℕ)
    (a e : ℝ) : ∀ (E : DB C V) ch j, ¬ S.ST E → S.bad E ch → E j = none →
      (chance {u | ¬ S.ST (E.put j u) ∧ j ∈ S.rd (E.put j u) ch} : ℝ) ≤
        (paramsK N W q n a e).r ^ 2 := by
  have hr2 : (0 : ℝ) ≤ N.r2 := by exact_mod_cast hOk.r2_nonneg
  intro E ch j hst hb hj
  have h := hM.removal E ch j hst hb hj
  simp only [paramsK, liftParams]
  have hr0 : r0 N ^ 2 = N.r2 * N.n0 := by
    unfold r0
    rw [mul_pow, Real.sq_sqrt hr2, Real.sq_sqrt (by positivity)]
  rw [hr0]
  refine le_trans (b := ((if S.kind j = .tree then (N.n0 : ℚ) * N.r2 else 0 : ℚ) : ℝ))
    (by exact_mod_cast h) ?_
  split_ifs
  · push_cast; linarith [le_of_eq (mul_comm (N.r2 : ℝ) N.n0)]
  · push_cast; positivity

theorem lift_weights {S : System C V} {N : Nums} {W : ℕ} (hM : MeetsK S N W) (hOk : Ok N W) (q n : ℕ)
    (a e : ℝ) (he : 0 < e) : ∀ i l D ch,
      Reach (fun (_ : DB C V) (_ : C) => e / 2 / ((N.n0 : ℝ) + N.R + W + 1)) i l → i ≤ n → ¬ S.ST D →
      S.bad D ch → inWt S l.2 D ch ≤ (paramsK N W q n a e).e0 := by
  intro i l D ch hl' _ hst hb
  have hK : 0 ≤ e / 2 / ((N.n0 : ℝ) + N.R + W + 1) := by positivity
  have hle := reach_le_const hK (fun _ _ => rfl) hl'
  have h0 := reach_wt hl' (fun _ _ => hK)
  have hcard : ((univ.filter fun c => c ∈ S.rd D ch).card : ℝ) ≤ (N.n0 : ℝ) + N.R + W + 1 := by
    have h1 := encard_rd hM hOk hst hb
    have h2 : ((univ.filter fun c => c ∈ S.rd D ch : Finset C) : Set C) = S.rd D ch := by
      ext c; simp
    rw [← h2, Set.encard_coe_eq_coe_finsetCard] at h1
    have : (univ.filter fun c => c ∈ S.rd D ch).card ≤ N.n0 + N.R + W + 1 := by exact_mod_cast h1
    exact_mod_cast this
  unfold inWt
  calc ∑ c, (if c ∈ S.rd D ch ∧ c ≠ S.last ch then l.2 c else 0)
      ≤ ∑ c, (if c ∈ S.rd D ch then e / 2 / ((N.n0 : ℝ) + N.R + W + 1) else 0) := by
        refine Finset.sum_le_sum fun c _ => ?_
        by_cases h1 : c ∈ S.rd D ch
        · by_cases h2 : c ≠ S.last ch
          · simp [h1, h2, hle c]
          · simp [h1, h2, hK]
        · simp [h1]
    _ = ((univ.filter fun c => c ∈ S.rd D ch).card : ℝ) * (e / 2 / ((N.n0 : ℝ) + N.R + W + 1)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N.n0 : ℝ) + N.R + W + 1) * (e / 2 / ((N.n0 : ℝ) + N.R + W + 1)) :=
        mul_le_mul_of_nonneg_right hcard hK
    _ = (paramsK N W q n a e).e0 := by
        simp only [paramsK, liftParams]; field_simp

omit [Fintype C] in
theorem lift_inner {S : System C V} {N : Nums} {W : ℕ} (hM : MeetsK S N W) (hOk : N.Ok) (q n : ℕ)
    (a e : ℝ) (he : 0 < e) : ∀ i l (E : DB C V) j,
      Reach (fun (_ : DB C V) (_ : C) => e / 2 / ((N.n0 : ℝ) + N.R + W + 1)) i l → i < n →
      l.1.Within E → E j = none → Loose l.1 E q →
      (chance {u | ∃ ch, S.Edge E j u ch ∧ S.last ch ≠ j} : ℝ) ≤
        (paramsK N W q n a e).μ i * (e / 2 / ((N.n0 : ℝ) + N.R + W + 1)) := by
  have hr2 : (0 : ℝ) ≤ N.r2 := by exact_mod_cast hOk.r2_nonneg
  have hc : (0 : ℝ) ≤ N.cc := by exact_mod_cast hOk.2.1
  have hcr : (N.cc : ℝ) ≤ N.r2 := by
    have : (4 : ℝ) * N.cc ≤ N.r2 := by exact_mod_cast hOk.2.2.1
    linarith
  have hβ : (4 : ℝ) ≤ N.β := by exact_mod_cast hOk.2.2.2.1
  intro i l E j hl' _ hW hj hL
  have hs : E.AtMost (q + i) := atMost_of_loose (reach_size hl') hL (by omega)
  have hval : (paramsK N W q n a e).μ i * (e / 2 / ((N.n0 : ℝ) + N.R + W + 1)) =
      N.β * ((q : ℝ) + i) * N.r2 := by
    simp only [paramsK, liftParams]; field_simp
  rw [hval]
  have hβr : (N.cc : ℝ) ≤ N.β * N.r2 := by nlinarith
  have hsq : (0 : ℝ) ≤ (q : ℝ) + i := by positivity
  have hsub : {u | ∃ ch, S.Edge E j u ch ∧ S.last ch ≠ j} ⊆ {u | ∃ ch, S.Edge E j u ch} :=
    fun u hu => hu.imp fun ch h => h.1
  cases hk : S.kind j with
  | round =>
    have := hM.inner E j (q + i) hj hs hk
    have h' : (chance {u | ∃ ch, S.Edge E j u ch ∧ S.last ch ≠ j} : ℝ) ≤
        (((q + i : ℕ) : ℚ) * N.cc : ℚ) := by exact_mod_cast this
    refine h'.trans ?_
    push_cast
    nlinarith
  | tree =>
    have := hM.tree E j (q + i) hj hs hk
    have h' : (chance {u | ∃ ch, S.Edge E j u ch} : ℝ) ≤
        ((N.β * ((q + i : ℕ) : ℚ) * N.r2 : ℚ) : ℝ) := by exact_mod_cast this
    refine (Flow.chance_mono hsub).trans (h'.trans (le_of_eq ?_))
    push_cast; ring
  | msgList =>
    have := hM.msgList E j (q + i) hj hs hk
    have h' : (chance {u | ∃ ch, S.Edge E j u ch} : ℝ) ≤
        ((((q + i : ℕ) : ℚ) * N.r2 : ℚ) : ℝ) := by exact_mod_cast this
    refine (Flow.chance_mono hsub).trans (h'.trans ?_)
    push_cast
    nlinarith [mul_nonneg hsq hr2]

theorem lift_counts [Nonempty V] {S : System C V} {N : Nums} {W : ℕ} (hM : MeetsK S N W)
    (hOk : Ok N W) (luck : DB C V → C → ℚ)
    (hl : ∀ (D D' : DB C V) j, D.Within D' → D' j = none → S.lastChance D' j ≤ luck D j)
    (q n : ℕ) (a e : ℝ) (ha : 0 < a) (he : 0 < e) :
    Counts S q n (fun _ _ => e / 2 / (N.n0 + N.R + W + 1)) (fun D j => luck D j) (paramsK N W q n a e) where
  signs := by
    have hr2 : (0 : ℝ) ≤ N.r2 := by exact_mod_cast hOk.1.r2_nonneg
    simp only [paramsK, liftParams]
    exact ⟨hr2, by unfold r0; positivity, by positivity, by positivity, by positivity, ha,
      by positivity, by positivity, by positivity, by linarith, by positivity,
      fun i => by positivity, fun i => by positivity, fun _ _ => by positivity⟩
  keys j k := by
    simp only [paramsK, liftParams]
    exact_mod_cast hM.keys j k
  inside D ch hb := ⟨(hM.inside D ch hb).1, (hM.inside D ch hb).2.2⟩
  lemmaL := hM.lemmaL
  creLo := lift_creLo hM hOk q n a e
  creHi := lift_creHi hM hOk q n a e
  removal := lift_removal hM hOk.1 q n a e
  weights := lift_weights hM hOk q n a e he
  inner := lift_inner hM hOk.1 q n a e he
  luck D D' j hW hj := by exact_mod_cast hl D D' j hW hj
  third _ := by
    simp only [paramsK, liftParams]
    apply le_of_eq
    field_simp
  fourth i _ := by
    simp only [paramsK, liftParams]
    apply le_of_eq
    field_simp

theorem core_le {N : Nums} {W : ℕ} (hOk : Ok N W) (q d n : ℕ) {a e : ℝ} (ha : 0 < a) (he : 0 < e) (xSq : ℝ) :
    coreBound (paramsK N W q n a e) q d n xSq ^ 2 ≤ yK N W q d n xSq a e ^ 2 := by
  have hN := hOk.1
  have hs := lift_sums (N := { N with R := N.R + W }) hN q n a e ha he
  have hs' : ∑ i ∈ range n, ((paramsK N W q n a e).w ^ 2 * ((paramsK N W q n a e).μ i + (paramsK N W q n a e).μ3 +
      (paramsK N W q n a e).μ4 i) + (paramsK N W q n a e).w * (paramsK N W q n a e).r ^ 2) ≤
      (1 + a + e) ^ 2 * zSqK N W q n / e := by
    convert hs using 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [paramsK, liftParams, Params.w, r0]
      push_cast
      ring
    · simp only [zSqK, zSq]
      push_cast
      ring
  have e1 : (paramsK N W q n a e).lam = lamK N W := by
    simp only [Params.lam, paramsK, liftParams, lamK]; ring
  have hlam : 0 ≤ lamK N W := by
    have : (0 : ℝ) ≤ N.r2 := by exact_mod_cast hN.r2_nonneg
    unfold lamK; positivity
  have hr : 0 ≤ r0 N := by unfold r0; positivity
  have := Real.pi_pos
  unfold coreBound yK
  rw [e1]
  refine pow_le_pow_left₀ ?_ ?_ 2
  · simp only [paramsK, liftParams, Params.w, ampG]
    positivity
  · refine add_le_add (le_of_eq rfl) (Real.sqrt_le_sqrt (add_le_add (le_of_eq ?_) hs'))
    simp only [paramsK, liftParams, Params.w]
    ring

omit [Fintype C] in
theorem MeetsK.flat {S : System C V} {N : Nums} {W : ℕ} (hM : MeetsK S N W) (hOk : Ok N W) :
    Meets { S with kind := fun c => if S.kind c = .round then .round else .tree } { N with n0 := N.n0 + W + 1 } := by
  have hr := hOk.1.r2_nonneg
  have hβ : (4 : ℚ) ≤ N.β := by exact_mod_cast hOk.1.2.2.2.1
  refine ⟨hM.keys, fun D ch hb => ?_, hM.lemmaL, hM.last, fun D j s hj hs hk => ?_, fun D j s hj hs hk => ?_,
    fun D j s _ _ hk => ?_, fun D ch hst hb => ?_, fun E ch j hst hb hj => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hM.inside D ch hb
    exact ⟨h1, if_pos h2, h3⟩
  · refine hM.inner D j s hj hs ?_
    by_contra h
    simp [h] at hk
  · have hsr : 0 ≤ s * N.r2 := by positivity
    cases h : S.kind j with
    | round => simp [h] at hk
    | tree => exact hM.tree D j s hj hs h
    | msgList => exact (hM.msgList D j s hj hs h).trans (by show _ ≤ N.β * s * N.r2; nlinarith)
  · simp only at hk
    split_ifs at hk
  · obtain ⟨hR, hrest⟩ := hM.parents D ch hst hb
    have hsub : {c | c ∈ S.rd D ch ∧ (if S.kind c = .round then Kind.round else .tree) = .tree} ⊆
        {c | c ∈ S.rd D ch ∧ S.kind c = .tree} ∪ {c | c ∈ S.rd D ch ∧ S.kind c = .msgList} := by
      rintro c ⟨hc, hk⟩
      cases h : S.kind c with
      | round => simp [h] at hk
      | tree => exact Or.inl ⟨hc, h⟩
      | msgList => exact Or.inr ⟨hc, h⟩
    have hle := (Set.encard_mono hsub).trans (Set.encard_union_le _ _)
    refine ⟨le_trans (Set.encard_mono ?_) hR, Or.inl ⟨hle.trans ?_, ?_⟩⟩
    · rintro c ⟨hc, hk⟩
      refine ⟨hc, ?_⟩
      by_contra h
      simp [h] at hk
    · rcases hrest with ⟨ht, hl⟩ | ⟨ht, hl⟩
      · refine (add_le_add ht hl).trans (le_of_eq ?_)
        push_cast
        ring
      · refine (add_le_add ht.le hl).trans ?_
        have h : 0 + (4 * W + 4) ≤ N.n0 + W + 1 := by have := hOk.2; omega
        exact_mod_cast h
    · refine le_trans (le_of_eq (Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem ?_))) zero_le_one
      rintro c ⟨-, hk⟩
      simp only at hk
      split_ifs at hk
  · refine (hM.removal E ch j hst hb hj).trans ?_
    have hW : (0 : ℚ) ≤ W := by positivity
    have hn : (0 : ℚ) ≤ N.n0 := by positivity
    cases h : S.kind j <;> simp [h] <;> nlinarith

end Aggregate.Circuit.Unregistered.KDefine
