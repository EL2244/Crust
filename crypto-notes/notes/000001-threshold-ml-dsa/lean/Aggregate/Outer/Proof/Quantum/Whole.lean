import Aggregate.Outer.Proof.Oracle.Zero
import Aggregate.Outer.Proof.Quantum.Core
open Compressed

open Classical Finset
open scoped ComplexConjugate

namespace Aggregate.Iop.Oracle.Flow

variable {C V : Type} [Fintype C] [Fintype V]

omit [Fintype C] [Fintype V] in
theorem drop_put_self {D : DB C V} {j : C} {u : V} (h : D j = some u) : (D.drop j).put j u = D := by
  funext c
  by_cases hc : c = j
  · subst hc; simp [DB.put, DB.drop, h]
  · simp [DB.put, DB.drop, Function.update_of_ne hc]

omit [Fintype C] in
theorem rows_row_inner {S : System C V} {N : Nums} (hM : Meets S N) (hN : N.Ok) (x : ℚ) (s : ℕ)
    (D' : DB C V) (ch : S.Ch) (F : Finset C) (hx : 1 < x) (hst : ¬ S.ST D') (hb : S.bad D' ch)
    (hF : ∀ j ∈ F, j ∈ S.rd D' ch) (hl : S.last ch ∉ F) :
    ∑ j ∈ F, weight S N x s ch j ≤
      x * N.R * s * N.cc + (max (N.β * N.n0 + 1) 4 : ℕ) * s * N.r2 := by
  have hr := hN.r2_nonneg
  obtain ⟨hκ, hc, -, -, -⟩ := hN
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
  have hmax1 : ((N.β : ℚ) * N.n0 + 1) ≤ (max (N.β * N.n0 + 1) 4 : ℕ) := by
    exact_mod_cast le_max_left _ _
  have hmax2 : (4 : ℚ) ≤ (max (N.β * N.n0 + 1) 4 : ℕ) := by exact_mod_cast le_max_right _ _
  rcases hrest with ⟨ht, hl'⟩ | ⟨ht, hl'⟩
  · have a := mul_le_mul_of_nonneg_right (card_kind_le S .tree hF ht) h2
    have b := mul_le_mul_of_nonneg_right
      (card_kind_le S .msgList (m := 1) hF (by exact_mod_cast hl')) h3
    have c := mul_le_mul_of_nonneg_right hmax1 h3
    push_cast at a b
    nlinarith
  · have a := mul_le_mul_of_nonneg_right
      (card_kind_le S .tree (m := 0) hF (by rw [ht]; simp)) h2
    have b := mul_le_mul_of_nonneg_right
      (card_kind_le S .msgList (m := 4) hF (by exact_mod_cast hl')) h3
    have c := mul_le_mul_of_nonneg_right hmax2 h3
    push_cast at a b
    nlinarith

theorem bil_of_rows [Nonempty V] {S : System C V} {N : Nums} (hM : Meets S N) (s : ℕ)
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

omit [Fintype C] [Fintype V] in
theorem reach_le_const {wt : DB C V → C → ℝ} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ D j, wt D j = K)
    {i : ℕ} {l : DB C V × (C → ℝ)} (hl : Reach wt i l) : ∀ c, l.2 c ≤ K := by
  induction hl with
  | start => intro c; simpa using hK
  | @step i l j v _ _ ih =>
    intro c
    by_cases h : c = j
    · subst h; simp [hw]
    · simpa [Function.update_of_ne h] using ih c

theorem max_msgLists {N : Nums} (hOk : N.Ok) : (max (N.β * N.n0 + 1) 4 : ℕ) = N.β * N.n0 + 1 := by
  obtain ⟨-, -, -, h4, h3⟩ := hOk
  apply max_eq_left
  nlinarith

theorem lift_creLo [Nonempty V] {S : System C V} {N : Nums} (hM : Meets S N) (hOk : N.Ok)
    (q n : ℕ) (a e : ℝ) : ∀ s ≤ q + n, ∀ pick : DB C V → S.Ch, Bil (fun E j u => E j = none ∧
      (E.put j u).AtMost s ∧ S.Edge E j u (pick (E.put j u)))
      √((liftParams N q n a e).gLo ^ 2 + (liftParams N q n a e).lamB * s) := by
  have hr2 : (0 : ℝ) ≤ N.r2 := by exact_mod_cast hOk.r2_nonneg
  have hc : (0 : ℝ) ≤ N.cc := by exact_mod_cast hOk.2.1
  have hκ : (0 : ℝ) ≤ N.κ := by exact_mod_cast hOk.1
  have hmax := max_msgLists hOk
  intro s hs pick
  refine Bil.of_forall fun ε hε => ?_
  set A : ℝ := N.R * s * N.cc with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨x, hx, hxb⟩ := best_x N.κ A ε hκ hA0 hε
  have hx0 : (0 : ℝ) < (x : ℝ) - 1 := by
    have : (1 : ℝ) < x := by exact_mod_cast hx
    linarith
  set ρ : ℝ := N.κ * x / (x - 1) + x * A + (N.β * N.n0 + 1) * s * N.r2 with hρ
  have hρ0 : 0 ≤ ρ := by
    have : (0 : ℝ) ≤ x := by linarith
    have : 0 ≤ (N.κ : ℝ) * x / (x - 1) := by positivity
    positivity
  have hb := bil_of_rows hM s pick x hx ρ hρ0 _ (fun E j u h => h) (by
    intro D F hst hbad hin _
    have := rows_row hM hOk x s D (pick D) F hx hst hbad hin
    rw [hmax] at this
    have h' : ((∑ j ∈ F, weight S N x s (pick D) j : ℚ) : ℝ) ≤
        ((N.κ * x / (x - 1) + x * N.R * s * N.cc + ((N.β * N.n0 + 1 : ℕ) : ℚ) * s * N.r2 : ℚ) : ℝ) := by
      exact_mod_cast this
    refine h'.trans (le_of_eq ?_)
    simp only [hρ, hA]; push_cast; ring)
  refine Bil.mono hb (fun E j u h => h) (Real.sqrt_le_sqrt ?_)
  simp only [liftParams]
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

theorem lift_creHi [Nonempty V] {S : System C V} {N : Nums} (hM : Meets S N) (hOk : N.Ok)
    (q n : ℕ) (a e : ℝ) : ∀ s ≤ q + n, ∀ pick : DB C V → S.Ch, Bil (fun E j u => E j = none ∧
      (E.put j u).AtMost s ∧ S.Edge E j u (pick (E.put j u)) ∧ S.last (pick (E.put j u)) ≠ j)
      √((liftParams N q n a e).gHi ^ 2 + (liftParams N q n a e).lamB * s) := by
  have hr2 : (0 : ℝ) ≤ N.r2 := by exact_mod_cast hOk.r2_nonneg
  have hc : (0 : ℝ) ≤ N.cc := by exact_mod_cast hOk.2.1
  have hmax := max_msgLists hOk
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
  set ρ : ℝ := x * A + (N.β * N.n0 + 1) * s * N.r2 with hρ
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
    have := rows_row_inner hM hOk x s D (pick D) F hx hst hbad hin hlast
    rw [hmax] at this
    have h' : ((∑ j ∈ F, weight S N x s (pick D) j : ℚ) : ℝ) ≤
        ((x * N.R * s * N.cc + ((N.β * N.n0 + 1 : ℕ) : ℚ) * s * N.r2 : ℚ) : ℝ) := by
      exact_mod_cast this
    refine h'.trans (le_of_eq ?_)
    simp only [hρ, hA]; push_cast; ring)
  refine Bil.mono hb (fun E j u h => h) (Real.sqrt_le_sqrt ?_)
  simp only [liftParams, Real.sqrt_zero, zero_add]
  have hAq : A ≤ N.R * ((q : ℝ) + n) * N.cc := by
    simp only [hA]
    have : (s : ℝ) ≤ q + n := by exact_mod_cast hs
    have : (0 : ℝ) ≤ N.R * N.cc := by positivity
    nlinarith
  have hsq : (√(N.R * ((q : ℝ) + n) * N.cc)) ^ 2 = N.R * ((q : ℝ) + n) * N.cc :=
    Real.sq_sqrt (by positivity)
  nlinarith

omit [Fintype C] in
theorem lift_removal {S : System C V} {N : Nums} (hM : Meets S N) (hOk : N.Ok) (q n : ℕ)
    (a e : ℝ) : ∀ (E : DB C V) ch j, ¬ S.ST E → S.bad E ch → E j = none →
      (chance {u | ¬ S.ST (E.put j u) ∧ j ∈ S.rd (E.put j u) ch} : ℝ) ≤
        (liftParams N q n a e).r ^ 2 := by
  have hr2 : (0 : ℝ) ≤ N.r2 := by exact_mod_cast hOk.r2_nonneg
  intro E ch j hst hb hj
  have h := hM.removal E ch j hst hb hj
  simp only [liftParams]
  have hr0 : r0 N ^ 2 = N.r2 * N.n0 := by
    unfold r0
    rw [mul_pow, Real.sq_sqrt hr2, Real.sq_sqrt (by positivity)]
  rw [hr0]
  refine le_trans (b := ((if S.kind j = .tree then (N.n0 : ℚ) * N.r2 else 0 : ℚ) : ℝ))
    (by exact_mod_cast h) ?_
  split_ifs
  · push_cast; linarith [le_of_eq (mul_comm (N.r2 : ℝ) N.n0)]
  · push_cast; positivity

theorem lift_weights {S : System C V} {N : Nums} (hM : Meets S N) (hOk : N.Ok) (q n : ℕ)
    (a e : ℝ) (he : 0 < e) : ∀ i l D ch,
      Reach (fun (_ : DB C V) (_ : C) => e / 2 / ((N.n0 : ℝ) + N.R + 1)) i l → i ≤ n → ¬ S.ST D →
      S.bad D ch → inWt S l.2 D ch ≤ (liftParams N q n a e).e0 := by
  intro i l D ch hl' _ hst hb
  have hK : 0 ≤ e / 2 / ((N.n0 : ℝ) + N.R + 1) := by positivity
  have hle := reach_le_const hK (fun _ _ => rfl) hl'
  have h0 := reach_wt hl' (fun _ _ => hK)
  have hcard : ((univ.filter fun c => c ∈ S.rd D ch).card : ℝ) ≤ (N.n0 : ℝ) + N.R + 1 := by
    have h1 := encard_rd_le hM hOk hst hb
    have h2 : ((univ.filter fun c => c ∈ S.rd D ch : Finset C) : Set C) = S.rd D ch := by
      ext c; simp
    rw [← h2, Set.encard_coe_eq_coe_finsetCard] at h1
    have : (univ.filter fun c => c ∈ S.rd D ch).card ≤ N.n0 + N.R + 1 := by exact_mod_cast h1
    exact_mod_cast this
  unfold inWt
  calc ∑ c, (if c ∈ S.rd D ch ∧ c ≠ S.last ch then l.2 c else 0)
      ≤ ∑ c, (if c ∈ S.rd D ch then e / 2 / ((N.n0 : ℝ) + N.R + 1) else 0) := by
        refine Finset.sum_le_sum fun c _ => ?_
        by_cases h1 : c ∈ S.rd D ch
        · by_cases h2 : c ≠ S.last ch
          · simp [h1, h2, hle c]
          · simp [h1, h2, hK]
        · simp [h1]
    _ = ((univ.filter fun c => c ∈ S.rd D ch).card : ℝ) * (e / 2 / ((N.n0 : ℝ) + N.R + 1)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N.n0 : ℝ) + N.R + 1) * (e / 2 / ((N.n0 : ℝ) + N.R + 1)) :=
        mul_le_mul_of_nonneg_right hcard hK
    _ = (liftParams N q n a e).e0 := by
        simp only [liftParams]; field_simp

omit [Fintype C] in
theorem lift_inner {S : System C V} {N : Nums} (hM : Meets S N) (hOk : N.Ok) (q n : ℕ)
    (a e : ℝ) (he : 0 < e) : ∀ i l (E : DB C V) j,
      Reach (fun (_ : DB C V) (_ : C) => e / 2 / ((N.n0 : ℝ) + N.R + 1)) i l → i < n →
      l.1.Within E → E j = none → Loose l.1 E q →
      (chance {u | ∃ ch, S.Edge E j u ch ∧ S.last ch ≠ j} : ℝ) ≤
        (liftParams N q n a e).μ i * (e / 2 / ((N.n0 : ℝ) + N.R + 1)) := by
  have hr2 : (0 : ℝ) ≤ N.r2 := by exact_mod_cast hOk.r2_nonneg
  have hc : (0 : ℝ) ≤ N.cc := by exact_mod_cast hOk.2.1
  have hcr : (N.cc : ℝ) ≤ N.r2 := by
    have : (4 : ℝ) * N.cc ≤ N.r2 := by exact_mod_cast hOk.2.2.1
    linarith
  have hβ : (4 : ℝ) ≤ N.β := by exact_mod_cast hOk.2.2.2.1
  intro i l E j hl' _ hW hj hL
  have hs : E.AtMost (q + i) := atMost_of_loose (reach_size hl') hL (by omega)
  have hval : (liftParams N q n a e).μ i * (e / 2 / ((N.n0 : ℝ) + N.R + 1)) =
      N.β * ((q : ℝ) + i) * N.r2 := by
    simp only [liftParams]; field_simp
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
    refine (chance_mono hsub).trans (h'.trans (le_of_eq ?_))
    push_cast; ring
  | msgList =>
    have := hM.msgList E j (q + i) hj hs hk
    have h' : (chance {u | ∃ ch, S.Edge E j u ch} : ℝ) ≤
        ((((q + i : ℕ) : ℚ) * N.r2 : ℚ) : ℝ) := by exact_mod_cast this
    refine (chance_mono hsub).trans (h'.trans ?_)
    push_cast
    nlinarith [mul_nonneg hsq hr2]

theorem lift_counts [Nonempty V] {S : System C V} {N : Nums} (hM : Meets S N) (_hR : Rows S N)
    (hN : N.Ok) (luck : DB C V → C → ℚ)
    (hl : ∀ (D D' : DB C V) j, D.Within D' → D' j = none → S.lastChance D' j ≤ luck D j)
    (q n : ℕ) (a e : ℝ) (ha : 0 < a) (he : 0 < e) :
    Counts S q n (fun _ _ => e / 2 / (N.n0 + N.R + 1)) (fun D j => luck D j)
      (liftParams N q n a e) where
  signs := by
    have hr2 : (0 : ℝ) ≤ N.r2 := by exact_mod_cast hN.r2_nonneg
    simp only [liftParams]
    exact ⟨hr2, by unfold r0; positivity, by positivity, by positivity, by positivity, ha,
      by positivity, by positivity, by positivity, by linarith, by positivity,
      fun i => by positivity, fun i => by positivity, fun _ _ => by positivity⟩
  keys j k := by
    simp only [liftParams]
    exact_mod_cast hM.keys j k
  inside D ch hb := ⟨(hM.inside D ch hb).1, (hM.inside D ch hb).2.2⟩
  lemmaL := hM.lemmaL
  creLo := lift_creLo hM hN q n a e
  creHi := lift_creHi hM hN q n a e
  removal := lift_removal hM hN q n a e
  weights := lift_weights hM hN q n a e he
  inner := lift_inner hM hN q n a e he
  luck D D' j hW hj := by exact_mod_cast hl D D' j hW hj
  third _ := by
    simp only [liftParams]
    apply le_of_eq
    field_simp
  fourth i _ := by
    simp only [liftParams]
    apply le_of_eq
    field_simp

theorem sum_q_add_le (q n : ℕ) : ∑ i ∈ range n, ((q : ℝ) + i) ≤ n * (q + n / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem lift_sums {N : Nums} (hN : N.Ok) (q n : ℕ) (a e : ℝ) (ha : 0 < a) (he : 0 < e) :
    let p := liftParams N q n a e
    ∑ i ∈ range n, (p.w ^ 2 * (p.μ i + p.μ3 + p.μ4 i) + p.w * p.r ^ 2) ≤
      (1 + a + e) ^ 2 * zSq N q n / e := by
  intro p
  have hr2 : (0 : ℝ) ≤ N.r2 := by exact_mod_cast hN.r2_nonneg
  have hw : 0 < 1 + a + e := by linarith
  set nn : ℝ := (N.n0 : ℝ) + N.R + 1 with hnn
  set c : ℝ := (2 * nn * N.β + 4) * N.r2 / e with hcdef
  have hc0 : 0 ≤ c := by simp only [hcdef, hnn]; positivity
  have step : ∀ i ∈ range n, p.w ^ 2 * (p.μ i + p.μ3 + p.μ4 i) + p.w * p.r ^ 2 =
      (1 + a + e) ^ 2 * c * ((q : ℝ) + i) + (1 + a + e) * r0 N ^ 2 := by
    intro i _
    simp only [p, liftParams, Params.w, hcdef, hnn]
    ring
  rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have hsum := sum_q_add_le q n
  have hX : 0 ≤ (1 + a + e) ^ 2 * (n * (q + n / 2) * N.r2) / e := by positivity
  have hfac0 := charges_le_factor N.β (N.n0 + N.R + 1)
  have hfac : (2 * nn * N.β + 4) + 2 * nn ≤ (N.β + 1) * (2 * nn + 4) := by
    have : (((2 * (N.n0 + N.R + 1) * N.β + 4) + 2 * (N.n0 + N.R + 1) : ℕ) : ℝ) ≤
        (((N.β + 1) * (2 * (N.n0 + N.R + 1) + 4) : ℕ) : ℝ) := by exact_mod_cast hfac0
    push_cast at this
    simp only [hnn]
    linarith
  have hrem : (n : ℝ) * ((1 + a + e) * r0 N ^ 2) ≤
      2 * nn * (1 + a + e) ^ 2 * (n * (q + n / 2) * N.r2) / e := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have := removal_part_le hN q n h0 ha he
      simp only [hnn]
      linarith [this, le_of_eq (mul_comm ((n : ℝ)) ((1 + a + e) * r0 N ^ 2)),
        le_of_eq (mul_assoc (1 + a + e) (n : ℝ) (r0 N ^ 2))]
  have h1 : (1 + a + e) ^ 2 * c * ∑ i ∈ range n, ((q : ℝ) + i) ≤
      (1 + a + e) ^ 2 * c * (n * (q + n / 2)) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  calc (1 + a + e) ^ 2 * c * ∑ i ∈ range n, ((q : ℝ) + i) + n * ((1 + a + e) * r0 N ^ 2)
      ≤ (1 + a + e) ^ 2 * c * (n * (q + n / 2)) +
          2 * nn * (1 + a + e) ^ 2 * (n * (q + n / 2) * N.r2) / e := add_le_add h1 hrem
    _ = (1 + a + e) ^ 2 * (n * (q + n / 2) * N.r2) / e * ((2 * nn * N.β + 4) + 2 * nn) := by
        simp only [hcdef]; ring
    _ ≤ (1 + a + e) ^ 2 * (n * (q + n / 2) * N.r2) / e * ((N.β + 1) * (2 * nn + 4)) :=
        mul_le_mul_of_nonneg_left hfac hX
    _ = (1 + a + e) ^ 2 * zSq N q n / e := by
        simp only [zSq, hnn]; ring

theorem lift : Lift := by
  intro C V W _ _ _ _ K S N luck P ψ q d n a e hM hR hN hl hP hψ ha he
  have : Nonempty V := ⟨0⟩
  have hc := lift_counts hM hR hN luck hl q n a e ha he
  refine (core_prob hc _ (fun Rc D hW h => h D hW) P ψ hP hψ).trans ?_
  change coreBound _ q d n (P.lucky ψ luck) ^ 2 ≤ _
  generalize P.lucky ψ luck = xSq
  have hs := lift_sums hN q n a e ha he
  have e1 : (liftParams N q n a e).lam = lam N := by
    simp only [Params.lam, liftParams, lam]; ring
  have hlam : 0 ≤ lam N := by
    have : (0 : ℝ) ≤ N.r2 := by
      have := hN.2.1; have := hN.2.2.1
      exact_mod_cast (by linarith : (0 : ℚ) ≤ N.r2)
    unfold lam; positivity
  have hr : 0 ≤ r0 N := by unfold r0; positivity
  have := Real.pi_pos
  unfold coreBound yBound
  rw [e1]
  refine pow_le_pow_left₀ ?_ ?_ 2
  · simp only [liftParams, Params.w, ampG]
    positivity
  · refine add_le_add (le_of_eq rfl) (Real.sqrt_le_sqrt (add_le_add (le_of_eq ?_) hs))
    simp only [liftParams, Params.w]
    ring

end Aggregate.Iop.Oracle.Flow
